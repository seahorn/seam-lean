-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.MemFill
import SeaMTest.Core.Premises

/-! Witnesses and controls for the pointer-level fill rules (`SeaM.Pointer.MemFill`).
A 3-byte fill at address 14 of a 4-bit space wraps: its bytes are at 14, 15 and 0. -/
namespace SeaM.Pointer.MemFillExamples
open SeaM.Premises SeaM.PremisesExamples

def env : Environment 4
  | .memory, _ => fun _ => 0
  | .ptr, _ => fromRaw 0
  | .bv _, _ => 0
  | .bool, _ => false

def M : Term 4 .memory := .var .memory 0
def init : List Byte := [0x11, 0x22, 0x33]
def dst : Term 4 .ptr := .fromBits (.bv 14)
def at0 : Term 4 .ptr := .fromBits (.bv 0)
def at1 : Term 4 .ptr := .fromBits (.bv 1)

/-! ## Hit and skip at a numeral offset -/

/-- The hit premise holds: address 0 is `14 + 2`. -/
theorem hit_premise : (at0.eval env).addr = SeaM.offset (dst.eval env).addr 2 := by decide

/-- `row.mfill-hit` on the wrapping fill: the read at 0 is data byte 2. -/
example : (Term.select (.mfill M dst init) at0).eval env = 0x33 := by
  have h := Term.mfill_hit M dst at0 init 2 (by decide) (by decide) env hit_premise
  exact h.trans (by decide)

/-- `row.mfill-skip`: the read at 1 is `14 + 3`, past the data. -/
example : (Term.select (.mfill M dst init) at1).eval env = (Term.select M at1).eval env :=
  Term.mfill_skip M dst at1 init 3 (by decide) (by decide) env (by decide)

/-- **Control for `Term.mfill_skip`**: the offset 16 is past the data, but it is not below
`2^4`: the read at `14 + 16 = 14` is byte 0 of the data, not the memory below. -/
theorem skip_needs_bound :
    (dst.eval env).addr = SeaM.offset (dst.eval env).addr 16 ∧ init.length ≤ 16 ∧
      (Term.select (.mfill M dst init) dst).eval env ≠ (Term.select M dst).eval env := by
  decide

/-! ## Wide reads -/

def w2 : Width 4 := ⟨2, by decide, by decide⟩
def w4 : Width 4 := ⟨4, by decide, by decide⟩

/-- `wide.mfill-hit`: the 2-byte read at 15 is the numeral of data bytes 1 and 2. -/
example : (Term.wselect w2 (.mfill M dst init) (.fromBits (.bv 15)) 1).eval env = 0x3322 := by
  have h := Term.wselect_mfill_hit w2 1 M dst (.fromBits (.bv 15)) init 1 (by decide) (by decide)
    env (by decide)
  exact h.trans (by decide)

/-- `wide.mfill-skip-disjoint` under A-SEP, non-vacuous: `usedS` writes cells 1-2 through
provenance 0 (the fill) and reads cells 8-11 through provenance 1. -/
theorem skip_ASep_nonvacuous :
    observe (.bv (8 * w4.bytes))
        ((Term.wselect w4 (.mfill M (.fromBits (.bv 1)) [5, 6]) (.fromBits (.bv 8)) 1).eval env) =
      observe (.bv (8 * w4.bytes)) ((Term.wselect w4 M (.fromBits (.bv 8)) 1).eval env) := by
  have h1 : ((Term.fromBits (.bv 1) : Term 4 .ptr).eval env).addr = usedW.addr := rfl
  have h8 : ((Term.fromBits (.bv 8) : Term 4 .ptr).eval env).addr = usedRd.addr := rfl
  refine Term.wselect_mfill_skip_ASep (fun _ => usedS) 0 1 (by decide) w4 1 M _ _ [5, 6] env
    ⟨used_ASep, ?_, none, ?_⟩
  · rw [h1]; exact Covered.self (S := usedS) (Or.inl rfl)
  · rw [h8]; exact (Covered.self (S := usedS) (Or.inr rfl)).any

/-! ## The store expansion -/

/-- Byte `i` of the expansion at `dst + i`, an index node. -/
def stepAddr (i : Nat) : Term 4 .ptr := .index dst .nil (i : Int) 0 .plain

theorem stepAddr_premise :
    ∀ i, i < init.length → ((stepAddr i).eval env).addr = SeaM.offset (dst.eval env).addr i := by
  decide

/-- `row.mfill-expand`, non-vacuous. -/
example : observe (.bv 8) ((Term.select (.mfill M dst init) at0).eval env) =
    observe (.bv 8) ((Term.select (Term.fillStores M stepAddr 0 init) at0).eval env) :=
  Term.select_mfill_expand M dst at0 stepAddr init (by decide) env stepAddr_premise

/-- **Control for `Term.mfill_eq_fillStores`**: with every byte stored at `dst` the last store
wins there, while the fill holds byte 0. -/
theorem expand_needs_addresses :
    (Term.select (Term.fillStores M (fun _ => dst) 0 init) dst).eval env ≠
      (Term.select (.mfill M dst init) dst).eval env := by
  decide

/-! ## The boundary -/

/-- `Term.select_mfill_readEq` at the read at 0. -/
example : (Term.select (.mfill M dst init) at0).eval env =
    (Term.ite (.ult (.diff at0 dst) (.bv (BitVec.ofNat 4 init.length)))
      (Term.fillLookup (.diff at0 dst) 0 init) (.select M at0)).eval env :=
  Term.select_mfill_readEq (P := fun _ => True) M dst at0 init (by decide) env trivial

/-- **Control**: the offset is `j - d`; with `d - j` (14 here, not 2) the in-test fails and the
read equation gives the memory below instead of data byte 2. -/
theorem readEq_reversed_wrong :
    (Term.select (.mfill M dst init) at0).eval env ≠
      (Term.ite (.ult (.diff dst at0) (.bv (BitVec.ofNat 4 init.length)))
        (Term.fillLookup (.diff dst at0) 0 init) (.select M at0)).eval env := by
  decide

/-! ## Replicate -/

/-- A zero initializer is an mset. -/
example : Term.ObsEquiv (fun _ => True) (Term.mfill M dst [0, 0, 0])
    (.mset M dst (.bv (BitVec.ofNat 4 3)) (.bv 0)) :=
  Term.mfill_splat M dst [0, 0, 0] 0 (by decide) (by decide)

end SeaM.Pointer.MemFillExamples
