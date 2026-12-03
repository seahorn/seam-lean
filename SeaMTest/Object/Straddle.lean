-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaMTest.Object.PathNotTaken
import SeaM.Object.Rules

/-! Controls for `SeaM.Object`: a wide access that straddles into the next
object.

The layout of `SeaMTest.Object.PathNotTaken`: `a` on 16..19, `b` on 20..23,
pointer variable `0` is `obj.a`, `1` is `obj.b`, every bit-vector variable is
`i`. `W2` is a 2-byte width and `aI1 = a + i - 1`, a node over `obj.a`.

* Wide skip. `T2 = wselect2(wstore2(m0, a + i - 1, 0x0707), b)`. With `i = 4`
  the store covers 19 and 20: it leaves `a` and writes `b`'s first byte. Flat,
  the read of `b` sees byte `1` of the store (`0x0007`); in the object
  semantics the store wrote cells `(a, 19)`, `(a, 20)` and the read is of
  `(b, 20)`, `(b, 21)`: `0`, as `wide_skip_O` says. `Agree` fails: the
  store's footprint leaves `a`. Under `ite(i < 4, T2, wselect2(m0, b))` the
  store is on the branch not taken, `Agree` holds, and the two semantics
  agree (the bridge).
* Commute. `L = wstore2(store(m0, b, 9), a + i - 1, 0x0707)` and
  `R = store(wstore2(m0, a + i - 1, 0x0707), b, 9)`. With `i = 4` they are
  different flat memories (byte 20 is `7` in `L`, `9` in `R`) and equal
  object memories (`wstore_store_commute_O`); `Agree` fails for `L`. With
  `i = 2` the store covers 17 and 18, inside `a`: `Agree` holds for both, and
  the flat memories are equal, derived from `wstore_store_commute_O` and the
  bridge. -/
namespace SeaMTest.Object
open SeaM SeaM.Pointer SeaM.Pointer.View SeaM.Pointer.Object SeaM.Premises

def W2 : Width 8 := ⟨2, by decide, by decide⟩

/-- `a + i - 1`: a node over `obj.a`. -/
def aI1 : Term 8 .ptr := .index (.var .ptr 0) (.cons (.var (.bv 8) 1) 1 .nil) (-1) 0 .plain

def v2 : Term 8 (.bv (8 * W2.bytes)) := .bv 0x0707

def T2 : Term 8 (.bv (8 * W2.bytes)) :=
  .wselect W2 (.wstore W2 (.var .memory 0) aI1 v2 1) (.var .ptr 1) 1

def G2 : Term 8 (.bv (8 * W2.bytes)) :=
  .ite (.ult (.var (.bv 8) 1) (.bv 4)) T2 (.wselect W2 (.var .memory 0) (.var .ptr 1) 1)

/-- Flat: the read of `b` sees the store's byte at 20. -/
theorem T2_flat : T2.eval ρ0 = 0x0007 := by decide

/-- Object: the store wrote cells of `a`, the read is of cells of `b`. -/
theorem T2_object : evalO B0 own0 (EnvO.lift ρ0) T2 = 0 := by decide

theorem T2_differ :
    projO own0 (.bv (8 * W2.bytes)) (evalO B0 own0 (EnvO.lift ρ0) T2) ≠ T2.eval ρ0 := by
  simp only [projO, T2_flat, T2_object]; decide

/-- `T2` is `wide_skip_O`'s right side in the object semantics. -/
theorem T2_skip_object :
    evalO B0 own0 (EnvO.lift ρ0) T2 =
      evalO B0 own0 (EnvO.lift ρ0) (.wselect W2 (.var .memory 0) (.var .ptr 1) 1) :=
  wide_skip_O B0 own0 (EnvO.lift ρ0) W2 W2 _ aI1 _ v2 1 1 0 1
    (by simp [aI1, provO, B0]) (by simp [provO, B0]) (by decide)

/-- `Agree` fails for `T2`: the store's footprint (19, 20) leaves `a`. -/
theorem T2_not_agree : ¬ Agree B0 R0 ρ0 T2 := by
  simp only [T2, Agree, InObjectOn]
  intro h
  have := h.1.2.2.2 0 (by simp [aI1, provAt, sel, provO, B0]) 20 (by decide)
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- Under the ite the store is not reached, and `Agree` holds. -/
theorem G2_agree : Agree B0 R0 ρ0 G2 := by
  have hc : (Term.ult (.var (.bv 8) 1) (.bv 4) : Term 8 .bool).eval ρ0 = false := by decide
  simp only [G2, Agree, hc, Bool.false_eq_true, ↓reduceIte, InObjectOn, true_and]
  intro k hk X hX
  simp [provAt, sel, provO, B0] at hk
  subst hk
  revert hX
  simp only [R0, Obj.contains, distance, Term.eval, ρ0]
  revert X
  decide

theorem G2_bridge : evalO B0 own0 (EnvO.lift ρ0) G2 = G2.eval ρ0 :=
  bridge_lift owns0 ρ0 G2 G2_agree

example : G2.eval ρ0 = 0 := by decide

/-! ### Commute -/

def L2 : Term 8 .memory :=
  .wstore W2 (.store (.var .memory 0) (.var .ptr 1) (.bv 9)) aI1 v2 1

def R2 : Term 8 .memory :=
  .store (.wstore W2 (.var .memory 0) aI1 v2 1) (.var .ptr 1) (.bv 9)

/-- Flat, with `i = 4`, the two orders differ at byte 20 (`b`'s first). -/
theorem LR2_flat_differ : L2.eval ρ0 ≠ R2.eval ρ0 := by
  intro h
  have := congrFun h 20
  revert this
  decide

/-- In the object semantics the two orders are one memory. -/
theorem LR2_object :
    evalO B0 own0 (EnvO.lift ρ0) L2 = evalO B0 own0 (EnvO.lift ρ0) R2 :=
  wstore_store_commute_O B0 own0 (EnvO.lift ρ0) W2 _ aI1 _ v2 _ 1 0 1
    (by simp [aI1, provO, B0]) (by simp [provO, B0]) (by decide)

/-- `Agree` fails for `L2` with `i = 4`. -/
theorem L2_not_agree : ¬ Agree B0 R0 ρ0 L2 := by
  simp only [L2, Agree, InObjectOn]
  intro h
  have := h.2.2.2 0 (by simp [aI1, provAt, sel, provO, B0]) 20 (by decide)
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- `i = 2`: the wide store covers 17 and 18, inside `a`. -/
def ρ1 : Environment 8
  | .ptr, name => if name = 0 then fromRaw 16 else fromRaw 20
  | .memory, _ => fun _ => 0
  | .bv bits, _ => BitVec.ofNat bits 2
  | .bool, _ => false

theorem inA_ρ1 : InObjectOn B0 R0 ρ1 aI1
    (fun X => distance (aI1.eval ρ1).addr X < W2.bytes) := by
  intro k hk X hX
  simp [aI1, provAt, sel, provO, B0] at hk
  subst hk
  revert hX
  simp only [R0, Obj.contains, distance]
  revert X
  decide

theorem inB_ρ1 : InObject B0 R0 ρ1 (.var .ptr 1) := by
  intro k hk
  simp [provAt, sel, provO, B0] at hk
  subst hk
  simp only [R0, Obj.contains, distance]
  decide

theorem aI1_agree : Agree B0 R0 ρ1 aI1 := by
  simp [aI1, Agree, AgreeIdx]

theorem L2_agree : Agree B0 R0 ρ1 L2 := by
  simp only [L2, v2, Agree, true_and]
  exact ⟨inB_ρ1, aI1_agree, inA_ρ1⟩

theorem R2_agree : Agree B0 R0 ρ1 R2 := by
  simp only [R2, v2, Agree, true_and]
  exact ⟨⟨aI1_agree, inA_ρ1⟩, inB_ρ1⟩

/-- With `i = 2` the flat memories are equal: from the object commute and the
bridge at both sides. -/
theorem LR2_flat_ρ1 : L2.eval ρ1 = R2.eval ρ1 := by
  have e1 := bridge_lift owns0 ρ1 L2 L2_agree
  have e2 := bridge_lift owns0 ρ1 R2 R2_agree
  have hs := wstore_store_commute_O B0 own0 (EnvO.lift ρ1) W2 (.var .memory 0) aI1 (.var .ptr 1)
    v2 (.bv 9) 1 0 1 (by simp [aI1, provO, B0]) (by simp [provO, B0]) (by decide)
  simp only [projO] at e1 e2
  rw [← e1, ← e2]
  exact congrArg _ hs

end SeaMTest.Object
