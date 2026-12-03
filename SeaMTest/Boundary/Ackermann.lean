-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.Ackermann
import SeaM.Boundary.WideExpand

/-! Examples and negative controls for the solver-boundary models. -/
namespace SeaMTest.Boundary
open SeaM SeaM.Boundary SeaM.Boundary.Linear SeaM.Boundary.Ackermann

/-! ## Linear forms -/

def x : Idx 8 := .atom 0
def y : Idx 8 := .atom 1
def none8 : Values 8 := fun _ => none

/-- `x + 3` and `x + 5`: one symbolic part, two offsets (`offset-pairs`). -/
example : (lin none8 (.add x (.num 3))).coef = (lin none8 (.add x (.num 5))).coef := by decide
example : apart (lin none8 (.add x (.num 3))) (lin none8 (.add x (.num 5))) = true := by decide

/-- `2x` and `2y + 1` are never equal (parity, `residue-pairs`). -/
example : apart (lin none8 (.mul (.num 2) x)) (lin none8 (.add (.mul (.num 2) y) (.num 1))) = true := by
  decide

/-- Negative control: `x` and `y + 1` can be equal; the residue test keeps the pair. -/
example : apart (lin none8 x) (lin none8 (.add y (.num 1))) = false := by decide

/-- `ite(c, x + 4, y + 4)` and `ite(c, x, y) + 4` share one read (the ite rule). -/
example : lin none8 (.ite 0 (.add x (.num 4)) (.add y (.num 4))) =
    lin none8 (.add (.ite 0 x y) (.num 4)) := by decide

/-- Leaf test: `ite(c, x + 1, x + 3)` against `x` and `x + 2`: never equal. -/
example : neverEqual 16 none8 (.ite 0 (.add x (.num 1)) (.add x (.num 3)))
    (.ite 1 x (.add x (.num 2))) = true := by decide

/-- With a layout value `obj = 16`, `obj + 4` is apart from `20 + 1`; without it,
the atom keeps the pair. -/
def layout : Values 8 := fun a => if a = 0 then some 16 else none
example : neverEqual 16 layout (.add x (.num 4)) (.num 21) = true := by decide
example : neverEqual 16 none8 (.add x (.num 4)) (.num 21) = false := by decide

/-! ## Ackermann: a dropped pair needs the model check -/

/-- Two reads of array 0, at `σ.1` and `σ.2`. -/
def R2 : Nat → Read 8 (BitVec 8 × BitVec 8) (BitVec 8)
  | 0 => ⟨0, fun σ _ => σ.1⟩
  | _ => ⟨0, fun σ _ => σ.2⟩

/-- `x = y ∧ A[x] ≠ A[y]`. -/
def φ2 (σ : BitVec 8 × BitVec 8) (ν : Nat → BitVec 8) : Prop := σ.1 = σ.2 ∧ ν 0 ≠ ν 1

theorem orig_unsat : ¬ OrigSat 2 R2 φ2 := by
  rintro ⟨σ, α, ν, hs, h1, h2⟩
  apply h2
  rw [hs 0 (by decide), hs 1 (by decide)]
  simp [R2, h1]

/-- Dropping the pair (as a stride drop would) makes the lowered query sat. -/
theorem dropped_sat : LowSat 2 R2 φ2 (fun _ _ => False) :=
  ⟨(0, 0), fun k => if k = 0 then 0 else 1, ⟨⟨rfl, by decide⟩, fun _ _ _ _ h => h.elim⟩⟩

/-- ... so the model must fail the check: it is not consistent. -/
theorem dropped_model_inconsistent :
    ¬ Consistent 2 R2 (0, 0) (fun k => if k = 0 then 0 else 1) := by
  intro h
  have := h 0 (by decide) 1 (by decide) rfl rfl
  simp at this

/-- With the constraint the lowered query is unsat, as the original. -/
theorem constrained_unsat : ¬ LowSat 2 R2 φ2 (fun k l => k = 0 ∧ l = 1) := by
  rintro ⟨σ, ν, ⟨h1, h2⟩, hc⟩
  exact h2 (hc 0 (by decide) 1 (by decide) ⟨rfl, rfl⟩ rfl (by simp [R2, h1]))

/-- ... and the C++ probe (each read against the first read at its index)
rejects that model: `strideBroken` would count the pair (at 19a433a: when both reads execute in the model). -/
theorem dropped_model_probe_fails :
    ¬ FirstChecked 2 R2 (fun _ _ => True) (0, 0) (fun k => if k = 0 then 0 else 1) := by
  intro h
  have := h 1 (by decide) 0 ⟨by decide, rfl, rfl, fun i hi => absurd hi (by omega)⟩
    (Or.inl trivial)
  simp at this

/-- Negative control for sharing: merging two reads whose indices can differ
turns a satisfiable query into an unsatisfiable one. `A[x] ≠ A[y]` is sat
(original and lowered, with the pair constrained); with the two reads merged
(`ν 0 = ν 1`, one constant `r` and `r ≠ r`) it is unsat. So
`merge_lowSat_iff` needs its equal-index premise. -/
def φne (_ : BitVec 8 × BitVec 8) (ν : Nat → BitVec 8) : Prop := ν 0 ≠ ν 1
theorem orig_ne_sat : OrigSat 2 R2 φne :=
  ⟨(0, 1), fun _ j => j, fun k => if k = 0 then 0 else 1,
    fun k hk => by
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl,
    by simp [φne]⟩
theorem lowered_ne_sat : LowSat 2 R2 φne (fun _ _ => True) := by
  obtain ⟨σ, α, ν, hs, hφ⟩ := orig_ne_sat
  exact ⟨σ, ν, lowered_of_solution 2 R2 φne _ α σ ν hs hφ⟩
theorem merge_wrong_unsat : ¬ MergedSat 2 R2 φne (fun _ _ => True) 0 1 := by
  rintro ⟨_, _, ⟨h, -⟩, he⟩; exact h he

/-! ## Byte addresses and the overlap erasure -/

/-- The pushed address of byte 3 at `ite(c, A + 24, A)`. -/
example : byteAddress (n := 8) 4 3 (.ite (.var .bool 0) (.add (.var (.bv 8) 0) (.bv 24))
    (.var (.bv 8) 0)) = .ite (.var .bool 0) (.add (.add (.var (.bv 8) 0) (.bv 24)) (.bv 3))
    (.add (.var (.bv 8) 0) (.bv 3)) := by
  simp [byteAddress, spineLeaves, pushOffset, Target.offset]

/-- Over the cap the offset stays over the ite. -/
example : byteAddress (n := 8) 1 3 (.ite (.var .bool 0) (.var (.bv 8) 1) (.var (.bv 8) 0)) =
    .add (.ite (.var .bool 0) (.var (.bv 8) 1) (.var (.bv 8) 0)) (.bv 3) := by
  simp [byteAddress, spineLeaves, Target.offset]

/-- Negative control: an unreduced full-circle width `w = 2^n` read modulo `2^n`
loses the overlap (the reason the C++ special-cases W-BYTE-IN at `w = 2^n`;
`overlapArith` is only reached with unit widths). -/
theorem emitted_full_circle_wrong :
    SeaM.Pointer.Overlaps (0 : Address 2) 4 1 1 ∧ ¬ emittedOverlap (0 : Address 2) 4 1 1 := by
  refine ⟨(circularOverlap_iff _ _ _ _ (by decide) (by decide)).mpr
    (by unfold SeaM.Pointer.circularOverlap; decide), by unfold emittedOverlap; decide⟩

end SeaMTest.Boundary
