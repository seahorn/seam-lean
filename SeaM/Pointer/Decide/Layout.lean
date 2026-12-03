-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.RangeIn

/-! # Layout decisions of two access addresses

`cmp.layout` and `shadow.distinct-base` (sea-mlir cfe9cc3,
`include/sea/Expr/SeaMRules.hh:3533-3547`) decide a compare of two views over
different placed objects from the placement equations `obj.a = na`,
`obj.b = nb` (facts of the VC: at sea-mlir cfe9cc3 the solver boundary states
them over the objects' twins, `lib/VC/OpSem.cpp:406-435`; recorded as
`PremLayout`, not a program premise).

* `cmp.layout` (only without the premises, `layoutDiff`, `SeaMRules.hh:5686`):
  numeral offsets; equal iff `(na + oa) - (nb + ob) = 0 (mod 2^w)`.
* `shadow.distinct-base` (a shadow memory: keys are object identities):
  both offsets the numeral 0 and `na ≠ nb` as `w`-bit values: different.

Both are exact consequences of `Term.ptrEq_layout`; the hypotheses are the
address equations the view and the placement give. -/
namespace SeaM.Pointer

theorem Term.cmp_layout {n : Nat} (p q : Term n .ptr) (na nb oa ob : Int) :
    Term.ObsEquiv (fun ρ =>
        (p.eval ρ).addr = BitVec.ofInt n na + BitVec.ofInt n oa ∧
        (q.eval ρ).addr = BitVec.ofInt n nb + BitVec.ofInt n ob)
      (.ptrEq p q) (.bool (BitVec.ofInt n (na + oa - nb - ob) == 0)) := by
  intro ρ h
  rw [Term.ptrEq_layout p q _ _ ρ h]
  simp only [observe, Term.eval]
  rw [← diff_layout]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro he; rw [he, BitVec.sub_self]; rfl
  · intro he; exact (BitVec.sub_eq_iff_eq_add.mp he).trans (by simp)

theorem Term.shadow_distinct_base {n : Nat} (p q : Term n .ptr) (na nb : Address n)
    (hne : na ≠ nb) :
    Term.ObsEquiv (fun ρ =>
        (p.eval ρ).addr = na + 0 ∧ (q.eval ρ).addr = nb + 0)
      (.ptrEq p q) (.bool false) := by
  intro ρ h
  rw [Term.ptrEq_layout p q _ _ ρ h]
  simp [observe, Term.eval, hne]

end SeaM.Pointer
