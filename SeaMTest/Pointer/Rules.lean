-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Rules
import SeaMTest.Pointer.Basic

namespace SeaM.Pointer.RuleExamples
open Examples

theorem alias_ignores_metadata :
    (Term.unitOverlap (.var .ptr 0) (.var .ptr 1) : Term 8 .bool).eval env = true := by
  decide

theorem wrap_alias :
    (Term.unitOverlap (.index (.fromInt (.bv 255)) .nil 1 0 .plain)
      (.fromInt (.bv 0)) : Term 8 .bool).eval env = true := by decide

/-- A false alias decision would turn the read of zero into a read of 42. -/
theorem wrong_hit_rejected :
    ¬ Term.ObsEquiv (fun _ => True)
      (Term.select (.store (.constMem (.bv 0)) (.fromInt (.bv 3)) (.bv 42))
        (.fromInt (.bv 4)) : Term 8 (.bv 8)) (.bv 42) := by
  intro h
  have bad := h env trivial
  exact (by decide : (0 : BitVec 8) ≠ 42) bad

/-- Unit aliasing is exact even when the address space has just one address. -/
theorem one_address_space_overlap (p q : Value 0) : AccessOverlap p 1 q 1 := by
  apply (unit_overlap_iff p q).mpr
  exact Subsingleton.elim _ _

/-- The footprint definition admits a full-circle span. The general production
BULT lowering needs a separate width contract before it can cover this case. -/
theorem full_circle_overlap : AccessOverlap (fromRaw 0 : Value 8) 256 (fromRaw 100) 1 := by
  exact ⟨100, ⟨100, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩

theorem truncated_full_circle_test_is_false :
    ¬ (((100 : BitVec 8) - 0).toNat < (BitVec.ofNat 8 256).toNat ∨
       ((0 : BitVec 8) - 100).toNat < 1) := by decide

/-- Construct both compiled terms explicitly; the ROW theorem has real endpoints. -/
def before : Term 8 (.bv 8) :=
  .select (.store (.var .memory 0) (.var .ptr 0) (.var (.bv 8) 0)) (.var .ptr 1)
def after : Term 8 (.bv 8) :=
  .ite (.unitOverlap (.var .ptr 0) (.var .ptr 1)) (.var (.bv 8) 0)
    (.select (.var .memory 0) (.var .ptr 1))

theorem concrete_compiled_row (ρ : Environment 8) :
    before.erase.expand.lower.eval (eraseEnv ρ) =
      after.erase.expand.lower.eval (eraseEnv ρ) :=
  Term.row_compiled (.var .memory 0) (.var .ptr 0) (.var .ptr 1) (.var (.bv 8) 0)
    _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ)

/-- A ROW inside loaded pointer bits, inside a second load, inside a Boolean query.
Here n = 8, so a byte load has exactly the width required by fromBits. -/
def nestedBefore : Term 8 .bool :=
  .eq (.select (.var .memory 1) (.fromBits before)) (.bv 7)
def nestedAfter : Term 8 .bool :=
  .eq (.select (.var .memory 1) (.fromBits after)) (.bv 7)

theorem nested_row : Term.ObsEquiv (fun _ => True) nestedBefore nestedAfter := by
  apply Term.ObsEquiv.eq_congr
  · apply Term.ObsEquiv.select_congr
    · exact Term.ObsEquiv.refl _ _
    · apply Term.ObsEquiv.fromBits_congr
      exact Term.row (.var .memory 0) (.var .ptr 0) (.var .ptr 1) (.var (.bv 8) 0)
  · exact Term.ObsEquiv.refl _ _

theorem nested_compiled_row (ρ : Environment 8) :
    nestedBefore.erase.expand.lower.eval (eraseEnv ρ) =
      nestedAfter.erase.expand.lower.eval (eraseEnv ρ) :=
  nested_row.compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

def two : Width 8 := ⟨2, by decide, by decide⟩

/-- Dropping congruence would miss a partial overlap: the read obtains 0x22,
where the equality-guarded rewrite returns zero. Both starts are unequal. -/
theorem wide_row_needs_congruence :
    (Term.wselect two
      (.wstore two (.constMem (.bv 0)) (.fromInt (.bv 0)) (.bv 0x2211) 1)
      (.fromInt (.bv 1)) 1).eval env ≠
    (Term.ite (.unitOverlap (.fromInt (.bv 0)) (.fromInt (.bv 1))) (.bv 0x2211)
      (.wselect two (.constMem (.bv 0)) (.fromInt (.bv 1)) 1)).eval env := by decide

/-- The modular-difference bridge includes wrapping subtraction. -/
theorem congruence_wrap : (2 : Address 8).toNat % 4 = (254 : Address 8).toNat % 4 :=
  congruent_of_diff_dvd _ _ 4 (by decide) (by decide)

/-- Without width dividing the address space, modular divisibility is insufficient. -/
theorem congruence_needs_space_divisibility :
    3 ∣ ((0 : Address 8) - 253).toNat ∧
    (0 : Address 8).toNat % 3 ≠ (253 : Address 8).toNat % 3 := by decide

end SeaM.Pointer.RuleExamples
