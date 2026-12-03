-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Reassembly

namespace SeaM.Pointer.ReassemblyExamples

def bytes16 (p : Term 16 .ptr) : Term 16 (.bv 16) :=
  .concat (.extract 8 8 (.toBits p)) (.extract 0 8 (.toBits p))

theorem bytes16_certificate (p : Term 16 .ptr) :
    SliceAssembly (.toBits p) 0 16 (bytes16 p) :=
  .join (.slice 8 8) (.slice 0 8)

theorem bytes16_resolve (p : Term 16 .ptr) :
    Term.ObsEquiv (fun _ => True) (.fromBits (bytes16 p)) p :=
  (bytes16_certificate p).resolve

/-- Unequal chunk widths and a nested tree obey the same interval equation. -/
def chunks24 (p : Term 24 .ptr) : Term 24 (.bv 24) :=
  .concat (.concat (.extract 20 4 (.toBits p)) (.extract 8 12 (.toBits p)))
    (.extract 0 8 (.toBits p))

theorem chunks24_certificate (p : Term 24 .ptr) :
    SliceAssembly (.toBits p) 0 24 (chunks24 p) :=
  .join (.join (.slice 20 4) (.slice 8 12)) (.slice 0 8)

theorem chunks24_resolve (p : Term 24 .ptr) :
    Term.ObsEquiv (fun _ => True) (.fromBits (chunks24 p)) p :=
  (chunks24_certificate p).resolve

/-- One byte repeats the condition, as can happen after joined stores. -/
def choiceBytes (c : Term 16 .bool) (p q : Term 16 .ptr) : Term 16 (.bv 16) :=
  .concat
    (.ite c (.ite c (.extract 8 8 (.toBits p)) (.bv 0))
      (.extract 8 8 (.toBits q)))
    (.ite c (.extract 0 8 (.toBits p)) (.extract 0 8 (.toBits q)))

theorem choice_resolve (c : Term 16 .bool) (p q : Term 16 .ptr) :
    Term.ObsEquiv (fun _ => True) (.fromBits (choiceBytes c p q)) (.ite c p q) := by
  apply Term.resolve_cases c
  · intro ρ h
    simpa only [choiceBytes, bytes16, observe, Term.eval, h.2, ↓reduceIte]
      using bytes16_resolve p ρ trivial
  · intro ρ h
    simpa only [choiceBytes, bytes16, observe, Term.eval, h.2, Bool.false_eq_true, ↓reduceIte]
      using bytes16_resolve q ρ trivial

theorem choice_compiled (c : Term 16 .bool) (p q : Term 16 .ptr) (ρ : Environment 16) :
    (Term.fromBits (choiceBytes c p q)).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.ite c p q).erase.expand.lower.eval (eraseEnv ρ) :=
  (choice_resolve c p q).compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

/-- Reversing the byte order does not preserve even a constant address. -/
theorem swapped_bytes_change_address :
    ((0x1234 : BitVec 16).extractLsb' 0 8 ++
     (0x1234 : BitVec 16).extractLsb' 8 8) ≠ (0x1234 : BitVec 16) := by decide

/-- A gap cannot be hidden by giving the concatenation the right total width. -/
theorem missing_bit_changes_address :
    ((0x0100 : BitVec 16).extractLsb' 9 8 ++
     (0x0100 : BitVec 16).extractLsb' 0 8) ≠ (0x0100 : BitVec 16) := by decide

/-- Semantic counterexamples also exclude a reconstruction certificate. -/
theorem no_swapped_certificate (ρ : Environment 16) :
    ¬ SliceAssembly (.bv 0x1234 : Term 16 (.bv 16)) 0 16
      (.concat (.extract 0 8 (.bv (0x1234 : BitVec 16))) (.extract 8 8 (.bv (0x1234 : BitVec 16)))) := by
  intro h
  have he := h.sound ρ
  simp only [Term.eval] at he
  exact absurd he (by decide)

theorem no_gapped_certificate (ρ : Environment 16) :
    ¬ SliceAssembly (.bv 0x0100 : Term 16 (.bv 16)) 0 16
      (.concat (.extract 9 8 (.bv (0x0100 : BitVec 16))) (.extract 0 8 (.bv (0x0100 : BitVec 16)))) := by
  intro h
  have he := h.sound ρ
  simp only [Term.eval] at he
  exact absurd he (by decide)

/-- Two splits, with an unresolved leaf when both conditions are false. -/
def twoChoices (c d : Term 16 .bool) (p q : Term 16 .ptr) : Term 16 (.bv 16) :=
  .concat (.ite c (.extract 8 8 (.toBits p))
      (.ite d (.extract 8 8 (.toBits q)) (.bv 0)))
    (.ite c (.extract 0 8 (.toBits p)) (.extract 0 8 (.toBits q)))

theorem nested_retained_resolution (c d : Term 16 .bool) (p q : Term 16 .ptr) :
    Term.ObsEquiv (fun _ => True) (.fromBits (twoChoices c d p q))
      (.ite c p (.ite d q (.fromBits (.concat (.bv 0) (.extract 0 8 (.toBits q)))))) := by
  apply Term.resolve_cases c
  · intro ρ h
    simpa only [twoChoices, bytes16, observe, Term.eval, h.2, ↓reduceIte]
      using bytes16_resolve p ρ trivial
  · -- The inner split retains the outer false-branch premise.
    apply Term.resolve_cases d
    · intro ρ h
      simpa only [twoChoices, bytes16, observe, Term.eval, h.1.2, h.2,
        Bool.false_eq_true, ↓reduceIte] using bytes16_resolve q ρ trivial
    · intro ρ h
      simp only [twoChoices, observe, Term.eval, h.1.2, h.2,
        Bool.false_eq_true, ↓reduceIte]

/-- Repeated conditions can occur below a different condition's ITE. -/
theorem repeat_below_foreign_condition (c d : Term 16 .bool)
    (p q : Term 16 .ptr) :
    Term.ObsEquiv (fun _ => True)
      (.fromBits (.concat
        (.ite c (.ite d (.ite c (.extract 8 8 (.toBits p)) (.bv 0))
          (.extract 8 8 (.toBits p))) (.extract 8 8 (.toBits q)))
        (.ite c (.extract 0 8 (.toBits p)) (.extract 0 8 (.toBits q)))))
      (.ite c p q) := by
  apply Term.resolve_cases c
  · intro ρ h
    cases hd : d.eval ρ <;>
      simpa only [bytes16, observe, Term.eval, h.2, hd,
        Bool.false_eq_true, ↓reduceIte] using bytes16_resolve p ρ trivial
  · intro ρ h
    simpa only [bytes16, observe, Term.eval, h.2, Bool.false_eq_true, ↓reduceIte]
      using bytes16_resolve q ρ trivial

end SeaM.Pointer.ReassemblyExamples
