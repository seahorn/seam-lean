-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer.ExactExamples

/-- Shape of the maintained exporter's ptr.load-resolve firing in pointer-load:
nd.0_0 is the BV variable in slot 0. The theorem below quantifies over its value. -/
def loaded : Term 8 .ptr := .fromBits (.var (.bv 8) 0)
def before : Term 8 .ptr := .fromBits (.toBits loaded)

theorem exported_load_resolve : Term.ObsEquiv (fun _ => True) before loaded :=
  Term.load_resolve loaded

theorem exported_load_resolve_compiled (ρ : Environment 8) :
    before.erase.expand.lower.eval (eraseEnv ρ) =
      loaded.erase.expand.lower.eval (eraseEnv ρ) :=
  exported_load_resolve.compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

/-- Resolution is usable as an address under a read, not just at a scalar root. -/
theorem loaded_address_context : Term.ObsEquiv (fun _ => True)
    (.select (.var .memory 0) before) (.select (.var .memory 0) loaded) :=
  Term.ObsEquiv.select_congr (Term.ObsEquiv.refl _ _) exported_load_resolve

def choice : Term 8 (.bv 8) :=
  .ite (.var .bool 0) (.toBits (.var .ptr 0))
    (.ite (.var .bool 1) (.var (.bv 8) 1) (.toBits (.var .ptr 1)))
def resolvedChoice : Term 8 .ptr :=
  .ite (.var .bool 0) (.var .ptr 0)
    (.ite (.var .bool 1) (.fromBits (.var (.bv 8) 1)) (.var .ptr 1))

theorem nested_choice_certificate : LoadResolution choice resolvedChoice :=
  .branch _ (.stored _) (.branch _ (.keep _) (.stored _))

theorem nested_choice_sound :
    Term.ObsEquiv (fun _ => True) (.fromBits choice) resolvedChoice :=
  nested_choice_certificate.sound

theorem nested_choice_compiled (ρ : Environment 8) :
    (Term.fromBits choice).erase.expand.lower.eval (eraseEnv ρ) =
      resolvedChoice.erase.expand.lower.eval (eraseEnv ρ) :=
  nested_choice_sound.compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

/-- The loaded-choice fixture's three names occupy separate typed slots:
nd.0_0 : bv 1, nd.1_0 : bv 8, obj.p : ptr. -/
def exportedChoice : Term 8 (.bv 8) :=
  .ite (.eq (.var (.bv 1) 0) (.bv 1)) (.toBits (.var .ptr 0)) (.var (.bv 8) 0)
def exportedResolvedChoice : Term 8 .ptr :=
  .ite (.eq (.var (.bv 1) 0) (.bv 1)) (.var .ptr 0) (.fromBits (.var (.bv 8) 0))

theorem exported_choice_sound :
    Term.ObsEquiv (fun _ => True) (.fromBits exportedChoice) exportedResolvedChoice :=
  (LoadResolution.branch _ (.stored _) (.keep _)).sound

theorem exported_choice_compiled (ρ : Environment 8) :
    (Term.fromBits exportedChoice).erase.expand.lower.eval (eraseEnv ρ) =
      exportedResolvedChoice.erase.expand.lower.eval (eraseEnv ρ) :=
  exported_choice_sound.compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

/-- Nested flags and negative K do not affect the modular cancellation law. -/
theorem wrapping_difference : Term.ObsEquiv (fun _ => True)
    (.diff (.index (.fromBits (.bv 255)) .nil 4 (-1) .nuw)
           (.index (.fromBits (.bv 255)) .nil 0 0 .nusw))
    (.sub (.offset .nil 4 (-1)) (.offset .nil 0 0) : Term 8 (.bv 8)) :=
  Term.diff_same_base _ _ _ _ _ _ _ _ _

def metadataEnv : Environment 8
  | .bool, _ => true
  | .bv bits, _ => BitVec.ofNat bits 0
  | .ptr, _ => ⟨3, 4, some 9⟩
  | .memory, _ => fun _ => 0

theorem wrapping_address_computed :
    ((Term.index (.fromBits (.bv 255)) .nil 4 (-1) .nuw : Term 8 .ptr).eval
      metadataEnv).addr = 2 := by decide

theorem wrapping_difference_computed :
    (Term.diff (.index (.fromBits (.bv 255)) .nil 4 (-1) .nuw)
      (.index (.fromBits (.bv 255)) .nil 0 0 .nusw) : Term 8 (.bv 8)).eval
      metadataEnv = 3 := by decide

/-- The common-address theorem also handles an unindexed base. -/
theorem diff_index_base {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) :
    Term.ObsEquiv (fun _ => True) (.diff (.index b xs c k f) b)
      (.sub (.offset xs c k) (.bv 0)) := by
  intro ρ _
  apply Term.diff_of_common_address _ _ (.addr b) (.offset xs c k) (.bv 0) ρ
  simp [Term.eval, Value.addr_add]

/-- Strengthening load resolution to equality of pointer records is false. -/
theorem load_resolve_not_identity :
    (Term.fromBits (.toBits (.var .ptr 0)) : Term 8 .ptr).eval metadataEnv ≠
      (Term.var .ptr 0 : Term 8 .ptr).eval metadataEnv := by decide

/-- Cancelling different bases without a premise would change the value. -/
theorem different_bases_cannot_cancel :
    (Term.diff (.index (.fromBits (.bv 1)) .nil 0 0 .plain)
      (.index (.fromBits (.bv 2)) .nil 0 0 .plain) : Term 8 (.bv 8)).eval metadataEnv ≠
      (Term.bv 0 : Term 8 (.bv 8)).eval metadataEnv := by decide

end SeaM.Pointer.ExactExamples
