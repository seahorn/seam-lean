-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Reassembly
import SeaMTest.Pointer.Companion.Load

namespace SeaM.Pointer.CompanionReassemblyExamples

def bytes16 (p : CompanionExpr 16 .ptr) : CompanionExpr 16 (.bv 16) :=
  .concat (.extract 8 8 (.toBits p)) (.extract 0 8 (.toBits p))

theorem bytes16_certificate (p : CompanionExpr 16 .ptr) :
    CompanionSliceAssembly (.toBits p) 0 16 (bytes16 p) :=
  .join (.slice 8 8) (.slice 0 8)

/-- The original value may itself be read from a keyed companion memory. -/
theorem loaded_pointer_compiled (m : KeyedExpr 16) (key : Term 16 .ptr)
    (ρ : Environment 16) (σ : Env 16) (hρ : EnvRel ρ σ) (κ : KeyedEnv 16) :
    (CompanionExpr.fromBits (bytes16 (.read m key))).compile.eval σ (eraseKeyedEnv κ) =
      (CompanionExpr.read m key).compile.eval σ (eraseKeyedEnv κ) :=
  (bytes16_certificate (.read m key)).compiled ρ σ hρ κ

def chunks24 (p : CompanionExpr 24 .ptr) : CompanionExpr 24 (.bv 24) :=
  .concat (.concat (.extract 20 4 (.toBits p)) (.extract 8 12 (.toBits p)))
    (.extract 0 8 (.toBits p))

theorem chunks24_certificate (p : CompanionExpr 24 .ptr) :
    CompanionSliceAssembly (.toBits p) 0 24 (chunks24 p) :=
  .join (.join (.slice 20 4) (.slice 8 12)) (.slice 0 8)

/-- A repeated condition inside a byte must be specialized in its branch. -/
def choiceBytes (c : CompanionExpr 16 .bool) (p q : CompanionExpr 16 .ptr) :
    CompanionExpr 16 (.bv 16) :=
  .concat (.ite c (.ite c (.extract 8 8 (.toBits p)) (.bvTerm (.bv 0)))
      (.extract 8 8 (.toBits q)))
    (.ite c (.extract 0 8 (.toBits p)) (.extract 0 8 (.toBits q)))

theorem choice_resolve (c : CompanionExpr 16 .bool) (p q : CompanionExpr 16 .ptr)
    (ρ : Environment 16) (κ : KeyedEnv 16) :
    ((CompanionExpr.fromBits (choiceBytes c p q)).eval ρ κ).addr =
      ((CompanionExpr.ite c p q).eval ρ κ).addr := by
  apply CompanionExpr.resolve_cases (P := fun _ _ => True) c _ p q
  · intro ρ κ h
    simpa only [choiceBytes, bytes16, CompanionExpr.eval, h.2, ↓reduceIte]
      using (bytes16_certificate p).resolve ρ κ
  · intro ρ κ h
    simpa only [choiceBytes, bytes16, CompanionExpr.eval, h.2, Bool.false_eq_true, ↓reduceIte]
      using (bytes16_certificate q).resolve ρ κ
  · trivial

theorem choice_compiled (c : CompanionExpr 16 .bool) (p q : CompanionExpr 16 .ptr)
    (ρ : Environment 16) (σ : Env 16) (hρ : EnvRel ρ σ) (κ : KeyedEnv 16) :
    (CompanionExpr.fromBits (choiceBytes c p q)).compile.eval σ (eraseKeyedEnv κ) =
      (CompanionExpr.ite c p q).compile.eval σ (eraseKeyedEnv κ) :=
  CompanionExpr.consumer_compiled _ _ ρ σ hρ κ (choice_resolve c p q ρ κ)

theorem no_swapped_certificate (ρ : Environment 16) (κ : KeyedEnv 16) :
    ¬ CompanionSliceAssembly (.bvTerm (.bv 0x1234) : CompanionExpr 16 (.bv 16)) 0 16
      (.concat (.extract 0 8 (.bvTerm (.bv (0x1234 : BitVec 16))))
        (.extract 8 8 (.bvTerm (.bv (0x1234 : BitVec 16))))) := by
  intro h
  have he := h.sound ρ κ
  simp only [CompanionExpr.eval, Term.eval] at he
  exact absurd he (by decide)

theorem no_gapped_certificate (ρ : Environment 16) (κ : KeyedEnv 16) :
    ¬ CompanionSliceAssembly (.bvTerm (.bv 0x0100) : CompanionExpr 16 (.bv 16)) 0 16
      (.concat (.extract 9 8 (.bvTerm (.bv (0x0100 : BitVec 16))))
        (.extract 0 8 (.bvTerm (.bv (0x0100 : BitVec 16))))) := by
  intro h
  have he := h.sound ρ κ
  simp only [CompanionExpr.eval, Term.eval] at he
  exact absurd he (by decide)

open KeyedExamples
/-- Address reconstruction does not reconstruct the candidate's metadata. -/
theorem reconstruction_not_record_equality :
    let p : CompanionExpr 8 .ptr := .read (.var 0) (addr 2)
    let bits := CompanionExpr.concat (.extract 4 4 (.toBits p)) (.extract 0 4 (.toBits p))
    ((CompanionExpr.fromBits bits).eval scalarEnv cells).addr = (p.eval scalarEnv cells).addr ∧
    (CompanionExpr.fromBits bits).eval scalarEnv cells ≠ p.eval scalarEnv cells := by
  decide

end SeaM.Pointer.CompanionReassemblyExamples
