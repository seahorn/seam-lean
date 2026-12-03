-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaMTest.Pointer.Reassembly

namespace SeaM.Pointer.ConcatWitness

def splitBits (c : Term 16 .bool) (p : Term 16 .ptr) (raw : Term 16 (.bv 16)) :
    Term 16 (.bv 16) :=
  .concat (.ite c (.extract 8 8 (.toBits p)) (.extract 8 8 raw))
    (.ite c (.extract 0 8 (.toBits p)) (.extract 0 8 raw))

theorem resolve (c : Term 16 .bool) (p : Term 16 .ptr) (raw : Term 16 (.bv 16)) :
    Term.ObsEquiv (fun _ => True) (.fromBits (splitBits c p raw))
      (.ite c p (.fromBits raw)) := by
  apply Term.resolve_cases c
  · intro ρ h
    simpa only [splitBits, ReassemblyExamples.bytes16, observe, Term.eval, h.2, ↓reduceIte]
      using ReassemblyExamples.bytes16_resolve p ρ trivial
  · intro ρ h
    simp only [splitBits, observe, Term.eval, h.2, Bool.false_eq_true, ↓reduceIte,
      BitVec.extractLsb'_append_extractLsb']

def retained (raw : Term 16 (.bv 16)) : Term 16 .ptr :=
  .fromBits (.concat (.extract 8 8 raw) (.extract 0 8 raw))

/-- The actual concat-resolution firing precedes the BV merge of raw extracts. -/
theorem resolve_step (c : Term 16 .bool) (p : Term 16 .ptr) (raw : Term 16 (.bv 16)) :
    Term.ObsEquiv (fun _ => True) (.fromBits (splitBits c p raw)) (.ite c p (retained raw)) := by
  apply Term.resolve_cases c
  · intro ρ h
    simpa only [splitBits, ReassemblyExamples.bytes16, observe, Term.eval, h.2, ↓reduceIte]
      using ReassemblyExamples.bytes16_resolve p ρ trivial
  · intro ρ h
    simp only [splitBits, retained, observe, Term.eval, h.2, Bool.false_eq_true, ↓reduceIte]

/-- Exported names nd.0_0:bv1, obj.p:ptr16 and nd.1_0:bv16 each occupy slot 0
of their own source sort in the direct fixture. The driver now generates firing
sides and checks their match by rfl. In the memory fixture obj.t takes pointer
slot 0, so obj.p is slot 1 and resolve_step is instantiated accordingly. -/
def condition : Term 16 .bool := .eq (.var (.bv 1) 0) (.bv 1)
def pointer : Term 16 .ptr := .var .ptr 0
def raw : Term 16 (.bv 16) := .var (.bv 16) 0

theorem exported_resolution :
    Term.ObsEquiv (fun _ => True) (.fromBits (splitBits condition pointer raw))
      (.ite condition pointer (retained raw)) := resolve_step _ _ _

theorem exported_compiled (ρ : Environment 16) :
    (Term.fromBits (splitBits condition pointer raw)).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.ite condition pointer (retained raw)).erase.expand.lower.eval (eraseEnv ρ) :=
  exported_resolution.compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

end SeaM.Pointer.ConcatWitness
