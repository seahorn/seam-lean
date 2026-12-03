-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Load
import SeaMTest.Pointer.Keyed.Syntax

namespace SeaM.Pointer.CompanionLoadExamples
open KeyedExamples

def zero : Term 8 .ptr := .fromBits (.bv 0)
/-- An integer overwrite changes the data bits but keeps this stored companion. -/
def stale : KeyedExpr 8 := .store (.var 0) zero (.fromBits (.bv 7))

/-- A stale candidate cannot change the address of an exact-mode load. -/
theorem stale_exact_address :
    ((CompanionExpr.exactLoad stale zero (.bv 9)).eval scalarEnv cells).addr = 9 := by decide

theorem stale_guard_fails :
    (CompanionExpr.guard stale zero (.bv 9)).eval scalarEnv cells = false := by decide

/-- Assume mode without its premise would return the wrong address. -/
theorem stale_assume_differs :
    ((CompanionExpr.read stale zero).eval scalarEnv cells).addr ≠ (9 : Address 8) := by decide

/-- The passing guard preserves the keyed record, not a raw pointer with the same bits. -/
theorem matching_record_metadata :
    ((CompanionExpr.exactLoad (.var 0) (addr 2) (.bv 2)).eval scalarEnv cells).metadata = some 2 := by decide

/-- Two reads share the same keyed environment in the query and its compilation. -/
def repeatedRead : CompanionExpr 8 .bool :=
  .eq (.toBits (.read (.var 0) zero)) (.toBits (.read (.var 0) zero))

theorem repeated_read_compiled (ρ : Environment 8) (σ : Env 8)
    (hρ : EnvRel ρ σ) (κ : KeyedEnv 8) :
    repeatedRead.compile.eval σ (eraseKeyedEnv κ) = true := by
  rw [CompanionExpr.compile_correct _ ρ σ hρ κ]
  simp [repeatedRead, CompanionExpr.eval, observe]

/-- A path-conditioned failed guard is now a Boolean term, not an external schema. -/
def violation (path : Term 8 .bool) (m : KeyedExpr 8) (p : Term 8 .ptr) (b : Term 8 (.bv 8)) :
    CompanionExpr 8 .bool :=
  .ite (.boolean path)
    (.ite (CompanionExpr.guard m p b) (.boolean (.bool false)) (.boolean (.bool true)))
    (.boolean (.bool false))

theorem violation_iff (path : Term 8 .bool) (m : KeyedExpr 8) (p : Term 8 .ptr)
    (b : Term 8 (.bv 8)) (ρ : Environment 8) (κ : KeyedEnv 8) :
    (violation path m p b).eval ρ κ = true ↔
      path.eval ρ = true ∧ (m.eval ρ κ (p.eval ρ).addr).addr ≠ b.eval ρ := by
  cases hp : path.eval ρ <;>
    simp [violation, CompanionExpr.eval, CompanionExpr.guard, Term.eval, hp]

theorem violation_sat (path : Term 8 .bool) (m : KeyedExpr 8) (p : Term 8 .ptr) (b : Term 8 (.bv 8)) :
    (∃ ρ κ, (violation path m p b).eval ρ κ = true) ↔
      (∃ σ κ, (violation path m p b).compile.eval σ κ = true) :=
  CompanionExpr.sat_iff _

end SeaM.Pointer.CompanionLoadExamples
