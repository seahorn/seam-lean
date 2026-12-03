-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Consumers
import SeaMTest.Pointer.Companion.Load

namespace SeaM.Pointer.CompanionConsumerExamples
open KeyedExamples CompanionLoadExamples

theorem no_unconditional_compare_substitution :
    ¬ (∀ (m : KeyedExpr 8) (key : Term 8 .ptr) (bits : Term 8 (.bv 8))
      (q : CompanionExpr 8 .ptr) (ρ : Environment 8) (κ : KeyedEnv 8),
      (CompanionExpr.ptrEq (CompanionExpr.exactLoad m key bits) q).eval ρ κ =
        (CompanionExpr.ptrEq (.read m key) q).eval ρ κ) := by
  intro h
  have he := h stale zero (.bv 9) (.pointer (.fromBits (.bv 9))) scalarEnv cells
  exact absurd he (by decide)

theorem no_unconditional_diff_substitution :
    ¬ (∀ (m : KeyedExpr 8) (key : Term 8 .ptr) (bits : Term 8 (.bv 8))
      (q : CompanionExpr 8 .ptr) (ρ : Environment 8) (κ : KeyedEnv 8),
      (CompanionExpr.diff (CompanionExpr.exactLoad m key bits) q).eval ρ κ =
        (CompanionExpr.diff (.read m key) q).eval ρ κ) := by
  intro h
  have he := h stale zero (.bv 9) (.pointer (.fromBits (.bv 9))) scalarEnv cells
  exact absurd he (by decide)

/-- Program equality observes addresses, even when the loaded record carries metadata. -/
theorem equal_address_different_record :
    (CompanionExpr.ptrEq (CompanionExpr.exactLoad (.var 0) (addr 2) (.bv 2))
      (.pointer (addr 2))).eval scalarEnv cells = true ∧
    (CompanionExpr.exactLoad (.var 0) (addr 2) (.bv 2)).eval scalarEnv cells ≠
      (addr 2).eval scalarEnv := by decide

/-- A program may compare an object's end with its adjacent object's base.
The one-unit access premise required for disjoint-object reasoning fails. -/
theorem one_past_equals_adjacent_base :
    (CompanionExpr.ptrEq (.pointer (.index (addr 10) .nil 2 0 .plain))
      (.pointer (addr 12))).eval scalarEnv cells = true ∧
    ¬ rangeCond (10 : Address 8) (12 : Address 8) 2 1 := by
  unfold rangeCond
  decide

end SeaM.Pointer.CompanionConsumerExamples
