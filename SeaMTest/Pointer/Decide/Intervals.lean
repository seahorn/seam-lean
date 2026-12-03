-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Intervals

namespace SeaM.Pointer.IntervalExamples

theorem byte_skip_compiled {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) (ρ : Environment n)
    (h : (0 ≤ (p.eval ρ).addr.toInt ∧ (p.eval ρ).addr.toInt ≤ 7) ∧
      (8 ≤ (q.eval ρ).addr.toInt ∧ (q.eval ρ).addr.toInt ≤ 15)) :
    (Term.select (.store m p v) q).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.select m q).erase.expand.lower.eval (eraseEnv ρ) := by
  apply (Term.row_skip_intervals m p q v 0 7 8 15 (Or.inl (by decide))).compiled
    _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ)
  exact h

theorem wrapping_base_still_cancels :
    (255+1 : Address 8) ≠ 255+2 := by decide

/-- Reusing ordinary sum bounds after overflow would exclude the actual value. -/
theorem overflow_breaks_sum_bounds : ¬ (100+100 ≤ (100+100 : Address 8).toInt) := by decide

/-- Closed intervals that meet at an endpoint do not establish disequality. -/
theorem endpoint_can_equal :
    (0 ≤ (7 : Address 8).toInt ∧ (7 : Address 8).toInt ≤ 7) ∧
    (7 ≤ (7 : Address 8).toInt ∧ (7 : Address 8).toInt ≤ 15) := by decide

theorem no_sum_bounds_without_no_wrap :
    ¬ (∀ (x y : Address 8) (lo₁ hi₁ lo₂ hi₂ : Int),
      (lo₁ ≤ x.toInt ∧ x.toInt ≤ hi₁) → (lo₂ ≤ y.toInt ∧ y.toInt ≤ hi₂) →
      lo₁+lo₂ ≤ (x+y).toInt ∧ (x+y).toInt ≤ hi₁+hi₂) := by
  intro h
  have he := h 100 100 100 100 100 100 (by decide) (by decide)
  exact absurd he (by decide)

/-- A signed interval crossing zero captures this join; one unsigned interval cannot. -/
theorem straddle_apart (c : Term 8 .bool) :
    Term.ObsEquiv (fun _ => True)
      (.ptrEq (.fromBits (.add (.ite c (.bv 254) (.bv 0)) (.bv 1)))
        (.fromBits (.bv 2))) (.bool false) := by
  intro ρ _
  apply Term.ptrEq_interval_apart _ _ (-1) 1 2 2 (Or.inl (by decide)) ρ
  cases hc : c.eval ρ <;> simp [Term.eval, hc] <;> decide

theorem no_unsigned_straddle_interval :
    ¬ (∃ lo hi : Nat, lo ≤ 255 ∧ 255 ≤ hi ∧ lo ≤ 0 ∧ 0 ≤ hi ∧ (hi < 2 ∨ 2 < lo)) := by
  omega

end SeaM.Pointer.IntervalExamples
