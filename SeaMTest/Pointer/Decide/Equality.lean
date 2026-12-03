-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Equality

namespace SeaM.Pointer.DecisionExamples

/-- An arbitrary symbolic multiple of eight plus one cannot denote zero. -/
theorem stride_residue (x : Term 8 (.bv 8)) :
    Term.ObsEquiv (fun _ => True)
      (.ptrEq (.fromBits (.add (.mul (.bv 8) x) (.bv 1))) (.fromBits (.bv 0)))
      (.bool false) := by
  intro ρ _
  apply Term.ptrEq_linear_apart (k := 8) (by decide)
    (.fromBits (.add (.mul (.bv 8) x) (.bv 1))) (.fromBits (.bv 0))
    1 [(8, x)] (by intro cx h; simp at h; subst cx; change 8 ∣ 8; decide) (by decide) ρ
  simp [Term.eval, linearValue]

theorem stride_residue_compiled (x : Term 8 (.bv 8)) (ρ : Environment 8) :
    (Term.ptrEq (.fromBits (.add (.mul (.bv 8) x) (.bv 1)))
      (.fromBits (.bv 0))).erase.expand.lower.eval (eraseEnv ρ) = false :=
  (stride_residue x).compiled _ _ rfl rfl ρ (eraseEnv ρ) (eraseEnv_related ρ) trivial

/-- Cancellation still holds for a shared base that wraps. -/
theorem wrapped_cancel :
    ((250 : BitVec 8) + 10 == 250 + 11) = ((10 : BitVec 8) == 11) := by decide

/-- A nonzero difference may arise from wraparound; it still decides equality. -/
theorem constant_difference (ρ : Environment 8) :
    (Term.ptrEq (.fromBits (.bv 0)) (.fromBits (.bv 255)) : Term 8 .bool).eval ρ = false := by
  exact Term.ptrEq_constant_difference (.fromBits (.bv 0)) (.fromBits (.bv 255))
    (1 : Address 8) ρ (by simp [Term.eval])

/-- The two layout equations allow numerically equal addresses despite distinct terms. -/
theorem layout_equal {n : Nat} (p q : Term n .ptr) (a : Address n) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = a ∧ (q.eval ρ).addr = a)
      (.ptrEq p q) (.bool true) := by
  simpa using Term.ptrEq_layout p q a a

/-- Without divisibility of the address-space size, wrapping destroys the residue. -/
theorem wrong_modulus_counterexample :
    3 ∣ (3 : Address 8).toNat ∧ ¬ 3 ∣ (1 : Address 8).toNat ∧
      (3 * 85 + 1 : Address 8) = 0 := by decide

/-- A divisible constant is not evidence of disequality. -/
theorem divisible_constant_counterexample :
    (8 * 31 + 8 : Address 8) = 0 := by decide

theorem no_apart_without_hk :
    ¬ (∀ (a b d : Address 8) (xs : List (Address 8 × Address 8)),
        a-b = linearValue xs+d → (∀ cx ∈ xs, 3 ∣ cx.1.toNat) →
        ¬ 3 ∣ d.toNat → a ≠ b) := by
  intro h
  exact h 0 0 1 [(3,85)] (by decide) (by decide) (by decide) rfl

theorem no_apart_without_hd :
    ¬ (∀ (a b d : Address 8) (xs : List (Address 8 × Address 8)),
        a-b = linearValue xs+d → (∀ cx ∈ xs, 8 ∣ cx.1.toNat) → a ≠ b) := by
  intro h
  exact h 0 0 8 [(8,31)] (by decide) (by decide) rfl

theorem same_base_stride_apart (b x y : Term 8 (.bv 8)) :
    Term.ObsEquiv (fun _ => True)
      (.ptrEq (.fromBits (.add (.add b (.mul (.bv 8) x)) (.bv 1)))
        (.fromBits (.add b (.mul (.bv 8) y)))) (.bool false) := by
  intro ρ _
  apply Term.ptrEq_linear_apart (k := 8) (by decide) _ _ 1 [(8,x),(248,y)]
    (by
      intro cx hc
      simp at hc
      rcases hc with rfl | rfl
      · change 8 ∣ 8; decide
      · change 8 ∣ 248; decide) (by decide) ρ
  simp only [Term.eval, linearValue, List.map, addr_fromRaw]
  generalize b.eval ρ = bv, x.eval ρ = xv, y.eval ρ = yv
  bv_omega

theorem constant_difference_zero (ρ : Environment 8) :
    (Term.ptrEq (.fromBits (.add (.bv 255) (.bv 1))) (.fromBits (.bv 0)) :
      Term 8 .bool).eval ρ = true :=
  Term.ptrEq_constant_difference (.fromBits (.add (.bv 255) (.bv 1)))
    (.fromBits (.bv 0)) (0 : Address 8) ρ (by simp [Term.eval])

end SeaM.Pointer.DecisionExamples
