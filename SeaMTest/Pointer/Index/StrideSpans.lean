-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideSpans

namespace SeaM.Pointer.StrideSpanExamples

def w2 : Width 8 := ⟨2, by decide, by decide⟩
def w3 : Width 8 := ⟨3, by decide, by decide⟩

/-- Writer and reader have different widths; their stride classes are 0 and 4 mod 8. -/
theorem gap_eight (m : Int) :
    ¬ (-(w3.bytes : Int) < 8*m+4 ∧ 8*m+4 < (w2.bytes : Int)) := by
  simp only [w2, w3]
  omega

def Safe {n : Nat} (b : Term n .ptr) (xs ys : Indices n) (ρ : Environment n) : Prop :=
  (0 ≤ indexAddress b xs 0 0 .nusw ρ ∧ indexAddress b xs 0 0 .nusw ρ + 2 ≤ (2^n : Nat)) ∧
  (0 ≤ indexAddress b ys 4 0 .nusw ρ ∧ indexAddress b ys 4 0 .nusw ρ + 3 ≤ (2^n : Nat)) ∧
  (8 : Int) ∣ ys.integerSum .nusw ρ - xs.integerSum .nusw ρ

theorem unequal_width_skip (mem : Term 8 .memory) (b : Term 8 .ptr)
    (xs ys : Indices 8) (v : Term 8 (.bv 16)) :
    Term.ObsEquiv (Safe b xs ys)
      (.wselect w3 (.wstore w2 mem (.index b xs 0 0 .nusw) v 1)
        (.index b ys 4 0 .nusw) 1)
      (.wselect w3 mem (.index b ys 4 0 .nusw) 1) :=
  Term.wide_stride_skip mem b xs ys 0 0 4 0 8 .nusw .nusw w2 w3 v 1 1
    (by simpa using gap_eight)

theorem unequal_width_compiled (mem : Term 8 .memory) (b : Term 8 .ptr)
    (xs ys : Indices 8) (v : Term 8 (.bv 16)) (ρ : Environment 8) (h : Safe b xs ys ρ) :
    (Term.wselect w3 (.wstore w2 mem (.index b xs 0 0 .nusw) v 1)
      (.index b ys 4 0 .nusw) 1).erase.expand.lower.eval (eraseEnv ρ) =
    (Term.wselect w3 mem (.index b ys 4 0 .nusw) 1).erase.expand.lower.eval (eraseEnv ρ) :=
  (unequal_width_skip mem b xs ys v).compiled _ _ rfl rfl ρ (eraseEnv ρ)
    (eraseEnv_related ρ) h

/-- Touching endpoints are disjoint: the overlap interval has strict bounds. -/
theorem touching_endpoints : Separate (10 : Address 8) 2 12 3 := by
  apply separate_of_stride_gap _ _ 0 2 (by decide) (by decide)
  · exact ⟨0, by decide⟩
  · intro m
    simp

/-- An exact start alone does not bound a two-byte span. -/
theorem wrapping_span_overlaps : ¬ Separate (255 : Address 8) 2 0 1 := by
  intro h
  have hz := h 0 (by decide)
  exact absurd hz (by decide)

/-- The lattice exclusion test is not necessary for a fixed pair of addresses. -/
theorem fixed_pair_disjoint : Separate (0 : Address 8) 1 16 1 := by
  intro k hk
  have he : k = 0 := by omega
  subst k
  decide

theorem same_class_can_overlap : ∃ m : Int, -1 < 8*m+0 ∧ 8*m+0 < 1 :=
  ⟨0, by decide⟩

end SeaM.Pointer.StrideSpanExamples
