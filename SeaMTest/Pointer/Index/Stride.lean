-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Stride

namespace SeaM.Pointer.StrideExamples

def env : Environment 8
  | .bool, _ => false
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def base : Term 8 .ptr := .fromBits (.bv 64)
def backwards : Indices 8 := .cons (.bv 255) 24 .nil

theorem signed_promise : IndexPromise base backwards 0 .nusw env := by
  constructor <;> simp [base, backwards, Indices.productsFit, indexFits,
    Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]

theorem signed_address :
    ((Term.index base backwards 0 0 .nusw).eval env).addr = 40 := by decide

theorem unsigned_promise_fails : ¬ IndexPromise base backwards 0 .nuw env := by
  intro h
  have hp := h.products.1
  simp [indexFits, indexInteger, Term.eval] at hp

/-- The divisor 24 need not divide the modulus 256 for an exact integer address. -/
theorem signed_stride_skip (m : Term 8 .memory) (v : Term 8 (.bv 8)) (tail : Entries 8) :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap m base (.cons 1 v tail)) (.index base backwards 0 0 .nusw))
      (.select (.smap m base tail) (.index base backwards 0 0 .nusw)) := by
  intro ρ _
  apply Term.smap_stride_skip_promised m base backwards 0 1 24 .nusw v tail (by decide) ρ
  constructor
  · constructor <;> simp [base, backwards, Indices.productsFit, indexFits,
    Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]
  · constructor
    · simp [base, Term.eval, fromRaw, Value.addr]
    · exact Indices.integerSum_dvd backwards 24 (by simp [backwards, Indices.stridesDivisible]) .nusw ρ

theorem signed_stride_compiled (m : Term 8 .memory) (v : Term 8 (.bv 8))
    (tail : Entries 8) (ρ : Environment 8) :
    (Term.select (.smap m base (.cons 1 v tail)) (.index base backwards 0 0 .nusw)).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.select (.smap m base tail) (.index base backwards 0 0 .nusw)).erase.expand.lower.eval (eraseEnv ρ) :=
  (signed_stride_skip m v tail).compiled _ _ rfl rfl ρ (eraseEnv ρ)
    (eraseEnv_related ρ) trivial

/-- P3 holds before adding K, but a negative K can wrap to the entry's address. -/
/- Production rejects the wrapping offset through its layout interval. -/
theorem negative_k_wraps :
    IndexPromise (.fromBits (.bv 0)) .nil 0 .nusw env ∧
    indexAddress (.fromBits (.bv 0)) .nil 0 (-1) .nusw env < 256 ∧
    ¬ (24 : Int) ∣ 255 - 0 - (-1) ∧
    ((Term.index (.fromBits (.bv 0)) .nil 0 (-1) .nusw).eval env).addr = 255 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> simp [Indices.productsFit, indexFits,
    Indices.integerSum, Term.eval, fromRaw, Value.addr]
  · decide
  · decide
  · decide

/-- Without the upper bound, a positive derived offset can likewise wrap. -/
theorem positive_k_wraps :
    0 ≤ indexAddress (.fromBits (.bv 0)) .nil 0 256 .nusw env ∧
    ¬ (24 : Int) ∣ 0 - 0 - 256 ∧
    ((Term.index (.fromBits (.bv 0)) .nil 0 256 .nusw).eval env).addr = 0 := by decide

theorem unsigned_promise :
    IndexPromise base (.cons (.bv 1) 24 .nil) 0 .nuw env := by
  constructor <;> simp [base, Indices.productsFit, indexFits,
    Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]

theorem unsigned_stride_skip (m : Term 8 .memory) (v : Term 8 (.bv 8)) (tail : Entries 8) :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap m base (.cons 1 v tail)) (.index base (.cons (.bv 1) 24 .nil) 0 0 .nuw))
      (.select (.smap m base tail) (.index base (.cons (.bv 1) 24 .nil) 0 0 .nuw)) := by
  intro ρ _
  apply Term.smap_stride_skip_promised m base (.cons (.bv 1) 24 .nil) 0 1 24 .nuw v tail (by decide) ρ
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp [base, Indices.productsFit, indexFits,
      Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]
  · simp [base, Term.eval, fromRaw, Value.addr]
  · change (24 : Int) ∣ 24
    decide

/-- This instance uses P2, with no explicit placement bound for the entry. -/
theorem signed_stride_p2 (m : Term 8 .memory) (v : Term 8 (.bv 8)) (tail : Entries 8) :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap m base (.cons 1 v tail)) (.index base backwards 0 0 .nusw))
      (.select (.smap m base tail) (.index base backwards 0 0 .nusw)) := by
  intro ρ _
  apply Term.smap_stride_skip_p2 m base backwards 0 1 24 v tail (by decide) (by decide) ρ
  constructor
  · constructor <;> simp [base, backwards, Indices.productsFit, indexFits,
      Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]
  · exact Indices.integerSum_dvd backwards 24 (by simp [backwards, Indices.stridesDivisible]) .nusw ρ

/-- Even this fixed slice of the byte rule fails if the read's lower bound is dropped. -/
/- Removing the lower-bound premise is unsound; current production checks it. -/
theorem no_skip_without_lower_bound :
    ¬ (∀ (k o : Int), k < 256 → (0 ≤ o ∧ o < 256) → ¬ (24 : Int) ∣ o-k →
      Term.ObsEquiv (fun _ => True)
        (.select (.smap (.constMem (.bv 0)) (.fromBits (.bv 0)) (.cons o (.bv 7) .nil))
          (.index (.fromBits (.bv 0)) .nil 0 k .nusw))
        (.bv 0 : Term 8 (.bv 8))) := by
  intro h
  have he := h (-1) 255 (by decide) (by decide) (by decide) env trivial
  exact absurd he (by decide)

/-- The read's upper bound is independently necessary. -/
theorem no_skip_without_upper_bound :
    ¬ (∀ (k o : Int), 0 ≤ k → (0 ≤ o ∧ o < 256) → ¬ (24 : Int) ∣ o-k →
      Term.ObsEquiv (fun _ => True)
        (.select (.smap (.constMem (.bv 0)) (.fromBits (.bv 0)) (.cons o (.bv 7) .nil))
          (.index (.fromBits (.bv 0)) .nil 0 k .nusw))
        (.bv 0 : Term 8 (.bv 8))) := by
  intro h
  have he := h 256 0 (by decide) (by decide) (by decide) env trivial
  exact absurd he (by decide)

/-- Signed P2 alone cannot justify an entry above its signed offset range. -/
theorem no_p2_skip_for_all_unsigned_offsets :
    ¬ (∀ (o : Int), (0 ≤ o ∧ o < 256) → ¬ (7 : Int) ∣ o →
      Term.ObsEquiv (fun ρ => IndexPromise base (.cons (.bv 200) 1 .nil) 0 .nusw ρ ∧
        (7 : Int) ∣ (Indices.cons (.bv 200) 1 .nil).integerSum .nusw ρ)
        (.select (.smap (.constMem (.bv 0)) base (.cons o (.bv 7) .nil))
          (.index base (.cons (.bv 200) 1 .nil) 0 0 .nusw))
        (.bv 0 : Term 8 (.bv 8))) := by
  intro h
  have hp : IndexPromise base (.cons (.bv 200) 1 .nil) 0 .nusw env := by
    constructor <;> simp [base, Indices.productsFit, indexFits,
      Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]
  have he := h 200 (by decide) (by decide) env ⟨hp, by decide⟩
  exact absurd he (by decide)

end SeaM.Pointer.StrideExamples
