-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer

/-- Cancellation is an equation in modular arithmetic, with no no-wrap premise. -/
theorem Term.eq_cancel_add {n bits : Nat} (b x y : Term n (.bv bits)) :
    Term.ObsEquiv (fun _ => True) (.eq (.add b x) (.add b y)) (.eq x y) := by
  intro ρ _
  apply Bool.eq_iff_iff.mpr
  simp [observe, Term.eval, BitVec.add_right_inj]

/-- Semantic common-summand equations cover flattened and reordered sums. -/
theorem Term.eq_of_common_summand {n bits : Nat} (l r b x y : Term n (.bv bits)) :
    Term.ObsEquiv (fun ρ => l.eval ρ = b.eval ρ + x.eval ρ ∧
                            r.eval ρ = b.eval ρ + y.eval ρ)
      (.eq l r) (.eq x y) := by
  intro ρ ⟨hl, hr⟩
  apply Bool.eq_iff_iff.mpr
  simp [observe, Term.eval, hl, hr, BitVec.add_right_inj]

/-- Moving the numeral difference to the left is a cancellation instance. -/
theorem Term.eq_cancel_numeral {n bits : Nat} (s₁ s₂ c₁ c₂ : Term n (.bv bits)) :
    Term.ObsEquiv (fun _ => True) (.eq (.add s₁ c₁) (.add s₂ c₂))
      (.eq (.add s₁ (.sub c₁ c₂)) s₂) := by
  intro ρ _
  apply Term.eq_of_common_summand _ _ c₂ (.add s₁ (.sub c₁ c₂)) s₂ ρ
  simp only [Term.eval]
  constructor
  · calc
      s₁.eval ρ + c₁.eval ρ = s₁.eval ρ + ((c₁.eval ρ - c₂.eval ρ) + c₂.eval ρ) := by
        rw [BitVec.sub_add_cancel]
      _ = c₂.eval ρ + (s₁.eval ρ + (c₁.eval ρ - c₂.eval ρ)) := by ac_rfl
  · exact BitVec.add_comm _ _

/-- A view supplies address equations, not facts about pointer metadata. -/
theorem Term.ptrEq_common_address {n : Nat} (p q : Term n .ptr)
    (b x y : Term n (.bv n)) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = b.eval ρ + x.eval ρ ∧
                            (q.eval ρ).addr = b.eval ρ + y.eval ρ)
      (.ptrEq p q) (.eq x y) := by
  intro ρ ⟨hp, hq⟩
  apply Bool.eq_iff_iff.mpr
  simp [observe, Term.eval, Pointer.ptrEq, hp, hq, BitVec.add_right_inj]

/-- Placed values decide equality only under both layout equations. -/
theorem Term.ptrEq_layout {n : Nat} (p q : Term n .ptr) (a b : Address n) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = a ∧ (q.eval ρ).addr = b)
      (.ptrEq p q) (.bool (a == b)) := by
  intro ρ ⟨hp, hq⟩
  simp [observe, Term.eval, Pointer.ptrEq, hp, hq]

/-- Cancellation to a constant difference decides equality in either direction. -/
theorem Term.ptrEq_constant_difference {n : Nat} (p q : Term n .ptr) (d : Address n) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr - (q.eval ρ).addr = d)
      (.ptrEq p q) (.bool (d == 0)) := by
  intro ρ he
  apply Bool.eq_iff_iff.mpr
  simp only [observe, Term.eval, Pointer.ptrEq, beq_iff_eq, ← he]
  rw [BitVec.sub_eq_iff_eq_add]
  simp

/-- A divisor of the address-space size survives modular addition. -/
theorem address_dvd_add {n k : Nat} (hk : k ∣ 2^n) (x y : Address n)
    (hx : k ∣ x.toNat) (hy : k ∣ y.toNat) : k ∣ (x+y).toNat := by
  rw [BitVec.toNat_add]
  exact (Nat.dvd_mod_iff hk).mpr (Nat.dvd_add hx hy)

theorem address_dvd_mul {n k : Nat} (hk : k ∣ 2^n) (c x : Address n)
    (hc : k ∣ c.toNat) : k ∣ (c*x).toNat := by
  rw [BitVec.toNat_mul]
  exact (Nat.dvd_mod_iff hk).mpr (Nat.dvd_mul_right_of_dvd hc _)

/-- Semantic linear combination; no term recognizer is represented here. -/
def linearValue {n : Nat} : List (Address n × Address n) → Address n
  | [] => 0
  | (c,x) :: xs => c*x + linearValue xs

theorem linearValue_dvd {n k : Nat} (hk : k ∣ 2^n)
    (xs : List (Address n × Address n))
    (hc : ∀ cx ∈ xs, k ∣ cx.1.toNat) : k ∣ (linearValue xs).toNat := by
  induction xs with
  | nil => simp [linearValue]
  | cons cx xs ih =>
      apply address_dvd_add hk
      · exact address_dvd_mul hk _ _ (hc cx (by simp))
      · exact ih (fun cy hy => hc cy (by simp [hy]))

/-- A nonzero residue cannot disappear on addition of a divisible linear part. -/
theorem address_residue_ne_zero {n k : Nat} (hk : k ∣ 2^n) (x d : Address n)
    (hx : k ∣ x.toNat) (hd : ¬ k ∣ d.toNat) : x+d ≠ 0 := by
  intro he
  have hz : k ∣ (x+d).toNat := by simp [he]
  rw [BitVec.toNat_add] at hz
  have ha := (Nat.dvd_mod_iff hk).mp hz
  exact hd ((Nat.dvd_add_iff_right hx).mpr ha)

/-- Difference congruence proves disequality, even when arithmetic wraps. -/
theorem address_ne_of_linear_difference {n k : Nat} (hk : k ∣ 2^n)
    (a b d : Address n) (xs : List (Address n × Address n))
    (he : a-b = linearValue xs + d)
    (hc : ∀ cx ∈ xs, k ∣ cx.1.toNat) (hd : ¬ k ∣ d.toNat) : a ≠ b := by
  intro hab
  have hz : linearValue xs + d = 0 := by simpa [hab] using he.symm
  exact address_residue_ne_zero hk _ d (linearValue_dvd hk xs hc) hd hz

/-- Typed form of the congruence decision. The coefficient divisibility and
nonzero constant residue are checked numerically; the difference equation is
its semantic premise. Production fires with k = 2^t and 1 ≤ t ≤ n-1; endpoint cases are harmless. -/
theorem Term.ptrEq_linear_apart {n k : Nat} (hk : k ∣ 2^n)
    (p q : Term n .ptr) (d : Address n)
    (xs : List (Address n × Term n (.bv n)))
    (hc : ∀ cx ∈ xs, k ∣ cx.1.toNat) (hd : ¬ k ∣ d.toNat) :
    Term.ObsEquiv
      (fun ρ => (p.eval ρ).addr - (q.eval ρ).addr =
        linearValue (xs.map (fun cx => (cx.1, cx.2.eval ρ))) + d)
      (.ptrEq p q) (.bool false) := by
  intro ρ he
  have hne := address_ne_of_linear_difference hk (p.eval ρ).addr (q.eval ρ).addr d
    (xs.map (fun cx => (cx.1, cx.2.eval ρ))) he (by
      intro cy hy
      obtain ⟨cx, hcx, rfl⟩ := List.mem_map.mp hy
      exact hc cx hcx) hd
  simp [observe, Term.eval, Pointer.ptrEq, hne]

end SeaM.Pointer
