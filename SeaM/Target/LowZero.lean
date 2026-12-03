-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Congruence

/-! Low-zero evidence describes values, independently of how a recognizer
finds it. Counts are bounded by the bit width; arithmetic wraps modulo 2^w. -/
namespace SeaM

/-- The lowest `k` bits vanish. The bound makes saturated counts explicit. -/
def LowZero {w : Nat} (k : Nat) (x : BitVec w) : Prop :=
  k ≤ w ∧ 2 ^ k ∣ x.toNat

namespace LowZero

theorem trivial (x : BitVec w) : LowZero 0 x := by
  simp [LowZero]

theorem zero (w : Nat) : LowZero w (0 : BitVec w) := by
  simp [LowZero]

theorem weaken {x : BitVec w} (h : LowZero j x) (hk : k ≤ j) : LowZero k x :=
  ⟨Nat.le_trans hk h.1, Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) h.2⟩

theorem add {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (min a b) (x + y) := by
  have ha := weaken hx (Nat.min_le_left a b)
  have hb := weaken hy (Nat.min_le_right a b)
  refine ⟨ha.1, ?_⟩
  rw [BitVec.toNat_add]
  exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 ha.1)).mpr (Nat.dvd_add ha.2 hb.2)

theorem mul {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (min w (a + b)) (x * y) := by
  refine ⟨Nat.min_le_left _ _, ?_⟩
  rw [BitVec.toNat_mul]
  apply (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_left w (a+b)))).mpr
  have hprod : 2 ^ (a+b) ∣ x.toNat * y.toNat := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul hx.2 hy.2
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right w (a+b))) hprod

theorem ite (c : Bool) {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (min a b) (if c then x else y) := by
  cases c
  · exact weaken hy (Nat.min_le_right a b)
  · exact weaken hx (Nat.min_le_left a b)

/-- Negation keeps every low zero bit. The value `-x` is `2^w - x` reduced
mod `2^w`, and `2^k` divides `2^w` because `k ≤ w`. -/
theorem neg {x : BitVec w} (hx : LowZero k x) : LowZero k (-x) := by
  have hw : 2 ^ k ∣ 2 ^ w := Nat.pow_dvd_pow 2 hx.1
  refine ⟨hx.1, ?_⟩
  rw [BitVec.toNat_neg]
  exact (Nat.dvd_mod_iff hw).mpr (Nat.dvd_sub hw hx.2)

/-- Subtraction, like addition, keeps the low zero bits that both operands
share. -/
theorem sub {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (min a b) (x - y) := by
  rw [BitVec.sub_eq_add_neg]
  exact add hx (neg hy)

/-- For `k ≤ w`, `2^k` divides `-d` exactly when it divides `d`. A rule may
therefore test the numeral on either side of an equation. -/
theorem dvd_neg_iff {k : Nat} (hk : k ≤ w) (d : BitVec w) :
    2 ^ k ∣ (-d).toNat ↔ 2 ^ k ∣ d.toNat := by
  constructor
  · intro h
    have := (neg (x := -d) ⟨hk, h⟩).2
    rwa [BitVec.neg_neg] at this
  · intro h
    exact (neg ⟨hk, h⟩).2

theorem ne {x y : BitVec w} (hx : LowZero k x) (hy : ¬ 2 ^ k ∣ y.toNat) :
    x ≠ y := by
  intro h
  exact hy (h ▸ hx.2)

end LowZero

namespace Target

/-- Low-zero evidence may depend on the same assumptions as a rewrite. -/
def HasLowZero {n w : Nat} (P : Env n → Prop) (k : Nat) (t : Target n (.bv w)) :=
  ∀ ρ, P ρ → LowZero k (t.eval ρ)

theorem HasLowZero.trivial {P : Env n → Prop} (x : Target n (.bv w)) :
    HasLowZero P 0 x := fun ρ _ => LowZero.trivial (x.eval ρ)

theorem HasLowZero.literal {P : Env n → Prop} {v : BitVec w}
    (hv : LowZero k v) : HasLowZero P k (.bv v) := fun _ _ => hv

theorem HasLowZero.weaken {P : Env n → Prop} {x : Target n (.bv w)}
    (hx : HasLowZero P j x) (hk : k ≤ j) : HasLowZero P k x :=
  fun ρ hp => LowZero.weaken (hx ρ hp) hk

theorem HasLowZero.add {P : Env n → Prop} {x y : Target n (.bv w)}
    (hx : HasLowZero P a x) (hy : HasLowZero P b y) :
    HasLowZero P (min a b) (.add x y) :=
  fun ρ hp => LowZero.add (hx ρ hp) (hy ρ hp)

theorem HasLowZero.mul {P : Env n → Prop} {x y : Target n (.bv w)}
    (hx : HasLowZero P a x) (hy : HasLowZero P b y) :
    HasLowZero P (min w (a+b)) (.mul x y) :=
  fun ρ hp => LowZero.mul (hx ρ hp) (hy ρ hp)

theorem HasLowZero.ite {P : Env n → Prop} (c : Target n .bool)
    {x y : Target n (.bv w)} (hx : HasLowZero P a x) (hy : HasLowZero P b y) :
    HasLowZero P (min a b) (.ite c x y) :=
  fun ρ hp => LowZero.ite (c.eval ρ) (hx ρ hp) (hy ρ hp)

/-- The numeral's residue contradicts the left side's low-zero evidence. -/
theorem eq_low_zero {P : Env n → Prop} {x : Target n (.bv w)}
    (hx : HasLowZero P k x) (v : BitVec w) (hv : ¬ 2 ^ k ∣ v.toNat) :
    Equiv P (.eq x (.bv v)) (.bool false) := by
  intro ρ hp
  have h := LowZero.ne (hx ρ hp) hv
  simp [Target.eval, h]

/-- **`bv.eq.low-zero2`** (`include/sea/Expr/BvRules.hh:563-574`): `A + d = B` is
false when every value of `A` and of `B` has its low `k` bits zero and `2^k`
does not divide the numeral `d`. If the equation held, `d` would equal
`B - A`, whose low `k` bits are zero (`LowZero.sub`). -/
theorem eq_low_zero2 {P : Env n → Prop} {A B : Target n (.bv w)}
    (hA : HasLowZero P k A) (hB : HasLowZero P k B) (d : BitVec w)
    (hd : ¬ 2 ^ k ∣ d.toNat) :
    Equiv P (.eq (.add A (.bv d)) B) (.bool false) := by
  intro ρ hp
  have hsub := LowZero.sub (hB ρ hp) (hA ρ hp)
  rw [Nat.min_self] at hsub
  have hne : A.eval ρ + d ≠ B.eval ρ := by
    intro h
    apply hd
    have hd' : d = B.eval ρ - A.eval ρ := by
      rw [← h, BitVec.add_comm, BitVec.add_sub_cancel]
    exact hd' ▸ hsub.2
  simp [Target.eval, hne]

/-- The swapped orientation `B + (-d) = A` of `A + d = B` gets the same
verdict: the test reads `d`, not `-d` (`LowZero.dvd_neg_iff`). -/
theorem eq_low_zero2_neg {P : Env n → Prop} {A B : Target n (.bv w)}
    (hA : HasLowZero P k A) (hB : HasLowZero P k B) (d : BitVec w)
    (hd : ¬ 2 ^ k ∣ d.toNat) :
    Equiv P (.eq (.add B (.bv (-d))) A) (.bool false) := by
  intro ρ hp
  have hk := (hA ρ hp).1
  exact eq_low_zero2 hB hA (-d) (by rwa [LowZero.dvd_neg_iff hk]) ρ hp

end Target

/-- Saturating the product count is necessary: the product wraps to zero. -/
theorem lowZero_mul_wrap : LowZero 8 ((16 : BitVec 8) * 16) := by
  exact LowZero.mul (a := 4) (b := 4) (by unfold LowZero; decide) (by unfold LowZero; decide)

/-- Addition cannot use the maximum of the operand counts. -/
theorem lowZero_add_max_invalid : ¬ LowZero 3 ((8 : BitVec 8) + 2) := by unfold LowZero; decide

/-- A count of zero supplies no disequality evidence. -/
theorem lowZero_zero_no_refusal (v : BitVec w) : 2 ^ 0 ∣ v.toNat := by simp

/-- `bv.eq.low-zero2` must take the minimum of the two side counts, not the
maximum. At `w = 8`, `8x + 8 = 32y` holds for `x = 3`, `y = 1`. The counts are
3 and 5; 8 is 0 mod `2^3` but not mod `2^5`, so the maximum would refute an
equation that has a solution. -/
theorem lowZero2_max_invalid :
    (8 : BitVec 8) * 3 + 8 = 32 * 1 ∧ ¬ 2 ^ 5 ∣ (8 : BitVec 8).toNat := by decide

/-- The divisor must divide `2^w`: low-zero evidence survives the wrap of
`A - B` because its divisor `2^k` divides `2^w`. Divisibility by 3 does not
survive it: at `w = 2`, 3 divides 0 and 3, but not `0 - 3 = 1`. -/
theorem lowZero2_modulus_invalid :
    3 ∣ (0 : BitVec 2).toNat ∧ 3 ∣ (3 : BitVec 2).toNat ∧
      ¬ 3 ∣ ((0 : BitVec 2) - 3).toNat := by decide

end SeaM
