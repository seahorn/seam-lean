-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.LowZero
import SeaM.Target.Bitwise

/-! Bitwise low-zero evidence and a constant-left-shift view.
The natural shift amount denotes the unsigned value of the source numeral. -/
namespace SeaM.LowZero

theorem bvAnd_left {x y : BitVec w} (hx : LowZero a x) : LowZero a (x &&& y) := by
  refine ⟨hx.1, Nat.dvd_of_mod_eq_zero ?_⟩
  simp [BitVec.toNat_and, Nat.and_mod_two_pow, Nat.mod_eq_zero_of_dvd hx.2]

theorem bvAnd_right {x y : BitVec w} (hy : LowZero b y) : LowZero b (x &&& y) := by
  rw [BitVec.and_comm]
  exact bvAnd_left hy

theorem bvAnd {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (max a b) (x &&& y) := by
  cases Nat.le_total a b with
  | inl h => simpa [Nat.max_eq_right h] using bvAnd_right (x := x) hy
  | inr h => simpa [Nat.max_eq_left h] using bvAnd_left (y := y) hx

theorem bvOr {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (min a b) (x ||| y) := by
  have ha := weaken hx (Nat.min_le_left a b)
  have hb := weaken hy (Nat.min_le_right a b)
  refine ⟨ha.1, Nat.dvd_of_mod_eq_zero ?_⟩
  simp [BitVec.toNat_or, Nat.or_mod_two_pow, Nat.mod_eq_zero_of_dvd ha.2,
    Nat.mod_eq_zero_of_dvd hb.2]

theorem bvXor {x y : BitVec w} (hx : LowZero a x) (hy : LowZero b y) :
    LowZero (min a b) (x ^^^ y) := by
  have ha := weaken hx (Nat.min_le_left a b)
  have hb := weaken hy (Nat.min_le_right a b)
  refine ⟨ha.1, Nat.dvd_of_mod_eq_zero ?_⟩
  simp [BitVec.toNat_xor, Nat.xor_mod_two_pow, Nat.mod_eq_zero_of_dvd ha.2,
    Nat.mod_eq_zero_of_dvd hb.2]

theorem shiftLeft {x : BitVec w} (hx : LowZero a x) (k : Nat) :
    LowZero (min w (k+a)) (x <<< k) := by
  refine ⟨Nat.min_le_left _ _, ?_⟩
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  apply (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_left w (k+a)))).mpr
  have hprod : 2 ^ (k+a) ∣ x.toNat * 2^k := by
    rw [Nat.add_comm k a, Nat.pow_add]
    exact Nat.mul_dvd_mul hx.2 (Nat.dvd_refl _)
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right w (k+a))) hprod

end SeaM.LowZero

namespace SeaM.Target

/-- Constant left shift as multiplication modulo 2^w. Amounts ≥ w yield zero. -/
def shiftLeftBy {n w : Nat} (k : Nat) (x : Target n (.bv w)) : Target n (.bv w) :=
  .mul x (.bv (BitVec.ofNat w (2^k)))

theorem shiftLeftBy_eval {n w : Nat} (k : Nat) (x : Target n (.bv w)) (ρ : Env n) :
    (shiftLeftBy k x).eval ρ = x.eval ρ <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp [shiftLeftBy, Target.eval, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mul_mod_mod]

theorem HasLowZero.bvAnd_left {P : Env n → Prop} {x y : Target n (.bv w)}
    (hx : HasLowZero P a x) : HasLowZero P a (.bvAnd x y) :=
  fun ρ hp => LowZero.bvAnd_left (hx ρ hp)

theorem HasLowZero.bvAnd_right {P : Env n → Prop} {x y : Target n (.bv w)}
    (hy : HasLowZero P b y) : HasLowZero P b (.bvAnd x y) :=
  fun ρ hp => LowZero.bvAnd_right (hy ρ hp)

theorem HasLowZero.bvAnd {P : Env n → Prop} {x y : Target n (.bv w)}
    (hx : HasLowZero P a x) (hy : HasLowZero P b y) :
    HasLowZero P (max a b) (.bvAnd x y) :=
  fun ρ hp => LowZero.bvAnd (hx ρ hp) (hy ρ hp)

theorem HasLowZero.bvOr {P : Env n → Prop} {x y : Target n (.bv w)}
    (hx : HasLowZero P a x) (hy : HasLowZero P b y) :
    HasLowZero P (min a b) (.bvOr x y) :=
  fun ρ hp => LowZero.bvOr (hx ρ hp) (hy ρ hp)

theorem HasLowZero.bvXor {P : Env n → Prop} {x y : Target n (.bv w)}
    (hx : HasLowZero P a x) (hy : HasLowZero P b y) :
    HasLowZero P (min a b) (.bvXor x y) :=
  fun ρ hp => LowZero.bvXor (hx ρ hp) (hy ρ hp)

theorem HasLowZero.shiftLeftBy {P : Env n → Prop} {x : Target n (.bv w)}
    (hx : HasLowZero P a x) (k : Nat) :
    HasLowZero P (min w (k+a)) (shiftLeftBy k x) := by
  intro ρ hp
  rw [shiftLeftBy_eval]
  exact LowZero.shiftLeft (hx ρ hp) k

theorem shiftLeftBy_zero {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (shiftLeftBy 0 x) x := by
  intro ρ _
  rw [shiftLeftBy_eval, BitVec.shiftLeft_zero]

theorem shiftLeftBy_large {n w : Nat} (x : Target n (.bv w)) (hk : w ≤ k) :
    Equiv (fun _ => True) (shiftLeftBy k x) (.bv 0) := by
  intro ρ _
  rw [shiftLeftBy_eval, BitVec.shiftLeft_eq_zero hk]
  rfl

theorem shiftLeftBy_literal {n w : Nat} (k : Nat) (v : BitVec w) :
    Equiv (fun _ => True) (shiftLeftBy k (.bv v) : Target n (.bv w))
      (.bv (v <<< k)) := by
  intro ρ _
  exact shiftLeftBy_eval k (.bv v) ρ

/-- Interpret a source bit-vector numeral as an unsigned amount, without
masking it to the data width or adopting host-language shift behavior. -/
theorem shiftLeftBy_bvAmount {n w s : Nat} (k : BitVec s)
    (x : Target n (.bv w)) (ρ : Env n) :
    (shiftLeftBy k.toNat x).eval ρ = x.eval ρ <<< k :=
  shiftLeftBy_eval k.toNat x ρ

/-- A sample certificate combines a mask, shift, and residue rejection. -/
theorem masked_shift_refusal {n : Nat} (x : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (.eq (shiftLeftBy 1 (.bvAnd x (.bv 252))) (.bv 6)) (.bool false) := by
  have hx : HasLowZero (fun _ => True) 0 x := HasLowZero.trivial x
  have hm : HasLowZero (fun _ => True) 2 (.bv (252 : BitVec 8) : Target n (.bv 8)) :=
    HasLowZero.literal (by unfold LowZero; decide)
  exact eq_low_zero ((hx.bvAnd hm).shiftLeftBy 1) 6 (by decide)

end SeaM.Target

namespace SeaM

/-- OR and XOR cannot use AND's maximum-count rule. -/
theorem lowZero_or_max_invalid : ¬ LowZero 3 ((8 : BitVec 8) ||| 2) := by
  unfold LowZero; decide

theorem lowZero_xor_max_invalid : ¬ LowZero 3 ((8 : BitVec 8) ^^^ 2) := by
  unfold LowZero; decide

end SeaM
