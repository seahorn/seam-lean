-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.LowZeroBits
import SeaM.Target.Linear

/-! # The trailing-zero count and the `zeroLow` recognizer

sea-mlir cfe9cc3:

* `LeafDecider::tz` (`include/sea/Expr/Ackermann.hh:197-205`): the trailing
  zeros of `x mod 2^w`, `w` for 0. Read by `congruentStarts`
  (`SeaMRules.hh:2437-2471`), `incongruent` (`:3580-3611`) and Ackermann's
  residue tests. Modelled by `tzb` (`tzNat` with fuel `w`).
* `BvRules::zeroLow` (`include/sea/Expr/BvRules.hh:774-810`): a lower bound of
  the low bits of a `w`-bit term that are zero for every assignment, `depth`
  levels down; read by `bv.eq.low-zero` (`:554-562`). Modelled by `zeroLow`.

`zeroLow_sound`: the count is low-zero evidence (`SeaM.LowZero`) of the term's
value, so `bv.eq.low-zero` (`eq_zeroLow`) needs no certificate. The C++ walks
n-ary operators; `Target` operators are binary, so an n-ary term is a nest of
binary ones and a fixed depth counts fewer levels: `zeroLow 1` of
`(4 + 8) + 16` is 0 where the C++ count of `4 + 8 + 16` at depth 1 is 2. The
re-associated term reaches the C++ count at a larger depth (`min`, `max` and
the capped sum are associative, and the count only grows with the depth,
`zeroLow_mono`); `zeroLow_sound` holds at every depth. `bvshl` by a numeral
(`:803-809`) is not a `Target` operator (`shiftLeftBy` is a product by `2^k`,
counted by the product case); its rule is `SeaM.LowZero.shiftLeft`.

`bv.eq.low-zero2` (`include/sea/Expr/BvRules.hh:563-574`) refutes `A + d = B`
with terms on both sides. It counts each side with C++ `BvRules::zeroLowSum`
(`:758-769`), modelled by
`zeroLowSum`; `eq_zeroLowSum` is its rule. -/
namespace SeaM

/-- Trailing zeros of `x` within `w` bits (`w` when the low `w` bits are 0). -/
def tzNat : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => if x % 2 = 0 then tzNat w (x / 2) + 1 else 0

/-- C++ `tz(x, w)` on a `w`-bit value (`Ackermann.hh:197-205`). -/
def tzb {w : Nat} (v : BitVec w) : Nat := tzNat w v.toNat

theorem tzNat_le : ∀ (w x : Nat), tzNat w x ≤ w
  | 0, _ => Nat.le_refl 0
  | w + 1, x => by
    unfold tzNat
    split
    · have := tzNat_le w (x / 2); omega
    · omega

/-- **`t ≤ tz(x)` iff `2^t` divides `x`**, for `t ≤ w`. -/
theorem le_tzNat_iff : ∀ (w x t : Nat), t ≤ w → (t ≤ tzNat w x ↔ x % 2 ^ t = 0)
  | 0, x, t, ht => by
    have : t = 0 := by omega
    subst this; simp [tzNat, Nat.mod_one]
  | w + 1, x, 0, _ => by simp [Nat.mod_one]
  | w + 1, x, t + 1, ht => by
    unfold tzNat
    split
    · rename_i h2
      have ih := le_tzNat_iff w (x / 2) t (by omega)
      have hx : x = 2 * (x / 2) := by omega
      have hm : x % 2 ^ (t + 1) = 2 * ((x / 2) % 2 ^ t) := by
        conv => lhs; rw [hx]
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_mod_mul_left]
      rw [hm]
      constructor
      · intro h; have := ih.mp (by omega); omega
      · intro h; exact Nat.succ_le_succ (ih.mpr (by omega))
    · rename_i h2
      constructor
      · intro h; omega
      · intro h
        have hd : 2 ∣ x := Nat.dvd_trans (Nat.dvd_of_pow_dvd (by omega : 1 ≤ t + 1)
          (Nat.dvd_refl _)) (Nat.dvd_of_mod_eq_zero h)
        omega

theorem tzb_le {w : Nat} (v : BitVec w) : tzb v ≤ w := tzNat_le w v.toNat

theorem le_tzb_iff {w t : Nat} (v : BitVec w) (ht : t ≤ w) : t ≤ tzb v ↔ v.toNat % 2 ^ t = 0 :=
  le_tzNat_iff w v.toNat t ht

/-- A value has `tzb` low zero bits. -/
theorem lowZero_tzb {w : Nat} (v : BitVec w) : LowZero (tzb v) v :=
  ⟨tzb_le v, Nat.dvd_of_mod_eq_zero ((le_tzb_iff v (tzb_le v)).mp (Nat.le_refl _))⟩

namespace Target

/-- C++ `BvRules::zeroLow(e, w, depth)` (`BvRules.hh:774-810`): a numeral its
`tz`; with depth left, a product the capped sum, a sum / or / xor the minimum,
an and the maximum, an ite the minimum of its branches; anything else 0. -/
def zeroLow {n : Nat} : {s : Ty} → Nat → Target n s → Nat
  | _, _, .bv v => tzb v
  | _, d + 1, .mul (bits := w) x y => min (zeroLow d x + zeroLow d y) w
  | _, d + 1, .add x y => min (zeroLow d x) (zeroLow d y)
  | _, d + 1, .bvOr x y => min (zeroLow d x) (zeroLow d y)
  | _, d + 1, .bvXor x y => min (zeroLow d x) (zeroLow d y)
  | _, d + 1, .bvAnd x y => max (zeroLow d x) (zeroLow d y)
  | _, d + 1, .ite _ x y => min (zeroLow d x) (zeroLow d y)
  | _, _, _ => 0

/-- Low-zero evidence at a bit-vector sort; nothing at the others. -/
def LZ {n : Nat} : (s : Ty) → s.Value n → Nat → Prop
  | .bv _, v, k => LowZero k v
  | _, _, _ => True

theorem LZ_zero {n : Nat} : ∀ (s : Ty) (v : s.Value n), LZ s v 0
  | .bv _, v => LowZero.trivial v
  | .bool, _ => trivial
  | .memory, _ => trivial

theorem zeroLow_sound_any {n : Nat} (ρ : Env n) :
    ∀ (d : Nat) {s : Ty} (t : Target n s), LZ s (t.eval ρ) (zeroLow d t) := by
  intro d
  induction d with
  | zero =>
    intro s t
    cases t with
    | bv v => exact lowZero_tzb v
    | _ => simp only [zeroLow]; exact LZ_zero _ _
  | succ d ih =>
    intro s t
    cases t with
    | bv v => exact lowZero_tzb v
    | mul x y =>
      have hx := ih x; have hy := ih y
      simp only [LZ, zeroLow, Target.eval] at hx hy ⊢
      rw [Nat.min_comm]
      exact LowZero.mul hx hy
    | add x y =>
      have hx := ih x; have hy := ih y
      simp only [LZ, zeroLow, Target.eval] at hx hy ⊢
      exact LowZero.add hx hy
    | bvOr x y =>
      have hx := ih x; have hy := ih y
      simp only [LZ, zeroLow, Target.eval] at hx hy ⊢
      exact LowZero.bvOr hx hy
    | bvXor x y =>
      have hx := ih x; have hy := ih y
      simp only [LZ, zeroLow, Target.eval] at hx hy ⊢
      exact LowZero.bvXor hx hy
    | bvAnd x y =>
      have hx := ih x; have hy := ih y
      simp only [LZ, zeroLow, Target.eval] at hx hy ⊢
      exact LowZero.bvAnd hx hy
    | ite c x y =>
      have hx := ih x; have hy := ih y
      cases s with
      | bv w =>
        simp only [LZ, zeroLow, Target.eval] at hx hy ⊢
        exact LowZero.ite _ hx hy
      | _ => exact trivial
    | _ => simp only [zeroLow]; exact LZ_zero _ _

/-- One more level never lowers the count. -/
theorem zeroLow_le_succ {n : Nat} :
    ∀ (d : Nat) {s : Ty} (t : Target n s), zeroLow d t ≤ zeroLow (d + 1) t := by
  intro d
  induction d with
  | zero =>
    intro s t
    cases t <;> simp [zeroLow]
  | succ d ih =>
    intro s t
    cases t with
    | mul x y =>
      have := ih x; have := ih y
      simp only [zeroLow]; omega
    | add x y =>
      have := ih x; have := ih y
      simp only [zeroLow]; omega
    | bvOr x y =>
      have := ih x; have := ih y
      simp only [zeroLow]; omega
    | bvXor x y =>
      have := ih x; have := ih y
      simp only [zeroLow]; omega
    | bvAnd x y =>
      have := ih x; have := ih y
      simp only [zeroLow]; omega
    | ite c x y =>
      have := ih x; have := ih y
      simp only [zeroLow]; omega
    | _ => simp [zeroLow]

/-- **The count only grows with the depth.** -/
theorem zeroLow_mono {n : Nat} {d d' : Nat} (h : d ≤ d') {s : Ty} (t : Target n s) :
    zeroLow d t ≤ zeroLow d' t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (zeroLow_le_succ _ t)

/-- **`zeroLow` is sound**: the count is low-zero evidence of the value. -/
theorem zeroLow_sound {n w : Nat} (d : Nat) (t : Target n (.bv w)) (P : Env n → Prop) :
    HasLowZero P (zeroLow d t) t :=
  fun ρ _ => zeroLow_sound_any ρ d t

/-- **`bv.eq.low-zero`** (`BvRules.hh:554-562`): `l = r` with `r` a numeral,
`z = zeroLow(l, w, 3)`, `z != 0` and `r mod 2^z != 0`: false. No premise, no
certificate. -/
theorem eq_zeroLow {n w : Nat} (P : Env n → Prop) (d : Nat) (l : Target n (.bv w))
    (v : BitVec w) (hv : v.toNat % 2 ^ zeroLow d l ≠ 0) :
    Equiv P (.eq l (.bv v)) (.bool false) :=
  eq_low_zero (zeroLow_sound d l P) v (fun h => hv (Nat.mod_eq_zero_of_dvd h))

/-- C++ `BvRules::zeroLowSum(terms, w)` (`include/sea/Expr/BvRules.hh:758-769`): the
count of the sum of a side's terms, computed without building the sum. A
single term is counted 3 levels down; for two terms or more the n-ary `bvadd`
takes one level, so each term is counted 2 levels down and the sum gets the
minimum. The C++ never counts an empty side; this model gives it `w`, the
count of the empty sum 0. -/
def zeroLowSum {n w : Nat} : List (Target n (.bv w)) → Nat
  | [] => w
  | [t] => zeroLow 3 t
  | t :: u :: ts => (t :: u :: ts).foldr (fun t z => min (zeroLow 2 t) z) w

/-- The minimum of the term counts is low-zero evidence of the sum. -/
theorem lowZero_addList_foldr {n w : Nat} (ρ : Env n) (d : Nat) :
    ∀ ts : List (Target n (.bv w)),
      LowZero (ts.foldr (fun t z => min (zeroLow d t) z) w) ((addList ts).eval ρ)
  | [] => LowZero.zero w
  | t :: ts => LowZero.add (zeroLow_sound_any ρ d t) (lowZero_addList_foldr ρ d ts)

/-- **`zeroLowSum` is sound**: its count is low-zero evidence of the sum of
the terms. -/
theorem zeroLowSum_sound {n w : Nat} (ts : List (Target n (.bv w))) (P : Env n → Prop) :
    HasLowZero P (zeroLowSum ts) (addList ts) := by
  intro ρ _
  match ts with
  | [] => exact LowZero.zero w
  | [t] =>
    have h : (addList [t]).eval ρ = t.eval ρ := by simp [addList, Target.eval]
    rw [h]
    exact zeroLow_sound_any ρ 3 t
  | t :: u :: ts => exact lowZero_addList_foldr ρ 2 (t :: u :: ts)

/-- **`bv.eq.low-zero2`** (`include/sea/Expr/BvRules.hh:563-574`): on the linear form
`A + d = B`, with `z` the minimum of `zeroLowSum` of the two sides and
`d mod 2^z != 0`, the equation is false. The C++ also requires `z != 0` and
`d != 0`; both follow from the residue premise. It also requires both sides
non-empty; the theorem holds without that premise. -/
theorem eq_zeroLowSum {n w : Nat} (P : Env n → Prop) (as bs : List (Target n (.bv w)))
    (d : BitVec w) (hd : d.toNat % 2 ^ min (zeroLowSum as) (zeroLowSum bs) ≠ 0) :
    Equiv P (.eq (linearForm as d) (addList bs)) (.bool false) :=
  eq_low_zero2 ((zeroLowSum_sound as P).weaken (Nat.min_le_left _ _))
    ((zeroLowSum_sound bs P).weaken (Nat.min_le_right _ _)) d
    (fun h => hd (Nat.mod_eq_zero_of_dvd h))

/-- A full firing of `bv.eq.low-zero2` at `w = 8`: `32x + 64z + 20 = 32y + 64z`.
The linear certificate cancels `64z` and leaves `32x + 20 = 32y`. Both sides
have 5 low zero bits, and 20 is not 0 mod 32, so the equation is false. -/
theorem linear_low_zero2_example {n : Nat} :
    let x : Target n (.bv 8) := .var (.bv 8) 0
    let y : Target n (.bv 8) := .var (.bv 8) 1
    let z : Target n (.bv 8) := .var (.bv 8) 2
    Equiv (fun _ => True)
      (.eq (.add (.add (.mul x (.bv 32)) (.mul z (.bv 64))) (.bv 20))
        (.add (.mul y (.bv 32)) (.mul z (.bv 64))))
      (.bool false) := by
  intro x y z
  let a : Target n (.bv 8) := .mul x (.bv 32)
  let b : Target n (.bv 8) := .mul y (.bv 32)
  let c : Target n (.bv 8) := .mul z (.bv 64)
  have ha : Equiv (fun _ => True) (.add (.add a c) (.bv 20)) (linearForm [a, c] 20) := by
    intro ρ _
    simp [linearForm, addList, Target.eval]
  have hb : Equiv (fun _ => True) (.add b c) (linearForm [b, c] 0) := by
    intro ρ _
    simp [linearForm, addList, Target.eval]
  have he := eq_linear_certificate (common := [c]) (left := [a]) (right := [b])
    20 0 ha hb (List.Perm.swap c a []) (List.Perm.swap c b [])
  have hca : zeroLowSum [a] = 5 := rfl
  have hcb : zeroLowSum [b] = 5 := rfl
  exact he.trans (eq_zeroLowSum _ [a] [b] (20 - 0) (by rw [hca, hcb]; decide))

/-- These are the model's counts for the two sides of `lowZero2_max_invalid`
(`8x + 8 = 32y`), so the max variant would use 5 and refute a solvable
equation. -/
theorem zeroLowSum2_max_counts :
    let x : Target 1 (.bv 8) := .var (.bv 8) 0
    let y : Target 1 (.bv 8) := .var (.bv 8) 1
    zeroLowSum [Target.mul x (.bv 8)] = 3 ∧ zeroLowSum [Target.mul y (.bv 32)] = 5 := by
  decide

/-- One term is counted at depth 3, several at depth 2 (the `bvadd` takes one
level). -/
theorem zeroLowSum_depth_example :
    let x : Target 1 (.bv 8) := .var (.bv 8) 0
    let t : Target 1 (.bv 8) := .mul (.mul (.mul x (.bv 2)) (.bv 2)) (.bv 2)
    zeroLowSum [t] = 3 ∧ zeroLowSum [t, t] = 2 := by
  decide

/-- The swapped orientation `32y + 64z = 32x + 64z + 20`: the certificate leaves
`32y + (-20) = 32x`, and `eq_linear_swap` turns it into `32x + 20 = 32y`. -/
theorem linear_low_zero2_swapped_example {n : Nat} :
    let x : Target n (.bv 8) := .var (.bv 8) 0
    let y : Target n (.bv 8) := .var (.bv 8) 1
    let z : Target n (.bv 8) := .var (.bv 8) 2
    Equiv (fun _ => True)
      (.eq (.add (.mul y (.bv 32)) (.mul z (.bv 64)))
        (.add (.add (.mul x (.bv 32)) (.mul z (.bv 64))) (.bv 20)))
      (.bool false) := by
  intro x y z
  let a : Target n (.bv 8) := .mul x (.bv 32)
  let b : Target n (.bv 8) := .mul y (.bv 32)
  let c : Target n (.bv 8) := .mul z (.bv 64)
  have ha : Equiv (fun _ => True) (.add b c) (linearForm [b, c] 0) := by
    intro ρ _
    simp [linearForm, addList, Target.eval]
  have hb : Equiv (fun _ => True) (.add (.add a c) (.bv 20)) (linearForm [a, c] 20) := by
    intro ρ _
    simp [linearForm, addList, Target.eval]
  have he := eq_linear_certificate (common := [c]) (left := [b]) (right := [a])
    0 20 ha hb (List.Perm.swap c b []) (List.Perm.swap c a [])
  have hs := eq_linear_swap (addList [b]) (addList [a]) (0 - 20)
  have hca : zeroLowSum [a] = 5 := rfl
  have hcb : zeroLowSum [b] = 5 := rfl
  exact (he.trans hs).trans (eq_zeroLowSum _ [a] [b] (-(0 - 20)) (by rw [hca, hcb]; decide))

end Target
end SeaM
