-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.LeafSplit
import SeaM.Pointer.Exact

/-! # `wideRelation` on numeral offsets of one base

C++ `Rules::wideRelation` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:2282-2324`):
for a write of `w` bytes at `i = b + x` and a read of `r` bytes at `j = b + y`
(one base, numeral offsets `x`, `y`, read unsigned by `numVal`), it computes
`kk = modPow2Sub(y, x, n)` and `back = modPow2Sub(x, y, n)` and answers

* Sub (Hit when `kk = 0` and `r = w`) with `k = kk` when `kk + r ≤ w`,
* Skip when `kk ≥ w` and `back ≥ r`,
* Super with `k = back` when `back + w ≤ r`,
* Unknown otherwise.

`wideRelNum` is that function; the theorems turn each answer into the
hypothesis its consumer takes (`Term.wite_leaf_sub`, `Term.wite_leaf_skip`
/ `read_write_skip`, `Term.wite_leaf_splice` / `Term.wide_splice`): `kk` and
`back` are the circular distances `distance i j` and `distance j i`. No
premise; the widths are those of `Width` (`0 < w`). -/
namespace SeaM.Pointer

inductive WRel where
  | unknown | hit | sub | skip | super
  deriving DecidableEq

/-- C++ `modPow2Sub(a, b, n)`. -/
def modPow2Sub (n : Nat) (a b : Int) : Nat := ((a - b) % 2 ^ n).toNat

/-- The numeral branch of `wideRelation` (`SeaMRules.hh:2299-2317`). -/
def wideRelNum (n w r x y : Nat) : WRel × Nat :=
  let kk := modPow2Sub n y x
  let back := modPow2Sub n x y
  if kk + r ≤ w then (if kk = 0 ∧ r = w then .hit else .sub, kk)
  else if kk ≥ w ∧ back ≥ r then (.skip, 0)
  else if back + w ≤ r then (.super, back)
  else (.unknown, 0)

/-- `modPow2Sub` of the offsets is the circular distance of the addresses. -/
theorem distance_numerals {n : Nat} (B : Address n) (x y : Nat) :
    distance (B + BitVec.ofNat n x) (B + BitVec.ofNat n y) = modPow2Sub n y x := by
  unfold distance modPow2Sub
  rw [address_add_sub_cancel, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast,
    show BitVec.ofInt n (y : Int) - BitVec.ofInt n (x : Int) = BitVec.ofInt n ((y : Int) - x) by
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg],
    BitVec.toNat_ofInt]
  have h2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  rw [h2]

/-- Sub / Hit: the read lies in the write at byte `k` (`Term.wite_leaf_sub`). -/
theorem wideRelNum_sub {n w r x y k : Nat} {rel : WRel} (B : Address n)
    (h : wideRelNum n w r x y = (rel, k)) (hr : rel = .sub ∨ rel = .hit) :
    distance (B + BitVec.ofNat n x) (B + BitVec.ofNat n y) = k ∧ k + r ≤ w := by
  rw [distance_numerals]
  unfold wideRelNum at h
  dsimp only at h
  split at h
  · simp only [Prod.mk.injEq] at h; exact ⟨h.2, h.2 ▸ by assumption⟩
  · split at h
    · simp only [Prod.mk.injEq] at h; rcases hr with rfl | rfl <;> simp at h
    · split at h
      · simp only [Prod.mk.injEq] at h; rcases hr with rfl | rfl <;> simp at h
      · simp only [Prod.mk.injEq] at h; rcases hr with rfl | rfl <;> simp at h

/-- Hit: the same address and width. -/
theorem wideRelNum_hit {n w r x y k : Nat} (B : Address n)
    (h : wideRelNum n w r x y = (.hit, k)) :
    B + BitVec.ofNat n x = B + BitVec.ofNat n y ∧ r = w := by
  unfold wideRelNum at h
  dsimp only at h
  split at h
  · split at h
    · rename_i h0
      refine ⟨?_, h0.2⟩
      have hd := distance_numerals B x y
      rw [h0.1] at hd
      unfold distance at hd
      have := BitVec.eq_of_toNat_eq (x := B + BitVec.ofNat n y - (B + BitVec.ofNat n x))
        (y := 0) (by simpa using hd)
      have := (BitVec.sub_eq_iff_eq_add.mp this)
      simpa using this.symm
    · simp at h
  · split at h
    · simp at h
    · split at h <;> simp at h

/-- Skip: the spans are separate (`read_write_skip`'s two distance bounds). -/
theorem wideRelNum_skip {n w r x y k : Nat} (B : Address n)
    (h : wideRelNum n w r x y = (.skip, k)) :
    w ≤ distance (B + BitVec.ofNat n x) (B + BitVec.ofNat n y) ∧
      r ≤ distance (B + BitVec.ofNat n y) (B + BitVec.ofNat n x) := by
  rw [distance_numerals, distance_numerals]
  unfold wideRelNum at h
  dsimp only at h
  split at h
  · split at h <;> simp at h
  · split at h
    · rename_i h0; exact ⟨h0.1, h0.2⟩
    · split at h <;> simp at h

/-- Skip as `Separate` (`Term.wite_leaf_skip`), for a write of positive width. -/
theorem wideRelNum_separate {n w r x y k : Nat} (B : Address n) (hw : 0 < w)
    (h : wideRelNum n w r x y = (.skip, k)) :
    Separate (B + BitVec.ofNat n x) w (B + BitVec.ofNat n y) r :=
  have hs := wideRelNum_skip B h
  separate_of_circular_bounds _ _ w r hw hs.1 hs.2

/-- Super: the write lies in the read at byte `k` (`Term.wite_leaf_splice`). -/
theorem wideRelNum_super {n w r x y k : Nat} (B : Address n)
    (h : wideRelNum n w r x y = (.super, k)) :
    distance (B + BitVec.ofNat n y) (B + BitVec.ofNat n x) = k ∧ k + w ≤ r := by
  rw [distance_numerals]
  unfold wideRelNum at h
  dsimp only at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · simp only [Prod.mk.injEq] at h; exact ⟨h.2, h.2 ▸ by assumption⟩
      · simp at h

end SeaM.Pointer
