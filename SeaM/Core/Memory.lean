-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std

/-! Byte memory and circular wide accesses. Widths in the metatheory are naturals. -/
namespace SeaM

abbrev Address (n : Nat) := BitVec n
abbrev Byte := BitVec 8
abbrev Memory (n : Nat) := Address n → Byte

/-- An access never revisits an address. The full address space is allowed. -/
structure Width (n : Nat) where
  bytes : Nat
  positive : 0 < bytes
  bounded : bytes ≤ 2 ^ n

def Width.one (n : Nat) : Width n :=
  ⟨1, by decide, Nat.two_pow_pos n⟩

def offset {n : Nat} (a : Address n) (k : Nat) : Address n :=
  a + BitVec.ofNat n k

def distance {n : Nat} (a x : Address n) : Nat := (x - a).toNat

def byte {w : Nat} (v : BitVec (8 * w)) (k : Nat) : Byte :=
  v.extractLsb' (8 * k) 8

/-- Extraction is exactly the corresponding base-256 digit. -/
theorem byte_toNat {w : Nat} (v : BitVec (8 * w)) (k : Nat) :
    (byte v k).toNat = v.toNat / 256 ^ k % 256 := by
  simp only [byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]


/-- Pack increasing-index bytes in little-endian order. -/
def packLE (b : Nat → Byte) : (w : Nat) → BitVec (8 * w)
  | 0 => 0
  | w + 1 => ((b w) ++ packLE b w).cast (by omega)

def readWide {n : Nat} (m : Memory n) (a : Address n) (w : Nat) : BitVec (8 * w) :=
  packLE (fun k => m (offset a k)) w

/-- Direct semantics: update the circular footprint, without a store loop. -/
def writeWide {n w : Nat} (m : Memory n) (a : Address n)
    (v : BitVec (8 * w)) : Memory n :=
  fun x => if distance a x < w then byte v (distance a x) else m x

def storeByte {n : Nat} (m : Memory n) (a : Address n) (b : Byte) : Memory n :=
  fun x => if x = a then b else m x

/-- The compiler's increasing-offset expansion; its length is independent of v's width. -/
def storeBytes {n w : Nat} (m : Memory n) (a : Address n)
    (v : BitVec (8 * w)) : Nat → Memory n
  | 0 => m
  | k + 1 => storeByte (storeBytes m a v k) (offset a k) (byte v k)

@[simp] theorem offset_zero {n : Nat} (a : Address n) : offset a 0 = a := by
  simp [offset]

theorem distance_offset_self {n : Nat} (a : Address n) (k : Nat) (hk : k < 2 ^ n) :
    distance a (offset a k) = k := by
  simp only [distance, offset, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem offset_distance {n : Nat} (a x : Address n) : offset a (distance a x) = x := by
  simp only [offset, distance, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_comm a, BitVec.sub_add_cancel]

theorem eq_offset_iff_distance {n : Nat} (a x : Address n) (k : Nat)
    (hk : k < 2 ^ n) : x = offset a k ↔ distance a x = k := by
  constructor
  · intro h; subst x; exact distance_offset_self a k hk
  · intro h; rw [← h]; exact (offset_distance a x).symm

theorem storeBytes_apply {n w : Nat} (m : Memory n) (a : Address n)
    (v : BitVec (8 * w)) (len : Nat) (hlen : len ≤ 2 ^ n) (x : Address n) :
    storeBytes m a v len x =
      if distance a x < len then byte v (distance a x) else m x := by
  induction len with
  | zero => simp [storeBytes]
  | succ k ih =>
    have hk : k < 2 ^ n := by omega
    simp only [storeBytes, storeByte, ih (by omega)]
    by_cases he : x = offset a k
    · have hd := (eq_offset_iff_distance a x k hk).mp he
      simp only [ite_eq_left he, hd, Nat.lt_succ_self, ↓reduceIte]
    · have hd : distance a x ≠ k := fun h => he ((eq_offset_iff_distance a x k hk).mpr h)
      have hc : distance a x < k + 1 ↔ distance a x < k := by omega
      simp [he, hc]

/-- General write expansion correctness, including accesses of exactly 2^n bytes. -/
theorem storeBytes_eq_writeWide {n w : Nat} (m : Memory n) (a : Address n)
    (v : BitVec (8 * w)) (hw : w ≤ 2 ^ n) :
    storeBytes m a v w = writeWide m a v := by
  funext x
  exact storeBytes_apply m a v w hw x

theorem packLE_bit (b : Nat → Byte) (w i : Nat) (hi : i < 8 * w) :
    (packLE b w).getLsbD i = (b (i / 8)).getLsbD (i % 8) := by
  induction w with
  | zero => omega
  | succ w ih =>
    simp only [packLE, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h : i < 8 * w
    · simp only [h, ↓reduceIte]
      exact ih h
    · have hd : i / 8 = w := by omega
      have hm : i % 8 = i - 8 * w := by omega
      simp [h, hd, hm]

theorem packLE_byte {w : Nat} (v : BitVec (8 * w)) : packLE (byte v) w = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packLE_bit _ _ _ hi]
  simp only [byte, BitVec.getLsbD_extractLsb']
  have hm : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : 8 * (i / 8) + i % 8 = i := by omega
  simp [hm, he]

theorem byte_packLE (b : Nat → Byte) (w k : Nat) (hk : k < w) :
    byte (packLE b w) k = b k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [packLE_bit _ _ _ (by omega)]
  have hd : (8 * k + i) / 8 = k := by omega
  have hm : (8 * k + i) % 8 = i := by omega
  rw [hd, hm]

theorem readWide_one {n : Nat} (m : Memory n) (a : Address n) :
    readWide m a 1 = m a := by
  simp [readWide, packLE]

theorem writeWide_one {n : Nat} (m : Memory n) (a : Address n) (v : Byte) :
    writeWide (w := 1) m a v = storeByte m a v := by
  funext x
  by_cases h : x = a
  · subst x
    simp [writeWide, storeByte, distance, byte]
  · have hn : ¬ distance a x < 1 := by
      intro hd
      have he : distance a x = 0 := by omega
      have hx := offset_distance a x
      rw [he, offset_zero] at hx
      exact h hx.symm
    simp [writeWide, storeByte, h, hn]

theorem read_write_hit {n w : Nat} (m : Memory n) (a : Address n)
    (v : BitVec (8 * w)) (hw : w ≤ 2 ^ n) :
    readWide (writeWide m a v) a w = v := by
  calc
    _ = packLE (byte v) w := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [readWide, packLE_bit _ _ _ hi]
      have hk : i / 8 < w := by omega
      simp [writeWide, distance_offset_self a (i / 8) (by omega), hk]
    _ = v := packLE_byte v

theorem distance_offset {n : Nat} (a b : Address n) (k : Nat) :
    distance a (offset b k) = (distance a b + k) % 2 ^ n := by
  have he : offset b k - a = (b - a) + BitVec.ofNat n k := by
    simp only [offset, BitVec.sub_eq_add_neg]
    ac_rfl
  simp only [distance, he, BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.add_mod_mod _ _ _

/-- A read fully contained in the written value's byte order extracts its slice. -/
theorem read_write_sub {n w r : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * w)) (hw : w ≤ 2 ^ n)
    (hsub : distance a b + r ≤ w) :
    readWide (writeWide m a v) b r = v.extractLsb' (8 * distance a b) (8 * r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 8 < r := by omega
  have hl : distance a b + i / 8 < w := by omega
  have hn : distance a b + i / 8 < 2 ^ n := by omega
  simp only [readWide, packLE_bit _ _ _ hi, writeWide, distance_offset,
    Nat.mod_eq_of_lt hn, hl, ↓reduceIte, byte, BitVec.getLsbD_extractLsb']
  have hm : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : 8 * (distance a b + i / 8) + i % 8 = 8 * distance a b + i := by omega
  simp [hm, hi, he]

/-- Separation is about complete byte footprints, not merely distinct starts. -/
def Separate {n : Nat} (a : Address n) (w : Nat) (b : Address n) (r : Nat) : Prop :=
  ∀ k, k < r → ¬ distance a (offset b k) < w

theorem read_write_separate {n w r : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * w)) (h : Separate a w b r) :
    readWide (writeWide m a v) b r = readWide m b r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [readWide, packLE_bit _ _ _ hi, writeWide]
  rw [ite_eq_right (h (i / 8) (by omega))]

theorem read_ite {n r : Nat} (p : Prop) [Decidable p] (m₁ m₂ : Memory n)
    (a : Address n) :
    readWide (if p then m₁ else m₂) a r =
      if p then readWide m₁ a r else readWide m₂ a r := by
  split <;> rfl

theorem distance_reverse {n : Nat} (a b : Address n) (hne : a ≠ b) :
    distance a b + distance b a = 2 ^ n := by
  by_cases h : a ≤ b
  · have hlt : a < b := by bv_omega
    simp only [distance, BitVec.toNat_sub_of_le h, BitVec.toNat_sub_of_lt hlt]
    have ha := a.isLt
    have hb := b.isLt
    omega
  · have hlt : b < a := by bv_omega
    have hle : b ≤ a := by bv_omega
    simp only [distance, BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_lt hlt]
    have ha := a.isLt
    have hb := b.isLt
    omega

theorem separate_of_circular_bounds {n : Nat} (a b : Address n) (w r : Nat)
    (hw : 0 < w) (hf : w ≤ distance a b) (hb : r ≤ distance b a) :
    Separate a w b r := by
  have hne : a ≠ b := by
    intro he; subst b
    simp [distance] at hf
    omega
  have hsum := distance_reverse a b hne
  intro k hk
  have hn : distance a b + k < 2 ^ n := by omega
  rw [distance_offset, Nat.mod_eq_of_lt hn]
  omega

/-- W-SKIP's two circular-distance comparisons suffice. -/
theorem read_write_skip {n w r : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * w)) (hw : 0 < w)
    (hf : w ≤ distance a b) (hb : r ≤ distance b a) :
    readWide (writeWide m a v) b r = readWide m b r :=
  read_write_separate m a b v (separate_of_circular_bounds a b w r hw hf hb)

def Span {n : Nat} (a : Address n) (w : Nat) (x : Address n) : Prop :=
  ∃ k, k < w ∧ x = offset a k

/-- A-INB uses the writer's and reader's own spans, plus footprint disjointness. -/
theorem separate_of_footprints {n : Nat} (a b : Address n) (w r : Nat)
    (A B : Address n → Prop)
    (ha : ∀ x, Span a w x → A x) (hb : ∀ x, Span b r x → B x)
    (hd : ∀ x, A x → B x → False) : Separate a w b r := by
  intro k hk hoverlap
  have hm : Span a w (offset b k) :=
    ⟨distance a (offset b k), hoverlap, (offset_distance a (offset b k)).symm⟩
  exact hd _ (ha _ hm) (hb _ ⟨k, hk, rfl⟩)

theorem distance_mod_eq_zero {n : Nat} (a b : Address n) (w : Nat)
    (hdiv : w ∣ 2 ^ n) (hc : a.toNat % w = b.toNat % w) :
    distance a b % w = 0 := by
  by_cases h : a ≤ b
  · rw [distance, BitVec.toNat_sub_of_le h]
    exact Nat.sub_mod_eq_zero_of_mod_eq hc.symm
  · have hlt : b < a := by bv_omega
    rw [distance, BitVec.toNat_sub_of_lt hlt]
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.sub_mod_eq_zero_of_mod_eq hc]

theorem width_le_distance_of_congruent {n : Nat} (a b : Address n) (w : Nat)
    (hdiv : w ∣ 2 ^ n) (hc : a.toNat % w = b.toNat % w) (hne : a ≠ b) :
    w ≤ distance a b := by
  have hm := distance_mod_eq_zero a b w hdiv hc
  have hp : distance a b ≠ 0 := by
    intro he
    have h := offset_distance a b
    rw [he, offset_zero] at h
    exact hne h
  by_cases h : w ≤ distance a b
  · exact h
  · have hl : distance a b < w := by omega
    rw [Nat.mod_eq_of_lt hl] at hm
    exact False.elim (hp hm)

/-- Congruent starts at a width dividing the address space either coincide or separate. -/
theorem read_write_congruent {n w : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * w)) (hw : 0 < w) (hbound : w ≤ 2 ^ n)
    (hdiv : w ∣ 2 ^ n) (hc : a.toNat % w = b.toNat % w) :
    readWide (writeWide m a v) b w = if a = b then v else readWide m b w := by
  by_cases he : a = b
  · subst b
    simp only [↓reduceIte]
    exact read_write_hit m a v hbound
  · rw [ite_eq_right he]
    exact read_write_skip m a b v hw
      (width_le_distance_of_congruent a b w hdiv hc he)
      (width_le_distance_of_congruent b a w hdiv hc.symm (Ne.symm he))

/-- W-ROW-CONGRUENT for every supported power-of-two width. -/
theorem read_write_pow2 {n p : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * 2 ^ p)) (hp : p ≤ n)
    (hc : a.toNat % 2 ^ p = b.toNat % 2 ^ p) :
    readWide (writeWide m a v) b (2 ^ p) =
      if a = b then v else readWide m b (2 ^ p) := by
  apply read_write_congruent m a b v
  · exact Nat.two_pow_pos p
  · exact Nat.pow_le_pow_right (by decide) hp
  · exact Nat.pow_dvd_pow 2 hp
  · exact hc

/-- Absolute alignment is one way, not the only way, to establish congruence. -/
theorem read_write_aligned {n p : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * 2 ^ p)) (hp : p ≤ n)
    (ha : a.toNat % 2 ^ p = 0) (hb : b.toNat % 2 ^ p = 0) :
    readWide (writeWide m a v) b (2 ^ p) =
      if a = b then v else readWide m b (2 ^ p) :=
  read_write_pow2 m a b v hp (ha.trans hb.symm)

end SeaM
