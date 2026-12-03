-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Basic
import SeaM.MemOps.Wide

/-! Word-block decoding: circular address arithmetic, concatenation and slices.
The definitions below describe decoder results independently of byte memory. -/
namespace SeaM.InitialWords

theorem offset_add {n : Nat} (a : Address n) (i j : Nat) :
    offset (offset a i) j = offset a (i + j) := by
  simp [offset, BitVec.ofNat_add, BitVec.add_assoc]

theorem aligned_block {n : Nat} (w : Nat) (hd : w ∣ 2^n)
    (a : Address n) (ha : Aligned a w) (q : Nat) :
    Aligned (offset a (q*w)) w := by
  unfold Aligned offset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
    Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mul_mod_left, ha]
  rfl

/-- Block lookup with an arbitrary natural byte offset, including many wraps. -/
def blockByte {n w : Nat} (words : Words n w) (a : Address n) (k : Nat) : Byte :=
  byte (words (offset a ((k / w) * w))) (k % w)

theorem blockByte_decode {n : Nat} (w : Nat) (hw : 0 < w) (hd : w ∣ 2^n)
    (words : Words n w) (a : Address n) (ha : Aligned a w) (k : Nat) :
    blockByte words a k = decode words (offset a k) := by
  have he : k / w * w + k % w = k := by
    have := Nat.mod_add_div k w
    rw [Nat.mul_comm w] at this
    omega
  have h := aligned_offset w hw hd (offset a (k / w * w))
    (aligned_block w hd a ha (k / w)) (k % w) (Nat.mod_lt _ hw)
  rw [offset_add, he] at h
  simp only [blockByte, decode, h.1, h.2]

/-- A byte slice across successive words. -/
def blockRead {n w : Nat} (words : Words n w) (a : Address n)
    (start r : Nat) : BitVec (8*r) :=
  packLE (fun k => blockByte words a (start+k)) r

theorem blockRead_decode {n : Nat} (w : Nat) (hw : 0 < w) (hd : w ∣ 2^n)
    (words : Words n w) (a : Address n) (ha : Aligned a w) (start r : Nat) :
    blockRead words a start r = readWide (decode words) (offset a start) r := by
  apply packLE_congr
  intro k _
  rw [blockByte_decode w hw hd words a ha, offset_add]

/-- Partial path: the numeral offset is the actual remainder of the address. -/
def partialRead {n w : Nat} (words : Words n w) (j : Address n) (r : Nat) :
    BitVec (8*r) := blockRead words (base w j) (j.toNat % w) r

theorem partialRead_decode {n : Nat} (w : Nat) (hw : 0 < w) (hd : w ∣ 2^n)
    (words : Words n w) (j : Address n) (r : Nat) :
    partialRead words j r = readWide (decode words) j r := by
  rw [partialRead, blockRead_decode w hw hd words _ (base_aligned w j), base_offset]

/-- The bit mask used in the masked path is precisely the aligned block base. -/
theorem mask_base {n p : Nat} (hp : p ≤ n) (a : Address n) :
    a &&& BitVec.ofNat n (2^n - 2^p) = base (2^p) a := by
  have hw := Nat.two_pow_pos p
  have hn : 2^p ≤ 2^n := Nat.pow_le_pow_right (by decide) hp
  have he : a.toNat - a.toNat % (2^p) = a.toNat / (2^p) * (2^p) := by
    have h := Nat.mod_add_div a.toNat (2^p)
    rw [Nat.mul_comm (2^p)] at h
    omega
  ext i hi
  simp only [base, BitVec.getElem_eq_testBit_toNat, he, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.testBit_and, Nat.testBit_mod_two_pow, hi, decide_true,
    Bool.true_and]
  have hm : 2^n - 2^p = 2^n - ((2^p-1)+1) := by omega
  rw [hm, Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i < p
  · simp [h, hi, show ¬ p ≤ i by omega]
  · simp [h, hi, show p ≤ i by omega, show i-p+p=i by omega]

/-- Increasing word addresses, highest-addressed word most significant. -/
def concatWords {n w : Nat} (words : Words n w) (a : Address n) :
    (count : Nat) → BitVec (8 * (count*w))
  | 0 => 0
  | count+1 => (words (offset a (count*w)) ++ concatWords words a count).cast
      (by simp [Nat.add_mul]; omega)

theorem byte_concatWords {n w : Nat} (words : Words n w) (a : Address n)
    (count k : Nat) (hk : k < count*w) :
    byte (concatWords words a count) k = blockByte words a k := by
  induction count with
  | zero => omega
  | succ count ih =>
    have hbound : k < count*w+w := by simpa [Nat.add_mul] using hk
    by_cases hlo : k < count*w
    · have hh := ih hlo
      rw [← hh]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [byte, concatWords, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [show i < 8 by omega, show 8*k+i < 8*(count*w) by omega]
    · have hw : 0 < w := by
        by_cases h : w = 0
        · simp [h] at hk
        · omega
      have he : k = count*w + (k-count*w) := by omega
      have hr : k-count*w < w := by omega
      have hd : k / w = count := Nat.div_eq_of_lt_le (by omega) hk
      have hm : k % w = k-count*w := by
        have h := Nat.mod_add_div k w
        rw [hd, Nat.mul_comm w] at h
        omega
      unfold blockByte
      rw [hd, hm]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [byte, concatWords, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_cast, BitVec.getLsbD_append]
      have hlo' : ¬ 8*k+i < 8*(count*w) := by omega
      have he' : 8*k+i-8*(count*w) = 8*(k-count*w)+i := by omega
      simp [show i < 8 by omega, hlo', he']

/-- Production constant extract of r consecutive bytes. -/
def slice {bits : Nat} (v : BitVec bits) (start r : Nat) : BitVec (8*r) :=
  v.extractLsb' (8*start) (8*r)

theorem slice_concatWords {n w : Nat} (words : Words n w) (a : Address n)
    (count start r : Nat) (hb : start+r ≤ count*w) :
    slice (concatWords words a count) start r = blockRead words a start r := by
  rw [← packLE_byte (slice (concatWords words a count) start r)]
  apply packLE_congr
  intro k hk
  have hb' : start+k < count*w := by omega
  rw [← byte_concatWords words a count (start+k) hb']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byte, slice, BitVec.getLsbD_extractLsb']
  simp [show i < 8 by omega, show 8*k+i < 8*r by omega,
    show 8*start+(8*k+i)=8*(start+k)+i by omega]

theorem cover_bytes (w : Nat) (hw : 0 < w) (last : Nat) :
    last < (last / w + 1)*w := by
  have hm := Nat.mod_lt last hw
  have he := Nat.mod_add_div last w
  rw [Nat.mul_comm w] at he
  rw [Nat.add_mul]
  omega

/-- The partial path's actual concatenation followed by one constant extract. -/
def partialDecode {n w : Nat} (words : Words n w) (j : Address n) (r : Nat) :
    BitVec (8*r) :=
  let o := j.toNat % w
  slice (concatWords words (base w j) ((o+r-1)/w+1)) o r

theorem partialDecode_correct {n : Nat} (w : Nat) (hw : 0 < w) (hd : w ∣ 2^n)
    (words : Words n w) (j : Address n) (r : Nat) (hr : 0 < r) :
    partialDecode words j r = readWide (decode words) j r := by
  unfold partialDecode
  rw [slice_concatWords words _ _ _ r (by
    have h := cover_bytes w hw (j.toNat % w+r-1)
    omega)]
  exact partialRead_decode w hw hd words j r

/-- Ascending equality tests, last offset used as default. This is the tree
produced by the reverse loop; each slice uses a constant extract offset. -/
def chooseSlice {bits p : Nat} (x : BitVec bits) (off : BitVec p)
    (cp r start : Nat) : Nat → BitVec (8*r)
  | 0 => slice x (start+cp) r
  | rest+1 => if off == BitVec.ofNat p start then slice x (start+cp) r
      else chooseSlice x off cp r (start+1) rest

theorem chooseSlice_selected {bits p : Nat} (x : BitVec bits) (off : BitVec p)
    (cp r start rest : Nat) (hlo : start ≤ off.toNat)
    (hhi : off.toNat ≤ start+rest) (hb : start+rest < 2^p) :
    chooseSlice x off cp r start rest = slice x (off.toNat+cp) r := by
  induction rest generalizing start with
  | zero =>
    have he : start = off.toNat := by omega
    simp [chooseSlice, he]
  | succ rest ih =>
    by_cases he : off.toNat = start
    · have hv : off = BitVec.ofNat p start := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2^p), he]
      simp [chooseSlice, hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : start < 2^p)]
    · have hv : off ≠ BitVec.ofNat p start := by
        intro h
        have hh := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2^p)] at hh
        exact he hh
      simp only [chooseSlice, beq_iff_eq, hv, ↓reduceIte]
      exact ih (start+1) (by omega) (by omega) (by omega)

/-- Production masked formula, with its constant already normalized to n bits.
The low offset is an extract, the base is BAND, and all arms are constant slices. -/
def maskedDecode {n p : Nat} (words : Words n (2^p)) (S c : Address n)
    (r : Nat) : BitVec (8*r) :=
  let w := 2^p
  let B := S &&& BitVec.ofNat n (2^n-w)
  let off := S.extractLsb' 0 p
  let qlo := c.toNat/w
  let cp := c.toNat%w
  let span := (w-1+cp+r-1)/w
  let x := concatWords words (offset B (qlo*w)) (span+1)
  chooseSlice x off cp r 0 (w-1)

theorem maskedDecode_correct {n p : Nat} (hp : p ≤ n)
    (words : Words n (2^p)) (S c : Address n) (r : Nat) (hr : 0 < r) :
    maskedDecode words S c r = readWide (decode words) (S+c) r := by
  have hw := Nat.two_pow_pos p
  have hd : 2^p ∣ 2^n := Nat.pow_dvd_pow 2 hp
  have ho : (S.extractLsb' 0 p).toNat = S.toNat % (2^p) := by
    simp [BitVec.extractLsb'_toNat]
  have hb : Aligned (base (2^p) S) (2^p) := base_aligned _ S
  dsimp only [maskedDecode]
  rw [mask_base hp S, chooseSlice_selected _ _ _ _ 0 (2^p-1)
    (by omega) (by have := (S.extractLsb' 0 p).isLt; omega) (by omega), ho]
  rw [slice_concatWords _ _ _ _ r (by
    have h := cover_bytes (2^p) hw (2^p-1+c.toNat%(2^p)+r-1)
    have hS := Nat.mod_lt S.toNat hw
    omega)]
  rw [blockRead_decode (2^p) hw hd words _ (aligned_block _ hd _ hb _), offset_add]
  have he : c.toNat / (2^p) * (2^p) + (S.toNat % (2^p) + c.toNat % (2^p)) =
      S.toNat % (2^p) + c.toNat := by
    have h := Nat.mod_add_div c.toNat (2^p)
    rw [Nat.mul_comm (2^p)] at h
    omega
  rw [he, ← offset_add, base_offset]
  simp [offset]

/-- The partial branch emits j-o, rather than a mask. -/
def partialDecodeAt {n w : Nat} (words : Words n w) (j : Address n)
    (o r : Nat) : BitVec (8*r) :=
  slice (concatWords words (j - BitVec.ofNat n o) ((o+r-1)/w+1)) o r

theorem partialDecodeAt_correct {n : Nat} (w : Nat) (hw : 0 < w) (hd : w ∣ 2^n)
    (words : Words n w) (j : Address n) (o r : Nat) (hr : 0 < r)
    (ho : o = j.toNat % w) :
    partialDecodeAt words j o r = readWide (decode words) j r := by
  subst o
  have hb : j - BitVec.ofNat n (j.toNat % w) = base w j := by
    have he := base_offset w j
    unfold offset at he
    calc
      j - BitVec.ofNat n (j.toNat % w) =
          (base w j + BitVec.ofNat n (j.toNat % w)) - BitVec.ofNat n (j.toNat % w) :=
        congrArg (fun x => x - BitVec.ofNat n (j.toNat % w)) he.symm
      _ = base w j := BitVec.add_sub_cancel _ _
  unfold partialDecodeAt
  rw [hb]
  exact partialDecode_correct w hw hd words j r hr

/-- If the symbolic part is aligned, the constant's remainder is the address
remainder. The linear-form analysis must establish this premise under layout. -/
theorem aligned_symbolic_remainder {n : Nat} (w : Nat) (hd : w ∣ 2^n)
    (S c : Address n) (ha : Aligned S w) :
    (S+c).toNat % w = c.toNat % w := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, ha, Nat.zero_add,
    Nat.mod_mod]

theorem partial_symbolic_correct {n : Nat} (w : Nat) (hw : 0 < w) (hd : w ∣ 2^n)
    (words : Words n w) (S c : Address n) (ha : Aligned S w)
    (r : Nat) (hr : 0 < r) :
    partialDecodeAt words (S+c) (c.toNat%w) r = readWide (decode words) (S+c) r := by
  exact partialDecodeAt_correct w hw hd words (S+c) _ r hr
    (aligned_symbolic_remainder w hd S c ha).symm

/-- Packing at every index makes block lookup exact without block alignment. -/
theorem blockByte_encode {n w : Nat} (hw : 0 < w) (m : Memory n)
    (b : Address n) (k : Nat) :
    blockByte (encode w m) b k = m (offset b k) := by
  have he : k / w * w + k % w = k := by
    have h := Nat.mod_add_div k w
    rw [Nat.mul_comm w] at h
    omega
  simp only [blockByte, encode, readWide]
  rw [byte_packLE _ w _ (Nat.mod_lt _ hw), offset_add, he]

/-- UNSAT direction: every numeral offset gives the original byte read under
encode. Remainder, alignment and divisibility premises are replay-only. -/
theorem partialDecodeAt_encode {n w : Nat} (hw : 0 < w) (m : Memory n)
    (j : Address n) (o r : Nat) (hr : 0 < r) :
    partialDecodeAt (encode w m) j o r = readWide m j r := by
  unfold partialDecodeAt
  rw [slice_concatWords _ _ _ _ r (by
    have h := cover_bytes w hw (o+r-1)
    omega)]
  apply packLE_congr
  intro k _
  rw [blockByte_encode hw]
  congr 1
  simp only [offset, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- Every mux arm is within the concatenation, not only the selected arm. -/
theorem masked_arm_bounds (w : Nat) (hw : 0 < w) (cp r k : Nat)
    (hr : 0 < r) (hk : k < w) :
    k + cp + r ≤ ((w-1+cp+r-1)/w+1)*w := by
  have h := cover_bytes w hw (w-1+cp+r-1)
  omega

theorem maskedDecode_encode {n p : Nat} (hp : p ≤ n)
    (m : Memory n) (S c : Address n) (r : Nat) (hr : 0 < r) :
    maskedDecode (encode (2^p) m) S c r = readWide m (S+c) r := by
  rw [maskedDecode_correct hp _ S c r hr, decode_encode _ (Nat.two_pow_pos _) m]

/-- Raw signed constants normalize by the existing bitvector conversion. -/
theorem maskedDecode_int {n p : Nat} (hp : p ≤ n)
    (words : Words n (2^p)) (S : Address n) (c : Int) (r : Nat) (hr : 0 < r) :
    maskedDecode words S (BitVec.ofInt n c) r =
      readWide (decode words) (S + BitVec.ofInt n c) r :=
  maskedDecode_correct hp words S _ r hr

end SeaM.InitialWords
