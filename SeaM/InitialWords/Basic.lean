-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.WideOps

/-! The semantic core of query-boundary initial-memory word encoding.
This does not model the C++ eligibility census, name allocation, or masked
linear-form implementation. Word arrays are identified only at block bases. -/
namespace SeaM.InitialWords

abbrev Words (n w : Nat) := Address n → BitVec (8 * w)

def base {n : Nat} (w : Nat) (a : Address n) : Address n :=
  BitVec.ofNat n (a.toNat - a.toNat % w)

def encode {n : Nat} (w : Nat) (m : Memory n) : Words n w :=
  fun a => readWide m a w

def decode {n w : Nat} (m : Words n w) : Memory n :=
  fun a => byte (m (base w a)) (a.toNat % w)

theorem base_offset {n : Nat} (w : Nat) (a : Address n) :
    offset (base w a) (a.toNat % w) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hr := Nat.mod_le a.toNat w
  simp only [offset, base, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat - a.toNat % w < 2 ^ n),
    Nat.mod_eq_of_lt (by omega : a.toNat % w < 2 ^ n)]
  have he : a.toNat - a.toNat % w + a.toNat % w = a.toNat := by omega
  rw [he, Nat.mod_eq_of_lt ha]

/-- Every byte memory has a word representation, including wrapping reads. -/
theorem decode_encode {n : Nat} (w : Nat) (hw : 0 < w) (m : Memory n) :
    decode (encode w m) = m := by
  funext a
  simp only [decode, encode, readWide]
  rw [byte_packLE _ w _ (Nat.mod_lt _ hw), base_offset]

/-- Re-encoding preserves every observation on decoded byte memory. -/
theorem observation_encode {n : Nat} (w : Nat) (hw : 0 < w)
    (P : Memory n → Prop) :
    (∃ m, P m) ↔ (∃ words : Words n w, P (decode words)) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨encode w m, by rwa [decode_encode w hw]⟩
  · rintro ⟨words, h⟩
    exact ⟨decode words, h⟩

/-- An aligned block cannot straddle the address-space boundary when its size
 divides that address space. This also admits a full-circle block. -/
theorem aligned_block_bound {n : Nat} (w : Nat) (_hw : 0 < w)
    (hd : w ∣ 2 ^ n) (a : Address n) (ha : Aligned a w) :
    a.toNat + w ≤ 2 ^ n := by
  have hmod : (2 ^ n) % w = 0 := Nat.mod_eq_zero_of_dvd hd
  have hlt := a.isLt
  have hqa := Nat.mod_add_div a.toNat w
  have hqn := Nat.mod_add_div (2 ^ n) w
  change a.toNat % w = 0 at ha
  have hq : a.toNat / w < (2 ^ n) / w := by
    by_cases h : a.toNat / w < (2 ^ n) / w
    · exact h
    · have hm := Nat.mul_le_mul_left w (Nat.le_of_not_gt h)
      omega
  have hm := Nat.mul_le_mul_left w (show a.toNat / w + 1 ≤ (2 ^ n) / w by omega)
  rw [Nat.mul_add] at hm
  omega

/-- Each byte of an aligned word has that word's block base and byte offset. -/
theorem aligned_offset {n : Nat} (w : Nat) (hw : 0 < w)
    (hd : w ∣ 2 ^ n) (a : Address n) (ha : Aligned a w)
    (k : Nat) (hk : k < w) :
    base w (offset a k) = a ∧ (offset a k).toNat % w = k := by
  have hb := aligned_block_bound w hw hd a ha
  have hkn : k < 2 ^ n := by omega
  have hsum : a.toNat + k < 2 ^ n := by omega
  have hv : (offset a k).toNat = a.toNat + k := by
    simp only [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hsum]
  have hr : (offset a k).toNat % w = k := by
    rw [hv, Nat.add_mod]
    change (a.toNat % w + k % w) % w = k
    rw [ha, Nat.zero_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  refine ⟨?_, hr⟩
  apply BitVec.eq_of_toNat_eq
  simp only [base, BitVec.toNat_ofNat]
  rw [hr, hv, Nat.add_sub_cancel, Nat.mod_eq_of_lt a.isLt]

/-- Replay direction: direct reads from arbitrary word models require true alignment.
The UNSAT direction instead uses `encode_read` and needs no alignment. -/
theorem aligned_read {n : Nat} (w : Nat) (hw : 0 < w)
    (hd : w ∣ 2 ^ n) (words : Words n w) (a : Address n)
    (ha : Aligned a w) :
    readWide (decode words) a w = words a := by
  unfold readWide
  have congr_pack : ∀ (len : Nat) (b c : Nat → Byte),
      (∀ k, k < len → b k = c k) → packLE b len = packLE c len := by
    intro len
    induction len with
    | zero => intros; rfl
    | succ len ih =>
      intro b c h
      simp only [packLE, ih b c (fun k hk => h k (by omega)), h len (by omega)]
  rw [congr_pack w _ (byte (words a)) (by
    intro k hk
    obtain ⟨hb, hr⟩ := aligned_offset w hw hd a ha k hk
    simp only [decode, hb, hr]), packLE_byte]

/-- Replay direction for production's power-of-two width and trusted alignment. -/
theorem promised_read {n p q : Nat} (hp : p ≤ n)
    (hle : 2 ^ p ≤ 2 ^ q) (words : Words n (2 ^ p)) (a : Address n)
    (ha : Aligned a (2 ^ q)) :
    readWide (decode words) a (2 ^ p) = words a := by
  exact aligned_read _ (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 hp) words a
    (aligned_pow2_of_le a hle ha)

/-- Word arrays are equivalent only on aligned indices; arbitrary unaligned
entries are not observations of the byte memory. -/
def SameBlocks {n w : Nat} (a b : Words n w) : Prop :=
  ∀ i, Aligned i w → a i = b i

theorem base_aligned {n : Nat} (w : Nat) (a : Address n) :
    Aligned (base w a) w := by
  have hr := Nat.mod_le a.toNat w
  have ha := a.isLt
  have he := Nat.mod_add_div a.toNat w
  unfold Aligned base
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat - a.toNat % w < 2 ^ n)]
  have hs : a.toNat - a.toNat % w = w * (a.toNat / w) := by omega
  rw [hs, Nat.mul_mod_right]

theorem decode_eq_iff {n : Nat} (w : Nat) (hw : 0 < w)
    (hd : w ∣ 2 ^ n) (a b : Words n w) :
    decode a = decode b ↔ SameBlocks a b := by
  constructor
  · intro h i hi
    rw [← aligned_read w hw hd a i hi, ← aligned_read w hw hd b i hi, h]
  · intro h
    funext i
    unfold decode
    rw [h (base w i) (base_aligned w i)]

/-- Any number of distinct source arrays can be encoded independently. -/
theorem family_observation_encode {n : Nat} {Key : Type}
    (w : Nat) (hw : 0 < w) (P : (Key → Memory n) → Prop) :
    (∃ m, P m) ↔ (∃ words : Key → Words n w, P (fun k => decode (words k))) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun k => encode w (m k), ?_⟩
    simpa only [decode_encode w hw] using hm
  · rintro ⟨words, h⟩
    exact ⟨fun k => decode (words k), h⟩

/-- Packing at every index makes direct reads exact, even at unaligned indices. -/
theorem encode_read {n : Nat} (w : Nat) (m : Memory n) (a : Address n) :
    encode w m a = readWide m a w := rfl

/-- Semantic read choices; decoded denotes byte-memory observation. Optimized
partial/masked formula definitions and proofs live in InitialWordsDecode. -/
inductive ReadKind where
  | direct
  | decoded

def evalRead {n w : Nat} (words : Words n w) : ReadKind → Address n → BitVec (8 * w)
  | .direct, a => words a
  | .decoded, a => readWide (decode words) a w

theorem encode_evalRead {n : Nat} (w : Nat) (hw : 0 < w) (m : Memory n)
    (kind : ReadKind) (a : Address n) :
    evalRead (encode w m) kind a = readWide m a w := by
  cases kind
  · exact encode_read w m a
  · simp only [evalRead, decode_encode w hw]

/-- Verdict direction: UNSAT of mixed word reads implies UNSAT of byte reads,
without an alignment premise. P may capture other fixed query inputs. -/
theorem words_unsat_sound {n : Nat} {I : Type} (w : Nat) (hw : 0 < w)
    (reads : I → ReadKind × Address n) (P : (I → BitVec (8 * w)) → Prop)
    (h : ∀ words : Words n w, ¬ P (fun i => evalRead words (reads i).1 (reads i).2)) :
    ∀ m : Memory n, ¬ P (fun i => readWide m (reads i).2 w) := by
  intro m hm
  apply h (encode w m)
  simpa only [encode_evalRead w hw] using hm

/-- Replay direction: alignment is required only at direct-read indices. -/
theorem words_sat_replay {n : Nat} {I : Type} (w : Nat) (hw : 0 < w)
    (hd : w ∣ 2 ^ n) (reads : I → ReadKind × Address n)
    (P : (I → BitVec (8 * w)) → Prop) (words : Words n w)
    (ha : ∀ i, (reads i).1 = .direct → Aligned (reads i).2 w)
    (h : P (fun i => evalRead words (reads i).1 (reads i).2)) :
    P (fun i => readWide (decode words) (reads i).2 w) := by
  have he : ∀ i, evalRead words (reads i).1 (reads i).2 =
      readWide (decode words) (reads i).2 w := by
    intro i
    cases hk : (reads i).1 with
    | direct => exact (aligned_read w hw hd words (reads i).2 (ha i hk)).symm
    | decoded => rfl
  simpa only [he] using h

end SeaM.InitialWords
