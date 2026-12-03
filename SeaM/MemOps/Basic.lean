-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Syntax

/-! Circular byte-range semantics. Lengths are n-bit values, not Nat widths.
Copy has an explicit source snapshot and havoc an explicit shared memory. -/
namespace SeaM

/-- Exact circular membership used by the production memop read equations. -/
abbrev inRange {n : Nat} (dst len address : Address n) : Prop :=
  distance dst address < len.toNat

instance {n : Nat} (dst len address : Address n) : Decidable (inRange dst len address) :=
  inferInstanceAs (Decidable (distance dst address < len.toNat))

def rangeSet {n : Nat} (m : Memory n) (dst len : Address n) (value : Byte) : Memory n :=
  fun address => if inRange dst len address then value else m address

def rangeCopy {n : Nat} (dstMem srcMem : Memory n) (dst src len : Address n) : Memory n :=
  fun address => if inRange dst len address then srcMem (src + (address - dst))
    else dstMem address

def rangeHavoc {n : Nat} (m havoc : Memory n) (dst len : Address n) : Memory n :=
  fun address => if inRange dst len address then havoc address else m address

@[simp] theorem inRange_zero {n : Nat} (dst address : Address n) :
    ¬ inRange dst 0 address := by simp [inRange]

theorem rangeSet_zero {n : Nat} (m : Memory n) (dst : Address n) (value : Byte) :
    rangeSet m dst 0 value = m := by funext a; simp [rangeSet, inRange]

theorem rangeCopy_zero {n : Nat} (md ms : Memory n) (dst src : Address n) :
    rangeCopy md ms dst src 0 = md := by funext a; simp [rangeCopy, inRange]

theorem rangeHavoc_zero {n : Nat} (m h : Memory n) (dst : Address n) :
    rangeHavoc m h dst 0 = m := by funext a; simp [rangeHavoc, inRange]

theorem rangeSet_hit {n : Nat} (m : Memory n) (dst len a : Address n) (v : Byte)
    (h : inRange dst len a) : rangeSet m dst len v a = v := by simp [rangeSet, h]

theorem rangeSet_skip {n : Nat} (m : Memory n) (dst len a : Address n) (v : Byte)
    (h : ¬ inRange dst len a) : rangeSet m dst len v a = m a := by simp [rangeSet, h]

theorem rangeCopy_hit {n : Nat} (md ms : Memory n) (dst src len a : Address n)
    (h : inRange dst len a) : rangeCopy md ms dst src len a = ms (src + (a-dst)) := by
  simp [rangeCopy, h]

theorem rangeCopy_skip {n : Nat} (md ms : Memory n) (dst src len a : Address n)
    (h : ¬ inRange dst len a) : rangeCopy md ms dst src len a = md a := by
  simp [rangeCopy, h]

theorem rangeHavoc_hit {n : Nat} (m hmem : Memory n) (dst len a : Address n)
    (h : inRange dst len a) : rangeHavoc m hmem dst len a = hmem a := by
  simp [rangeHavoc, h]

theorem rangeHavoc_skip {n : Nat} (m hmem : Memory n) (dst len a : Address n)
    (h : ¬ inRange dst len a) : rangeHavoc m hmem dst len a = m a := by
  simp [rangeHavoc, h]

/-- Full-range destination containment and a disjoint read footprint justify
skip. A zero length needs no containment of a positive-width access. -/
theorem outside_range_of_footprints {n : Nat} (dst len a : Address n)
    (A B : Address n → Prop) (hwrite : ∀ x, inRange dst len x → A x)
    (hread : B a) (hsep : ∀ x, A x → B x → False) : ¬ inRange dst len a := by
  intro h
  exact hsep a (hwrite a h) hread

/-! ## Constant-data fill

`sea.mem.fill` writes a list of constant bytes at a destination
(`docs/design/MemFill.md` at sea-mlir cfe9cc3). Under `--seam`, sea-mlir v0.6.1
keeps a fill of a byte memory as the term `mfill(M, d, n, data)` (`MEM_FILL`,
`include/sea/Expr/ExprOpArray.hh`); `sea-expand-mem-fill` turns every other fill
into one store per cell. `rangeFill` is the meaning of the term, for byte
memories and data without undefined bytes. -/

/-- `MFILL(M, d, bytes)` on a byte memory: the cell at circular distance `k`
from `d` holds byte `k` of the data when `k < data.length`, and keeps its old
value otherwise. The op verifier (`sea::verifyMemFillData`,
`lib/Dialect/Sea/SeaOps.cpp` at sea-mlir cd0e0cd) requires
`data.length < 2 ^ n`; then the written cells are exactly
`inRange d (BitVec.ofNat n data.length)` (`inRange_fillLength`). -/
def rangeFill {n : Nat} (m : Memory n) (d : Address n) (data : List Byte) : Memory n :=
  fun a => if h : distance d a < data.length then data[distance d a] else m a

/-- The in-order store expansion of a fill, as `sea-expand-mem-fill` emits it on a
byte memory: byte `i` of the data is stored at `d + (start + i)`, first byte first.
Use `start = 0`; the start index carries the recursion. -/
def fillStores {n : Nat} (m : Memory n) (d : Address n) : Nat → List Byte → Memory n
  | _, [] => m
  | i, b :: bs => fillStores (storeByte m (offset d i) b) d (i + 1) bs

theorem rangeFill_hit {n : Nat} (m : Memory n) (d a : Address n) (data : List Byte)
    (h : distance d a < data.length) : rangeFill m d data a = data[distance d a] := by
  simp [rangeFill, h]

theorem rangeFill_skip {n : Nat} (m : Memory n) (d a : Address n) (data : List Byte)
    (h : ¬ distance d a < data.length) : rangeFill m d data a = m a := by
  simp [rangeFill, h]

@[simp] theorem rangeFill_nil {n : Nat} (m : Memory n) (d : Address n) :
    rangeFill m d [] = m := by
  funext a; simp [rangeFill]

/-- With the verifier's bound, the fill writes exactly the circular range of
length `data.length`, so the `inRange` footprint lemmas apply to it. -/
theorem inRange_fillLength {n : Nat} (d a : Address n) (data : List Byte)
    (h : data.length < 2 ^ n) :
    inRange d (BitVec.ofNat n data.length) a ↔ distance d a < data.length := by
  simp [inRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem rangeFill_skip_inRange {n : Nat} (m : Memory n) (d a : Address n)
    (data : List Byte) (hl : data.length < 2 ^ n)
    (h : ¬ inRange d (BitVec.ofNat n data.length) a) : rangeFill m d data a = m a :=
  rangeFill_skip m d a data (fun h' => h ((inRange_fillLength d a data hl).mpr h'))

/-- Byte `k` of the data lands at `d + k` when `k` does not wrap. -/
theorem rangeFill_offset_hit {n : Nat} (m : Memory n) (d : Address n) (data : List Byte)
    (k : Nat) (hk : k < data.length) (hn : k < 2 ^ n) :
    rangeFill m d data (offset d k) = data[k] := by
  have hd := distance_offset_self d k hn
  simp only [rangeFill, hd, hk, ↓reduceDIte]

/-- Bytes past index `2 ^ n` are never read: only the first `2 ^ n` bytes matter. -/
theorem rangeFill_take {n : Nat} (m : Memory n) (d : Address n) (data : List Byte) :
    rangeFill m d (data.take (2 ^ n)) = rangeFill m d data := by
  funext a
  have hlt : distance d a < 2 ^ n := (a - d).isLt
  by_cases h : distance d a < data.length
  · have h' : distance d a < (data.take (2 ^ n)).length := by
      simp only [List.length_take]; omega
    rw [rangeFill_hit _ _ _ _ h', rangeFill_hit _ _ _ _ h, List.getElem_take]
  · have h' : ¬ distance d a < (data.take (2 ^ n)).length := by
      simp only [List.length_take]; omega
    rw [rangeFill_skip _ _ _ _ h', rangeFill_skip _ _ _ _ h]

/-- Distances from `d` and from `d + L` differ by `L`, modulo `2 ^ n`. -/
theorem distance_eq_offset_add {n : Nat} (d a : Address n) (L : Nat) :
    distance d a = (distance (offset d L) a + L) % 2 ^ n := by
  have he : a - d = (a - offset d L) + BitVec.ofNat n L := by
    simp only [offset, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc,
      BitVec.add_left_neg, BitVec.add_zero]
  simp only [distance, he, BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.add_mod_mod _ _ _

/-- An address at distance at least `L` from `d` is at distance `distance d a - L`
from `d + L`; an address closer to `d` is at least `2 ^ n - L` away from `d + L`. -/
theorem distance_offset_cases {n : Nat} (d a : Address n) (L : Nat) (hL : L ≤ 2 ^ n) :
    (L ≤ distance d a ∧ distance (offset d L) a = distance d a - L) ∨
    (distance d a < L ∧ 2 ^ n - L ≤ distance (offset d L) a) := by
  have h := distance_eq_offset_add d a L
  have hlt : distance (offset d L) a < 2 ^ n := (a - offset d L).isLt
  by_cases hs : distance (offset d L) a + L < 2 ^ n
  · rw [Nat.mod_eq_of_lt hs] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Split: a fill of `xs ++ ys` is a fill of `xs` followed by a fill of `ys` right
after it. The bound keeps `ys` from wrapping onto the cells of `xs`
(`SeaM.FillExamples.fill_split_needs_bound`). -/
theorem rangeFill_append {n : Nat} (m : Memory n) (d : Address n) (xs ys : List Byte)
    (h : xs.length + ys.length ≤ 2 ^ n) :
    rangeFill m d (xs ++ ys) = rangeFill (rangeFill m d xs) (offset d xs.length) ys := by
  funext a
  rcases distance_offset_cases d a xs.length (by omega) with ⟨hge, he⟩ | ⟨hlt, hge⟩
  · by_cases hy : distance d a - xs.length < ys.length
    · have h1 : distance d a < (xs ++ ys).length := by simp; omega
      have h2 : distance (offset d xs.length) a < ys.length := by omega
      rw [rangeFill_hit _ _ _ _ h1, rangeFill_hit _ _ _ _ h2]
      simp only [List.getElem_append_right hge, he]
    · have h1 : ¬ distance d a < (xs ++ ys).length := by simp; omega
      have h2 : ¬ distance (offset d xs.length) a < ys.length := by omega
      have h3 : ¬ distance d a < xs.length := by omega
      rw [rangeFill_skip _ _ _ _ h1, rangeFill_skip _ _ _ _ h2, rangeFill_skip _ _ _ _ h3]
  · have h1 : distance d a < (xs ++ ys).length := by simp; omega
    have h2 : ¬ distance (offset d xs.length) a < ys.length := by omega
    rw [rangeFill_hit _ _ _ _ h1, rangeFill_skip _ _ _ _ h2, rangeFill_hit _ _ _ _ hlt]
    simp only [List.getElem_append_left hlt]

theorem rangeFill_singleton {n : Nat} (m : Memory n) (d : Address n) (b : Byte) :
    rangeFill m d [b] = storeByte m d b := by
  funext a
  by_cases ha : a = d
  · subst ha; simp [rangeFill, storeByte, distance]
  · have hd : ¬ distance d a < 1 := by
      intro h
      have h0 : distance d a = 0 := by omega
      have hx := offset_distance d a
      rw [h0, offset_zero] at hx
      exact ha hx.symm
    simp [rangeFill, storeByte, ha, hd]

theorem offset_offset {n : Nat} (d : Address n) (i j : Nat) :
    offset (offset d i) j = offset d (i + j) := by
  simp only [offset, BitVec.add_assoc, BitVec.ofNat_add]

/-- The store expansion from start index `i` is a fill at `d + i`. -/
theorem fillStores_eq_rangeFill {n : Nat} (m : Memory n) (d : Address n) (i : Nat)
    (data : List Byte) (h : data.length ≤ 2 ^ n) :
    fillStores m d i data = rangeFill m (offset d i) data := by
  induction data generalizing m i with
  | nil => simp [fillStores]
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [fillStores, ih _ _ (by omega), ← List.singleton_append,
      rangeFill_append _ _ _ _ (by simp; omega), rangeFill_singleton, offset_offset]
    rfl

/-- Expansion: a fill equals the in-order chain of byte stores that
`sea-expand-mem-fill` emits on a byte memory. The bound is needed: past `2 ^ n`
bytes the chain wraps and a later store overwrites an earlier byte, while the
fill keeps the earlier one (`SeaM.FillExamples.fill_expansion_needs_bound`).
The op verifier guarantees the stronger `data.length < 2 ^ n`. -/
theorem rangeFill_eq_fillStores {n : Nat} (m : Memory n) (d : Address n)
    (data : List Byte) (h : data.length ≤ 2 ^ n) :
    rangeFill m d data = fillStores m d 0 data := by
  rw [fillStores_eq_rangeFill m d 0 data h, offset_zero]

/-- Runs: a fill of `k` copies of one byte is a memset of length `k`.
The bound is strict: at `k = 2 ^ n` the length wraps to 0
(`SeaM.FillExamples.fill_replicate_needs_bound`). -/
theorem rangeFill_replicate {n : Nat} (m : Memory n) (d : Address n) (k : Nat) (v : Byte)
    (hk : k < 2 ^ n) :
    rangeFill m d (List.replicate k v) = rangeSet m d (BitVec.ofNat n k) v := by
  funext a
  have hl : (List.replicate k v).length = k := List.length_replicate
  have hi := inRange_fillLength d a (List.replicate k v) (by omega)
  rw [hl] at hi
  by_cases h : distance d a < k
  · rw [rangeSet_hit _ _ _ _ _ (hi.mpr h), rangeFill_hit _ _ _ _ (by omega)]
    simp
  · rw [rangeSet_skip _ _ _ _ _ (fun h' => h (hi.mp h')), rangeFill_skip _ _ _ _ (by omega)]

/-! ## The read equation at the solver boundary

sea-mlir v0.6.1 (cfe9cc3) removes a read over a fill left in the query by the
read equation of the term (`MemOpTranslator`, `include/sea/Expr/MemOps.hh:602-617`;
`memopRead`, `:198-205`):

    select(mfill(M, d, n, data), j) = ite((j - d) <u n, lookup(j - d), select(M, j))
    lookup(k) = ite(k = 0, data[0], ite(k = 1, data[1], ... ite(k = n-2, data[n-2], data[n-1])))

(`fillLookup`, `MemOps.hh:176-194`; n = 1: lookup(k) = data[0]). `fillLookup`
below is that chain; `fillLookup_eq` is its meaning below the length and
`rangeFill_readEq` is the read equation. -/

/-- `lookup(k)` (`fillLookup`, `include/sea/Expr/MemOps.hh:176-194` at sea-mlir
cfe9cc3) from index `i`: the ite chain `ite(k = i, b_i, ite(k = i+1, b_{i+1}, … b_last))`,
the last byte the default. Use `i = 0`. The empty data (which the op verifier
rejects) looks up 0. -/
def fillLookup {n : Nat} (k : Address n) : Nat → List Byte → Byte
  | _, [] => 0
  | _, [b] => b
  | i, b :: bs => if k = BitVec.ofNat n i then b else fillLookup k (i + 1) bs

/-- The chain from index `i` at an offset `k` with `i ≤ k < i + data.length` is data
byte `k - i`, when the indices do not wrap. -/
theorem fillLookup_eq {n : Nat} (k : Address n) (i : Nat) (data : List Byte)
    (hi : i ≤ k.toNat) (hk : k.toNat < i + data.length) (hn : i + data.length ≤ 2 ^ n) :
    fillLookup k i data = data[k.toNat - i]'(by omega) := by
  induction data generalizing i with
  | nil => simp at hk; omega
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hk
      have : k.toNat - i = 0 := by omega
      simp [fillLookup, this]
    | cons c cs =>
      simp only [fillLookup]
      by_cases he : k = BitVec.ofNat n i
      · have : k.toNat - i = 0 := by
          rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hn; omega)]; omega
        rw [show (if k = BitVec.ofNat n i then b else fillLookup k (i + 1) (c :: cs)) = b from
          by simp [he]]
        simp only [this]; rfl
      · have hne : k.toNat ≠ i := by
          intro h'; apply he; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hn; omega)]; exact h'
        simp only [he, ↓reduceIte]
        simp only [List.length_cons] at hk hn ih
        rw [ih (i + 1) (by omega) (by omega) (by omega)]
        have : k.toNat - i = (k.toNat - (i + 1)) + 1 := by omega
        simp [this]

/-- `lookup(k)` is data byte `k` for every `k` below the length (`fillLookup` from 0). -/
theorem fillLookup_zero {n : Nat} (k : Address n) (data : List Byte)
    (hk : k.toNat < data.length) (hn : data.length ≤ 2 ^ n) :
    fillLookup k 0 data = data[k.toNat] := by
  rw [fillLookup_eq k 0 data (Nat.zero_le _) (by omega) (by omega)]
  simp

/-- **The read equation of a fill** (the boundary of sea-mlir cfe9cc3,
`include/sea/Expr/MemOps.hh:602-617`): a fill read at `j` is
`ite((j - d) <u n, lookup(j - d), M[j])` with `n` the data length at the address
width. Needs the verifier's bound `data.length < 2 ^ n`. -/
theorem rangeFill_readEq {n : Nat} (m : Memory n) (d j : Address n) (data : List Byte)
    (h : data.length < 2 ^ n) :
    rangeFill m d data j =
      if (j - d).toNat < (BitVec.ofNat n data.length).toNat then fillLookup (j - d) 0 data
      else m j := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  by_cases hk : (j - d).toNat < data.length
  · simp only [hk, ↓reduceIte]
    rw [rangeFill_hit m d j data hk, fillLookup_zero _ _ hk (by omega)]
    rfl
  · simp only [hk, ↓reduceIte]
    rw [rangeFill_skip m d j data hk]

end SeaM
