-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Wide

/-! Concrete fills: a 4-byte global, reads at decided offsets, and controls showing that the
size side conditions of the fill theorems are needed. -/
namespace SeaM.FillExamples

/-- The initializer of a 4-byte global. -/
def init : List Byte := [0x11, 0x22, 0x33, 0x44]

def zero (n : Nat) : Memory n := fun _ => 0

/-- The whole global read as one little-endian word is a numeral. -/
theorem init_word : fillValue init 0 4 = 0x44332211#32 := by decide

theorem read_whole_global (m : Memory 64) (g : Address 64) :
    readWide (rangeFill m g init) (offset g 0) 4 = 0x44332211#32 := by
  rw [wide_fill_hit m g init 0 4 (by decide) (by decide)]
  exact init_word

theorem read_after_global (m : Memory 64) (g : Address 64) :
    readWide (rangeFill m g init) (offset g 4) 8 = readWide m (offset g 4) 8 :=
  wide_fill_skip m g init 4 8 (by decide) (by decide)

section Straddle
variable (m : RangeExpr 64 .memory) (a : RangeExpr 64 (.bv 64))

/-- A read at `g + 2` straddling the end of the global: its first two bytes are constants and
the last two are selects of the old memory, each decided without a guard term. -/
example : RangeFill.piece m a init 2 0 = .core (.bv 0x33) := rfl
example : RangeFill.piece m a init 2 1 = .core (.bv 0x44) := rfl
example : RangeFill.piece m a init 2 2 = .select m (RangeExpr.atOffset a 2) := rfl
example : RangeFill.piece m a init 2 3 = .select m (RangeExpr.atOffset a 3) := rfl

/-- A read at `g - 2` (offset `2 ^ 64 - 2`) straddling the start: the offset wraps, so the first
two bytes are old and the last two are data bytes 0 and 1. -/
example : RangeFill.piece m a init (2 ^ 64 - 2) 0 = .select m (RangeExpr.atOffset a 0) := rfl
example : RangeFill.piece m a init (2 ^ 64 - 2) 1 = .select m (RangeExpr.atOffset a 1) := rfl
example : RangeFill.piece m a init (2 ^ 64 - 2) 2 = .core (.bv 0x11) := rfl
example : RangeFill.piece m a init (2 ^ 64 - 2) 3 = .core (.bv 0x22) := rfl
end Straddle

def w4 : Width 64 := ⟨4, by decide, by decide⟩

/-- The straddling read, through the rule. -/
example (m : RangeExpr 64 .memory) (d a : RangeExpr 64 (.bv 64)) (ρ : Env 64)
    (ha : a.eval ρ = offset (d.eval ρ) 2) :
    (RangeFill.before ⟨w4, .core (.var .memory 0), a, 1⟩ m d init).eval ρ =
      (RangeFill.mixed ⟨w4, .core (.var .memory 0), a, 1⟩ m init 2).eval ρ :=
  RangeFill.mixed_sound _ m d init 2 ρ ha

/-- Runs: four zero bytes are a memset of length 4. -/
example (m : Memory 64) (g : Address 64) :
    rangeFill m g (List.replicate 4 0) = rangeSet m g 4 0 :=
  rangeFill_replicate m g 4 0 (by decide)

/-- Control for `rangeFill_eq_fillStores`: with 3 bytes on a 2-cell memory the store chain wraps
and the last store wins at the destination, while the fill keeps byte 0. -/
theorem fill_expansion_needs_bound :
    fillStores (zero 1) 0 0 [1, 2, 3] 0 = 3 ∧ rangeFill (zero 1) 0 [1, 2, 3] 0 = 1 := by
  decide

/-- Control for `rangeFill_append`: without the bound the second part overwrites the first. -/
theorem fill_split_needs_bound :
    rangeFill (zero 1) 0 ([1, 2] ++ [3]) 0 = 1 ∧
      rangeFill (rangeFill (zero 1) 0 [1, 2]) (offset 0 [1, 2].length) [3] 0 = 3 := by
  decide

/-- Control for `wide_fill_hit`: the read at `d + 1` of 2 bytes lies inside the 3 data bytes,
but on a 2-cell memory it wraps and its second byte is data byte 0, not byte 2.
The data is longer than the verifier allows; within the verifier's bound the premise follows from
`k + r ≤ data.length`. -/
theorem fill_hit_needs_bound :
    readWide (rangeFill (zero 1) 0 [1, 2, 3]) (offset 0 1) 2 ≠ fillValue [1, 2, 3] 1 2 := by
  decide

/-- Control for `wide_fill_skip`: the read at `d + 1` of 4 bytes starts after the 1 data byte,
but on a 4-cell memory it wraps back onto the destination. -/
theorem fill_skip_needs_bound :
    readWide (rangeFill (zero 2) 0 [7]) (offset 0 1) 4 ≠ readWide (zero 2) (offset 0 1) 4 := by
  decide
/-- Control for `rangeFill_replicate`: at `k = 2 ^ n` the memset length wraps to 0 and writes
nothing, while the fill writes every cell. -/
theorem fill_replicate_needs_bound :
    rangeFill (zero 1) 0 (List.replicate 2 1) 0 ≠ rangeSet (zero 1) 0 (BitVec.ofNat 1 2) 1 0 := by
  decide

/-! ## The read equation of the boundary -/

/-- The lookup chain of the 4-byte initializer: data byte `k` below the length, and the last byte
(which the guard never selects) at every offset outside it. -/
example : fillLookup (3 : Address 8) 0 init = 0x44 ∧ fillLookup (2 : Address 8) 0 init = 0x33 ∧
    fillLookup (0 : Address 8) 0 init = 0x11 ∧ fillLookup (200 : Address 8) 0 init = 0x44 := by
  decide

/-- The read equation at every address of a 4-bit space, for the initializer at `14`, which wraps
around the end of the space: the equation and the fill agree everywhere. -/
theorem readEq_wrapping : ∀ j : Address 4,
    rangeFill (zero 4) 14 init j =
      if (j - 14).toNat < (BitVec.ofNat 4 init.length).toNat then fillLookup (j - 14) 0 init
      else zero 4 j := by
  decide

/-- Control for `rangeFill_readEq`: with 3 bytes on a 2-cell memory the length wraps to 1 at
the address width, so the guard misses byte 1, which the fill writes. -/
theorem fill_readEq_needs_bound :
    rangeFill (zero 1) 0 [1, 2, 3] 1 = 2 ∧
      ¬ ((1 - 0 : Address 1).toNat < (BitVec.ofNat 1 [1, 2, 3].length).toNat) := by
  decide

/-- The replicate rule at the syntax level, on a zero initializer of 4 bytes. -/
example (ρ : Env 64) (m : RangeExpr 64 .memory) (d : RangeExpr 64 (.bv 64)) :
    (RangeExpr.mfill m d [0, 0, 0, 0]).eval ρ =
      (RangeExpr.mset m d (.core (.bv 4)) (.core (.bv 0))).eval ρ :=
  RangeExpr.eval_mfill_splat ρ m d _ 0 (by decide) (by decide)

end SeaM.FillExamples
