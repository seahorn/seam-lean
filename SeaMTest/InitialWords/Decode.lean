-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Decode

namespace SeaM.InitialWords.DecodeExamples

def ramp : Memory 4 := fun a => BitVec.ofNat 8 (7*a.toNat+3)
def words : Words 4 4 := encode 4 ramp

theorem partial_wrap :
    partialDecodeAt words 15 3 5 = readWide ramp 15 5 := by decide

theorem masked_wrap :
    maskedDecode (p := 2) words 13 7 8 = readWide ramp (13+7) 8 := by decide

theorem masked_negative_constant :
    maskedDecode (p := 2) words 2 (BitVec.ofInt 4 (-7)) 5 =
      readWide ramp (2 + BitVec.ofInt 4 (-7)) 5 := by decide

theorem masked_multiple_wraps :
    maskedDecode (p := 2) words 15 15 31 = readWide ramp (15+15) 31 := by decide

theorem masked_full_circle_word :
    maskedDecode (p := 4) (encode 16 ramp) 15 7 19 = readWide ramp (15+7) 19 := by decide

/-- Differential witness for c-c0. The mutant examples illustrate observable
errors; the correctness theorems and positive examples guard the definitions. -/
theorem constant_anchor_mutant :
    maskedDecode (p := 2) words 5 (7-3) 5 ≠ readWide ramp (5+7) 5 := by decide

theorem wrong_mask_mutant :
    blockRead words ((5 : Address 4) &&& 8) 1 3 ≠ readWide ramp 5 3 := by decide

theorem wrong_extract_mutant :
    slice (concatWords words 4 2) 2 3 ≠ partialDecodeAt words 5 1 3 := by decide

/-- Semantic sanity only: the memo is not modeled, so this cannot detect an
index-only cache key. The production regression is initial-words.mlir @cross_array. -/
theorem distinct_arrays_same_index :
    maskedDecode (p := 2) (encode 4 (fun _ : Address 4 => 17)) 0 0 4 ≠
      maskedDecode (p := 2) (encode 4 (fun _ : Address 4 => 99)) 0 0 4 := by decide

end SeaM.InitialWords.DecodeExamples
