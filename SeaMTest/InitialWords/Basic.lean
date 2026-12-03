-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Basic

namespace SeaM.InitialWords.Examples

def ramp : Memory 4 := fun a => BitVec.ofNat 8 a.toNat

theorem straddling_read :
    readWide (decode (encode 4 ramp)) 3 3 = (0x050403 : BitVec 24) := by decide

theorem wrapping_read :
    readWide (decode (encode 4 ramp)) 15 3 = (0x01000f : BitVec 24) := by decide

theorem full_circle_word :
    readWide (decode (encode 16 ramp)) 0 16 = readWide ramp 0 16 := by
  rw [decode_encode 16 (by decide)]

def arbitraryWords : Words 4 4 := fun a => if a == 1 then 0xffffffff else 0

/-- Metadata without its truth would permit a wrong direct word read. -/
theorem unaligned_shortcut_wrong :
    readWide (decode arbitraryWords) 1 4 ≠ arbitraryWords 1 := by decide

/-- The reverse roundtrip is deliberately not equality on all word indices. -/
theorem reverse_roundtrip_not_equal :
    encode 4 (decode arbitraryWords) ≠ arbitraryWords := by
  intro h
  have hh := congrFun h 1
  exact unaligned_shortcut_wrong hh

/-- Dividing the address space is needed for the aligned-read theorem:
width three at address fifteen wraps into a different block. -/
theorem nondivisor_shortcut_wrong :
    let words : Words 4 3 := fun a => if a == 15 then 0x030201 else 0
    Aligned (15 : Address 4) 3 ∧ readWide (decode words) 15 3 ≠ words 15 := by
  dsimp [Aligned]
  decide

end SeaM.InitialWords.Examples
