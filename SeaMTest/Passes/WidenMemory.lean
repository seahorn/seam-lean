-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Passes.WidenMemory

/-! Control for the sea-widen-memory model (`SeaM.Passes.WidenMemory`): the
shape of the repro `widen-align.mlir` (store 0 at `p`, store `-1` at `p+1`
with a broken `align 2` promise, load the word at `p`), with 2-byte words
and 4-bit addresses. Bytes: the load sees `0xff00`. Words: the store at
`p+1` is another cell, so the load sees `0`. -/
namespace SeaMTest.Passes.WidenMemory

open SeaM SeaM.Passes

def m0 : Memory 4 := fun _ => 0
def W0 : WordMemory 4 1 := fun _ => 0

theorem rel0 : WordRel W0 m0 := by
  unfold WordRel Aligned
  decide

theorem misaligned_store_differs :
    wordStore (wordStore W0 0 0) 1 (-1) 0 ≠
      readWide (writeWide (w := 2 ^ 1) (writeWide (w := 2 ^ 1) m0 0 0) 1 (-1)) 0 (2 ^ 1) := by
  decide

end SeaMTest.Passes.WidenMemory
