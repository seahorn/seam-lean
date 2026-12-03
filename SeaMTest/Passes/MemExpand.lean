-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Passes.MemExpand

/-! Controls for the range-op expansion models (`SeaM.Passes.MemExpand`). -/
namespace SeaMTest.Passes.MemExpand

open SeaM SeaM.Passes

/-- The bound is needed: with `len = 5 > K = 4` the chain misses cell 4.
sea-expand-memset cuts these executions with `assume(len ≤ K)` and sea-vc
reports it (assume.memset-bound). -/
theorem memset_bound_needed :
    guardedSet (n := 4) (fun _ => 0) 0 5 1 4 4 ≠ rangeSet (n := 4) (fun _ => 0) 0 5 1 4 := by
  decide

/-- Overlap: a memmove from `s = 0` to `d = 1` of 2 bytes over `[7, 8, 9]`
gives `[7, 7, 8]` (the loads come first). -/
theorem small_memmove_overlap :
    let m : Memory 4 := fun x => if x = 0 then 7 else if x = 1 then 8 else 9
    copyStores m 1 (fun i => m (offset 0 i)) 2 2 = 8 := by
  decide

end SeaMTest.Passes.MemExpand
