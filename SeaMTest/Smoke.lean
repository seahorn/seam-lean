-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std

/-! Tooling smoke test, not the complete semantic model. -/
namespace SeaM.Smoke

def storeByte {n : Nat} (memory : BitVec n → BitVec 8)
    (address : BitVec n) (value : BitVec 8) : BitVec n → BitVec 8 :=
  fun query => if query = address then value else memory query

theorem read_store_same {n : Nat} (memory : BitVec n → BitVec 8)
    (address : BitVec n) (value : BitVec 8) :
    storeByte memory address value address = value := by
  simp [storeByte]

end SeaM.Smoke
