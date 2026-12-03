-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Rewrite

/-! Boundary examples and negative controls, checked by kernel reduction. -/
namespace SeaM.Examples

def zero4 : Memory 4 := fun _ => 0
def aa4 : Memory 4 := fun _ => 0xaa

/-- A write wraps past address 15 into addresses 0 and 1. -/
theorem wrapping_write :
    readWide (writeWide zero4 14 (0x44332211 : BitVec (8 * 4))) 0 2 = 0x4433 := by
  decide

/-- A full-circle write is admitted, including a rotated observation crossing byte order. -/
theorem rotated_full_circle :
    readWide (writeWide zero4 0 (0x0f0e0d0c0b0a09080706050403020100 : BitVec (8 * 16)))
      14 4 = 0x01000f0e := by
  decide

/-- One read encounters the written value, an old-memory gap, then the value again. -/
theorem two_piece_overlap :
    readWide (writeWide aa4 0 (0x0b0a09080706050403020100 : BitVec (8 * 12)))
      8 12 = 0x03020100aaaaaaaa0b0a0908 := by
  decide

theorem partial_overlap :
    readWide (writeWide aa4 2 (0x44332211 : BitVec (8 * 4))) 0 4 = 0x2211aaaa := by
  decide

/-- Distinct starts alone do not justify word-level ROW. -/
theorem unequal_starts_are_not_disjoint :
    readWide (writeWide zero4 0 (0x44332211 : BitVec (8 * 4))) 1 4 ≠
      (if (0 : Address 4) = 1 then 0x44332211 else readWide zero4 1 4) := by
  decide

/-- Equal residues are insufficient if the width does not divide the circular space. -/
theorem nondivisor_congruence_fails :
    (0 : Nat) % 3 = 15 % 3 ∧
    readWide (writeWide zero4 0 (0x030201 : BitVec (8 * 3))) 15 3 ≠ readWide zero4 15 3 := by
  decide

/-- Dropping the width bound permits repeated destinations: the last byte wins in the fold. -/
theorem oversized_expansion_differs :
    let v : BitVec (8 * 17) := BitVec.ofNat _ (17 * 2 ^ (8 * 16) + 1)
    storeBytes zero4 0 v 17 0 ≠ writeWide zero4 0 v 0 := by
  decide

def byteWidth8 : Width 8 := ⟨1, by decide, by decide⟩

/-- A memory read can supply an address; the compiler theorem applies unchanged. -/
def nestedAddress : Expr 8 (.bv 8) :=
  .select (.var .memory 1)
    (.wselect byteWidth8 (.wstore byteWidth8 (.var .memory 0) (.bv 7) (.bv 19)) (.bv 7))

theorem rewrite_in_loaded_address (ρ : Env 8) :
    (compile nestedAddress).eval ρ =
      (compile (.select (.var .memory 1) (.bv 19) : Expr 8 (.bv 8))).eval ρ := by
  exact compiled_rewrite_sound
    (.under (.selectAddr (.var .memory 1))
      (.rule (.hit byteWidth8 (.var .memory 0) (.bv 7) (.bv 19)))) ρ trivial

end SeaM.Examples
