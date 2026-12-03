-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Basic
import SeaM.Core.Objects

/-! Production-shaped finite range bounds. Recognition of pointer
views and ite leaves is outside these semantic lemmas. -/
namespace SeaM

/-- Symbolic rangeInBounds leaf at sea-mlir 0870370, including zero-length no-access. -/
def prodRangeLeaf {n : Nat} (o : Obj n) (d len : Address n) : Prop :=
  len = 0 ∨ (len.toNat ≤ o.size ∧
    (d - o.base).toNat ≤ (BitVec.ofNat n o.size - len).toNat)

theorem prodRangeLeaf_contained {n : Nat} (o : Obj n) (d len : Address n)
    (hs : o.size < 2 ^ n) (h : prodRangeLeaf o d len) :
    ∀ x, inRange d len x → o.contains x := by
  intro x hx
  rcases h with h0 | ⟨hl, ho⟩
  · subst h0
    simp [inRange] at hx
  · have hsz : (BitVec.ofNat n o.size).toNat = o.size := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    have hle : len ≤ BitVec.ofNat n o.size := by
      rw [BitVec.le_def, hsz]
      exact hl
    rw [BitVec.toNat_sub_of_le hle, hsz] at ho
    unfold inRange at hx
    have hx' : x = offset d (distance d x) := (offset_distance d x).symm
    unfold Obj.contains
    rw [hx', distance_offset]
    have := Nat.mod_le (distance o.base d + distance d x) (2 ^ n)
    unfold distance at *
    omega

/-- Both the destination range and the complete read span satisfy their
production-shaped bounds. Registry validity supplies object separation. -/
theorem outside_range_of_production_bounds {n : Nat} (A B : Obj n)
    (d len a : Address n) (r : Width n) (hreg : RegistryDisjoint A B)
    (hsize : A.size < 2 ^ n) (hwrite : prodRangeLeaf A d len)
    (hread : rangeCond B.base a B.size r.bytes) :
    ∀ x, Span a r.bytes x → ¬ inRange d len x := by
  intro x hx
  apply outside_range_of_footprints d len x A.contains B.contains
  · exact prodRangeLeaf_contained A d len hsize hwrite
  · apply B.span_contained a r.bytes ?_ x hx
    apply (rangeCond_iff_inBounds B a r.bytes r.positive ?_).mp hread
    have hb := hreg.2.1
    unfold Obj.fits at hb
    omega
  · exact hreg.footprints

end SeaM
