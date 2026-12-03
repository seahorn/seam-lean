-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Memory

/-! Concrete placed-object bridge. Registry validity is an external invariant;
these lemmas do not prove that C++ constructs or validates that registry. -/
namespace SeaM

structure Obj (n : Nat) where
  base : Address n
  size : Nat

def Obj.contains {n : Nat} (o : Obj n) (x : Address n) : Prop :=
  distance o.base x < o.size

/-- The registry compares non-wrapping natural intervals. -/
def Obj.fits {n : Nat} (o : Obj n) : Prop := o.base.toNat + o.size ≤ 2 ^ n

def Obj.linearContains {n : Nat} (o : Obj n) (x : Address n) : Prop :=
  o.base.toNat ≤ x.toNat ∧ x.toNat < o.base.toNat + o.size

def Obj.inBounds {n : Nat} (o : Obj n) (a : Address n) (units : Nat) : Prop :=
  units ≤ o.size ∧ distance o.base a + units ≤ o.size

/-- The finite-size branch of C++ rangeCond, including n-bit construction of
size-units. The C++ early `size.getBitWidth()>64` branch is outside this bridge. -/
def rangeCond {n : Nat} (base a : Address n) (size units : Nat) : Prop :=
  units ≤ size ∧ (a - base).toNat ≤ (BitVec.ofNat n (size - units)).toNat

theorem rangeCond_iff_inBounds {n : Nat} (o : Obj n) (a : Address n) (units : Nat)
    (hu : 0 < units) (hs : o.size ≤ 2 ^ n) :
    rangeCond o.base a o.size units ↔ o.inBounds a units := by
  unfold rangeCond Obj.inBounds distance
  by_cases h : units ≤ o.size
  · have hsmall : o.size - units < 2 ^ n := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
    omega
  · simp [h]

theorem Obj.span_contained {n : Nat} (o : Obj n) (a : Address n) (units : Nat)
    (h : o.inBounds a units) : ∀ x, Span a units x → o.contains x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := hx
  unfold Obj.contains
  rw [distance_offset]
  have hmod := Nat.mod_le (distance o.base a + k) (2 ^ n)
  unfold Obj.inBounds at h
  omega

theorem Obj.contains_iff_linear {n : Nat} (o : Obj n) (hf : o.fits) (x : Address n) :
    o.contains x ↔ o.linearContains x := by
  unfold Obj.contains Obj.linearContains Obj.fits at *
  by_cases h : o.base ≤ x
  · have hnat : o.base.toNat ≤ x.toNat := by bv_omega
    simp only [distance, BitVec.toNat_sub_of_le h]
    omega
  · have hlt : x < o.base := by bv_omega
    have hnat : x.toNat < o.base.toNat := by bv_omega
    simp only [distance, BitVec.toNat_sub_of_lt hlt]
    have hb := o.base.isLt
    omega

/-- A structural registry invariant, not a per-access assumption. -/
def RegistryDisjoint {n : Nat} (A B : Obj n) : Prop :=
  A.fits ∧ B.fits ∧ ∀ x, A.linearContains x → B.linearContains x → False

theorem RegistryDisjoint.footprints {n : Nat} {A B : Obj n}
    (h : RegistryDisjoint A B) : ∀ x, A.contains x → B.contains x → False := by
  intro x ha hb
  exact h.2.2 x ((A.contains_iff_linear h.1 x).mp ha)
    ((B.contains_iff_linear h.2.1 x).mp hb)

/-- Exact bridge from the two finite range conditions and registry invariant. -/
theorem separate_of_rangeCond {n : Nat} (A B : Obj n) (a b : Address n)
    (w r : Width n) (hreg : RegistryDisjoint A B)
    (ha : rangeCond A.base a A.size w.bytes)
    (hb : rangeCond B.base b B.size r.bytes) : Separate a w.bytes b r.bytes := by
  apply separate_of_footprints a b w.bytes r.bytes A.contains B.contains
  · apply A.span_contained
    exact (rangeCond_iff_inBounds A a w.bytes w.positive (by have := hreg.1; unfold Obj.fits at this; omega)).mp ha
  · apply B.span_contained
    exact (rangeCond_iff_inBounds B b r.bytes r.positive (by have := hreg.2.1; unfold Obj.fits at this; omega)).mp hb
  · exact hreg.footprints

end SeaM
