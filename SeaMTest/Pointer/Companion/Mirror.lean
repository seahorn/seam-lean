-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Mirror
import SeaMTest.Core.Premises

/-! Negative control for the companion mirror (`SeaM.Pointer.Companion.Mirror`).

The C++ mirror check of sea-mlir 5d4c546 (`lib/VC/OpSem.cpp:1096-1129` there)
accepted a keyed access when a program access of its block had the same
address term, whatever the two kinds. At 19a433a (and at cfe9cc3,
`lib/VC/OpSem.cpp:1200-1247`) it matches kinds, as `keyed_apart_of_mirrors`
needs; this control is the record of the old check. Here both program accesses are reads of cell 4, through
provenances 0 and 1 (`rrS`): A-SEP holds. A companion write at 4 through
provenance 0 and a companion read at 4 through provenance 1 are each covered
by an address-only mirror (`Covered ... none`), the companion pair has a write,
and still the two keyed addresses are equal. So the separation `cmp.diff-base`
records as `PremASep` does not follow from A-SEP with an address-only mirror;
`keyed_apart_of_mirrors` needs kind-matched mirrors. -/
namespace SeaM.PremisesExamples

open SeaM.Premises

theorem mirror_address_only_covered :
    Covered rrS 0 none 4 1 ∧ Covered rrS 1 none 4 1 := by
  refine ⟨⟨rrRd0, Or.inl rfl, rfl, Or.inl rfl, ?_⟩, ⟨padRd, Or.inr rfl, rfl, Or.inl rfl, ?_⟩⟩
  · rintro y ⟨k, hk, rfl⟩
    have : k = 0 := by omega
    subst this
    exact ⟨0, by decide, by decide⟩
  · rintro y ⟨k, hk, rfl⟩
    have : k = 0 := by omega
    subst this
    exact ⟨0, by decide, by decide⟩

/-- A-SEP holds, both keyed accesses have an address-only mirror, one of them
is a write, and the keyed addresses meet: the companion skip is wrong. -/
theorem mirror_address_only_not_apart :
    ASep rrS ∧ Covered rrS 0 none 4 1 ∧ Covered rrS 1 none 4 1 ∧
      (AccessKind.write = .write ∨ AccessKind.read = .write) ∧
      (0 : Nat) ≠ 1 ∧ (4 : Address 4) = 4 :=
  ⟨rr_ASep, mirror_address_only_covered.1, mirror_address_only_covered.2,
    Or.inl rfl, by decide, rfl⟩

/-- No kind-matched write mirror exists in `rrS`: the positive theorem does
not apply, as it must not. -/
theorem mirror_no_write_cover : ¬ Covered rrS 0 (some .write) 4 1 := by
  rintro ⟨a, (rfl | rfl), _, hk, _⟩ <;> rcases hk with h | h <;> cases h

end SeaM.PremisesExamples
