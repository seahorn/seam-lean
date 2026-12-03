-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Code
import SeaM.Pointer.Decide.Canon
import SeaM.Pointer.Decide.Congruent
import SeaM.Pointer.Index.StrideCollector

/-! # The abstract matcher inputs are satisfiable

The matcher models take their C++ inputs abstractly, each with the property
the soundness proofs use: atom names (`Names.Sound`), atom and base equality
(`AtomEq`, `PtrEqSound`), the gcd collector's key (`KeySound`), the
normalizers (`ValuePreserving`, `NormSound`). The theorems below instantiate
each one, so no theorem that assumes them is vacuous. The names, keys and
equality tests are the injective term numbering `Term.code` (the C++ `ENode`
of a hash-consed term); the normalizers are the identity. -/
namespace SeaM.Pointer

/-- Atoms and conditions named by their term's number. -/
def Names.ofCode (n : Nat) : Names n where
  atom a := a.t.code
  cond c := c.code

/-- **`Names.Sound` is satisfiable**: one number, one term, hence one value. -/
theorem Names.ofCode_sound (n : Nat) : (Names.ofCode n).Sound := by
  constructor
  · intro a b h ρ
    obtain ⟨s, a⟩ := a
    obtain ⟨s', b⟩ := b
    obtain ⟨rfl, hab⟩ := Term.code_inj a b h
    cases eq_of_heq hab
    rfl
  · intro c d h ρ
    cases eq_of_heq (Term.code_inj c d h).2
    rfl

theorem Names.exists_sound (n : Nat) : ∃ nm : Names n, nm.Sound :=
  ⟨Names.ofCode n, Names.ofCode_sound n⟩

/-- Atom equality by number (`AtomEq`). -/
def atomCodeEq {n : Nat} (a b : Atom n) : Bool := a.t.code == b.t.code

theorem atomCodeEq_sound (n : Nat) : AtomEq (atomCodeEq (n := n)) := by
  intro a b h ρ
  obtain ⟨s, a⟩ := a
  obtain ⟨s', b⟩ := b
  obtain ⟨rfl, hab⟩ := Term.code_inj a b (by simpa [atomCodeEq] using h)
  cases eq_of_heq hab
  rfl

/-- The base test by number (`PtrEqSound`). -/
def ptrCodeEq {n : Nat} (a b : Term n .ptr) : Bool := a.code == b.code

theorem ptrCodeEq_sound (n : Nat) : PtrEqSound (ptrCodeEq (n := n)) :=
  fun a b h => eq_of_heq (Term.code_inj a b (by simpa [ptrCodeEq] using h)).2

theorem ptrCodeEq_self {n : Nat} (a : Term n .ptr) : ptrCodeEq a a = true := by
  simp [ptrCodeEq]

/-- The gcd collector keyed by number (`KeySound`). -/
theorem code_keySound (n : Nat) : KeySound (Term.code : Term n (.bv n) → Nat) :=
  fun x y h ρ => by cases eq_of_heq (Term.code_inj x y h).2; rfl

theorem id_valuePreserving (n : Nat) : ValuePreserving (id : Term n (.bv n) → Term n (.bv n)) :=
  fun _ _ => rfl

theorem id_normSound (n : Nat) : NormSound (id : MapExpr n (.bv n) → MapExpr n (.bv n)) :=
  fun _ _ => rfl

/-- Decidable term equality by number (the C++ `Expr ==` on hash-consed terms);
an instance for `sameAddr`'s parameters. Not a global instance. -/
def Term.decEqCode {n : Nat} (s : PTy) : DecidableEq (Term n s) := fun a b =>
  if h : a.code = b.code then isTrue (eq_of_heq (Term.code_inj a b h).2)
  else isFalse (fun e => h (e ▸ rfl))

end SeaM.Pointer
