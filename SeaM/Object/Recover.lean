-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Bridge

/-! # `Term.row_skip_objects` from the object semantics

`Term.row_skip_objects` (A-INB with two disjoint objects) is recovered from
`row_skip_O` and the bridge. Its address terms are arbitrary, with no
provenance, while `row_skip_O` needs provenances. The proof therefore abstracts: in the flat
semantics `select(store(m, p, v), q)` depends only on the memory, the two
addresses and the byte. A skeleton term over fresh variables has these values
in a skeleton environment, and its addresses are nodes over two registered
bases (provenances on objects `0` and `1`). The skeleton agrees, because each
address lies in its object; so the skip proved in the object semantics
carries over to the flat skeleton, and from there to the original term. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

/-- Two registered bases: pointer variable `0` names object `0`, variable `1`
names object `1`. -/
def skelBases : Bases := fun x => if x = 0 then some 0 else if x = 1 then some 1 else none

/-- Object `0` is `A`, every other index is `B`. -/
def skelReg {n : Nat} (A B : Obj n) : Registry n := fun k => if k = 0 then A else B

/-- The skeleton environment: memory `mem`, the byte `val` at `bv 8` name `0`,
the offsets `i`, `j` at `bv n` names `1`, `2`, every pointer at address `0`. -/
def skelEnv {n : Nat} (mem : Memory n) (val : Byte) (i j : Address n) : Environment n
  | .memory, _ => mem
  | .ptr, _ => fromRaw 0
  | .bool, _ => false
  | .bv bits, name =>
      if name = 0 then (if h : bits = 8 then val.cast h.symm else 0)
      else if h : bits = n then (if name = 1 then i else j).cast h.symm else 0

/-- `obj.k + x * 1`, a node over the registered base `k` with offset variable `x`. -/
def skelPtr {n : Nat} (base x : Nat) : Term n .ptr :=
  .index (.var .ptr base) (.cons (.var (.bv n) x) 1 .nil) 0 0 .plain

theorem skelPtr_addr {n : Nat} (mem : Memory n) (val : Byte) (i j : Address n) (base : Nat) :
    ((skelPtr base 1).eval (skelEnv mem val i j)).addr = i ∧
    ((skelPtr base 2).eval (skelEnv mem val i j)).addr = j := by
  simp [skelPtr, skelEnv, Term.eval, Indices.eval, Value.addr_add]

theorem skel_layoutDisjoint {n : Nat} {A B : Obj n} (hreg : RegistryDisjoint A B) :
    LayoutDisjoint skelBases (skelReg A B) := by
  have hr : ∀ k, Registered skelBases k → k = 0 ∨ k = 1 := by
    rintro k ⟨name, h⟩
    unfold skelBases at h
    split at h
    · cases h; exact Or.inl rfl
    · split at h
      · cases h; exact Or.inr rfl
      · cases h
  intro k k' hk hk' hne x hx hx'
  rcases hr k hk with rfl | rfl <;> rcases hr k' hk' with rfl | rfl
  · exact hne rfl
  · exact hreg.footprints x hx hx'
  · exact hreg.footprints x hx' hx
  · exact hne rfl

theorem contains_of_rangeCond {n : Nat} (A : Obj n) (hf : A.fits) (a : Address n)
    (h : rangeCond A.base a A.size 1) : A.contains a := by
  have hs : A.size ≤ 2 ^ n := by unfold Obj.fits at hf; omega
  have hin := (rangeCond_iff_inBounds A a 1 (by decide) hs).mp h
  exact A.span_contained a 1 hin a ((span_one_iff a a).mpr rfl)

/-- **`Term.row_skip_objects` as a corollary of `row_skip_O` and `bridge`.**
The statement is that of `Term.row_skip_objects`. -/
theorem _root_.SeaM.Pointer.Term.row_skip_objects_via_O {n : Nat} (A B : Obj n)
    (hreg : RegistryDisjoint A B)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size 1 ∧
                rangeCond B.base (q.eval ρ).addr B.size 1)
      (.select (.store m p v) q) (.select m q) := by
  intro ρ h
  let ρ' := skelEnv (m.eval ρ) (v.eval ρ) (p.eval ρ).addr (q.eval ρ).addr
  have hown := canonicalOwner_owns (skel_layoutDisjoint hreg)
  have hpa := (skelPtr_addr (m.eval ρ) (v.eval ρ) (p.eval ρ).addr (q.eval ρ).addr 0).1
  have hqa := (skelPtr_addr (m.eval ρ) (v.eval ρ) (p.eval ρ).addr (q.eval ρ).addr 1).2
  have hA := contains_of_rangeCond A hreg.1 _ h.1
  have hB := contains_of_rangeCond B hreg.2.1 _ h.2
  have inP : InObject skelBases (skelReg A B) ρ' (skelPtr 0 1) := by
    intro w hw
    simp [skelPtr, provAt, sel, provO, skelBases] at hw
    subst hw
    simpa [skelReg, ρ', hpa] using hA
  have inQ : InObject skelBases (skelReg A B) ρ' (skelPtr 1 2) := by
    intro w hw
    simp [skelPtr, provAt, sel, provO, skelBases] at hw
    subst hw
    simpa [skelReg, ρ', hqa] using hB
  let sm : Term n .memory := .var .memory 0
  let sv : Term n (.bv 8) := .var (.bv 8) 0
  have agL : Agree skelBases (skelReg A B) ρ'
      (.select (.store sm (skelPtr 0 1) sv) (skelPtr 1 2)) := by
    simp only [Agree, skelPtr, AgreeIdx, sm, sv, true_and, and_true]
    exact ⟨inP, inQ⟩
  have agR : Agree skelBases (skelReg A B) ρ' (.select sm (skelPtr 1 2)) := by
    simp only [Agree, skelPtr, AgreeIdx, sm, true_and]
    exact inQ
  have e1 := bridge_lift hown ρ' _ agL
  have e2 := bridge_lift hown ρ' _ agR
  have hs := row_skip_O skelBases (canonicalOwner skelBases (skelReg A B)) (EnvO.lift ρ') sm
    (skelPtr 0 1) (skelPtr 1 2) sv 0 1 (by simp [provO, skelPtr, skelBases])
    (by simp [provO, skelPtr, skelBases]) (by decide)
  simp only [projO] at e1 e2
  rw [hs, e2] at e1
  simp only [Term.eval, sm, sv] at e1
  rw [hpa, hqa] at e1
  simpa [observe, Term.eval, ρ', skelEnv] using e1.symm

example : type_of% @Term.row_skip_objects = type_of% @Term.row_skip_objects_via_O := by
  with_reducible rfl

end SeaM.Pointer.Object
