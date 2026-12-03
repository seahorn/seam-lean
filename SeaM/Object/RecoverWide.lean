-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Recover
import SeaM.Object.Rules

/-! # A-INB theorems on wide accesses and commutes from the object semantics

As in `SeaM.Object.Recover`: the flat terms depend only on the memory, the
addresses and the values, so a skeleton term over fresh variables, with
addresses that are nodes over two registered bases, has the same flat value;
the skeleton agrees (each access footprint lies in its object), so an
equality of the object semantics carries over to it by the bridge.

* `Term.wide_skip_objects_via_O`: `Term.wide_skip_objects` (`wide.skip`
  under A-INB) recovered from `wide_skip_O`, with the same statement.
* `Term.wow_commute_objects_via_O`: `wow.commute` under A-INB on pointer
  terms, from `wow_commute_O`. The flat theorems for `wow.commute`
  (`SMapDerivation.wow_objects`, `store_store_commute`) are stated on
  `RangeExpr`, not on pointer terms, so this is the pointer-term statement
  with the premise shape of `SMapDerivation.wow_objects`, not a recovery of
  an existing statement. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

/-- A skeleton environment with two values: memory `mem`, `va` at `bv a`
name `0`, `vb` at `bv b` name `3`, the offsets `i`, `j` at `bv n` names `1`,
`2`, every pointer at address `0`. -/
def skelEnv2 {n a b : Nat} (mem : Memory n) (va : BitVec a) (vb : BitVec b) (i j : Address n) :
    Environment n
  | .memory, _ => mem
  | .ptr, _ => fromRaw 0
  | .bool, _ => false
  | .bv bits, name =>
      if name = 0 then (if h : bits = a then va.cast h.symm else 0)
      else if name = 3 then (if h : bits = b then vb.cast h.symm else 0)
      else if h : bits = n then (if name = 1 then i else j).cast h.symm else 0

theorem skelPtr_addr2 {n a b : Nat} (mem : Memory n) (va : BitVec a) (vb : BitVec b)
    (i j : Address n) (base : Nat) :
    ((skelPtr base 1).eval (skelEnv2 mem va vb i j)).addr = i ∧
    ((skelPtr base 2).eval (skelEnv2 mem va vb i j)).addr = j := by
  simp [skelPtr, skelEnv2, Term.eval, Indices.eval, Value.addr_add]

theorem skelEnv2_va {n a b : Nat} (mem : Memory n) (va : BitVec a) (vb : BitVec b)
    (i j : Address n) : (Term.var (.bv a) 0 : Term n (.bv a)).eval (skelEnv2 mem va vb i j) = va := by
  simp [Term.eval, skelEnv2]

theorem skelEnv2_vb {n a b : Nat} (mem : Memory n) (va : BitVec a) (vb : BitVec b)
    (i j : Address n) : (Term.var (.bv b) 3 : Term n (.bv b)).eval (skelEnv2 mem va vb i j) = vb := by
  simp [Term.eval, skelEnv2]

/-- An in-bounds `units`-byte access at `x` of a fitting object lies in it,
on its whole circular footprint. -/
theorem contains_of_rangeCond_span {n : Nat} (A : Obj n) (hf : A.fits) (x : Address n)
    (units : Nat) (hu : 0 < units) (h : rangeCond A.base x A.size units) :
    ∀ X, distance x X < units → A.contains X := by
  have hs : A.size ≤ 2 ^ n := by unfold Obj.fits at hf; omega
  have hin := (rangeCond_iff_inBounds A x units hu hs).mp h
  intro X hX
  exact A.span_contained x units hin X ⟨distance x X, hX, (offset_distance x X).symm⟩

/-- The skeleton node over base `k ∈ {0, 1}` is in object `k` on the footprint
of an in-bounds access. -/
theorem skel_inObjectOn {n : Nat} {A B : Obj n} (ρ' : Environment n) (base x : Nat)
    (hbase : base = 0 ∨ base = 1) (P : Address n → Prop)
    (h : ∀ X, P X → (skelReg A B base).contains X) :
    InObjectOn skelBases (skelReg A B) ρ' (skelPtr base x) P := by
  intro k hk X hX
  rcases hbase with rfl | rfl <;>
  · simp [skelPtr, provAt, sel, provO, skelBases] at hk
    subst hk
    exact h X hX

/-- **`Term.wide_skip_objects` as a corollary of `wide_skip_O` and `bridge`.**
The statement is that of `Term.wide_skip_objects`. -/
theorem _root_.SeaM.Pointer.Term.wide_skip_objects_via_O {n : Nat} (A B : Obj n)
    (hreg : RegistryDisjoint A B)
    (w r : Width n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size w.bytes ∧
                rangeCond B.base (q.eval ρ).addr B.size r.bytes)
      (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral) := by
  intro ρ h
  let ρ' := skelEnv2 (m.eval ρ) (v.eval ρ) (0 : Byte) (p.eval ρ).addr (q.eval ρ).addr
  have hown := canonicalOwner_owns (skel_layoutDisjoint hreg)
  have hpa := (skelPtr_addr2 (m.eval ρ) (v.eval ρ) (0 : Byte) (p.eval ρ).addr
    (q.eval ρ).addr 0).1
  have hqa := (skelPtr_addr2 (m.eval ρ) (v.eval ρ) (0 : Byte) (p.eval ρ).addr
    (q.eval ρ).addr 1).2
  have hA := contains_of_rangeCond_span A hreg.1 _ _ w.positive h.1
  have hB := contains_of_rangeCond_span B hreg.2.1 _ _ r.positive h.2
  let sm : Term n .memory := .var .memory 0
  let sv : Term n (.bv (8*w.bytes)) := .var (.bv (8*w.bytes)) 0
  have inP : InObjectOn skelBases (skelReg A B) ρ' (skelPtr 0 1)
      (fun X => distance ((skelPtr 0 1).eval ρ').addr X < w.bytes) :=
    skel_inObjectOn ρ' 0 1 (Or.inl rfl) _ (fun X hX => by
      simp only [skelReg, ite_true]
      exact hA X (by rw [← hpa]; exact hX))
  have inQ : InObjectOn skelBases (skelReg A B) ρ' (skelPtr 1 2)
      (fun X => distance ((skelPtr 1 2).eval ρ').addr X < r.bytes) :=
    skel_inObjectOn ρ' 1 2 (Or.inr rfl) _ (fun X hX => by
      simp only [skelReg, (by decide : (1 : Nat) ≠ 0), ite_false]
      exact hB X (by rw [← hqa]; exact hX))
  have agL : Agree skelBases (skelReg A B) ρ'
      (.wselect r (.wstore w sm (skelPtr 0 1) sv wal) (skelPtr 1 2) ral) := by
    simp only [Agree, skelPtr, AgreeIdx, sm, sv, true_and, and_true]
    exact ⟨inP, inQ⟩
  have agR : Agree skelBases (skelReg A B) ρ' (.wselect r sm (skelPtr 1 2) ral) := by
    simp only [Agree, skelPtr, AgreeIdx, sm, true_and]
    exact inQ
  have e1 := bridge_lift hown ρ' _ agL
  have e2 := bridge_lift hown ρ' _ agR
  have hs := wide_skip_O skelBases (canonicalOwner skelBases (skelReg A B)) (EnvO.lift ρ') w r
    sm (skelPtr 0 1) (skelPtr 1 2) sv wal ral 0 1 (by simp [provO, skelPtr, skelBases])
    (by simp [provO, skelPtr, skelBases]) (by decide)
  simp only [projO] at e1 e2
  rw [hs, e2] at e1
  simp only [Term.eval, sm, sv] at e1
  rw [hpa, hqa] at e1
  have hv : ρ' (.bv (8*w.bytes)) 0 = v.eval ρ :=
    skelEnv2_va (m.eval ρ) (v.eval ρ) (0 : Byte) (p.eval ρ).addr (q.eval ρ).addr
  have hm : ρ' .memory 0 = m.eval ρ := rfl
  rw [hv, hm] at e1
  simpa [observe, Term.eval] using e1.symm

example : type_of% @Term.wide_skip_objects = type_of% @Term.wide_skip_objects_via_O := by
  with_reducible rfl

/-- **`wow.commute` under A-INB on pointer terms, from `wow_commute_O` and
`bridge`.** Two byte stores into two disjoint placed objects, each in
bounds, commute. -/
theorem _root_.SeaM.Pointer.Term.wow_commute_objects_via_O {n : Nat} (A B : Obj n)
    (hreg : RegistryDisjoint A B)
    (m : Term n .memory) (p q : Term n .ptr) (v w : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size 1 ∧
                rangeCond B.base (q.eval ρ).addr B.size 1)
      (.store (.store m q w) p v) (.store (.store m p v) q w) := by
  intro ρ h
  let ρ' := skelEnv2 (m.eval ρ) (v.eval ρ) (w.eval ρ) (p.eval ρ).addr (q.eval ρ).addr
  have hown := canonicalOwner_owns (skel_layoutDisjoint hreg)
  have hpa := (skelPtr_addr2 (m.eval ρ) (v.eval ρ) (w.eval ρ) (p.eval ρ).addr
    (q.eval ρ).addr 0).1
  have hqa := (skelPtr_addr2 (m.eval ρ) (v.eval ρ) (w.eval ρ) (p.eval ρ).addr
    (q.eval ρ).addr 1).2
  have hA := contains_of_rangeCond A hreg.1 _ h.1
  have hB := contains_of_rangeCond B hreg.2.1 _ h.2
  have inP : InObject skelBases (skelReg A B) ρ' (skelPtr 0 1) := by
    intro k hk
    simp [skelPtr, provAt, sel, provO, skelBases] at hk
    subst hk
    simpa [skelReg, ρ', hpa] using hA
  have inQ : InObject skelBases (skelReg A B) ρ' (skelPtr 1 2) := by
    intro k hk
    simp [skelPtr, provAt, sel, provO, skelBases] at hk
    subst hk
    simpa [skelReg, ρ', hqa] using hB
  let sm : Term n .memory := .var .memory 0
  let sv : Term n (.bv 8) := .var (.bv 8) 0
  let sw : Term n (.bv 8) := .var (.bv 8) 3
  have agL : Agree skelBases (skelReg A B) ρ'
      (.store (.store sm (skelPtr 1 2) sw) (skelPtr 0 1) sv) := by
    simp only [Agree, skelPtr, AgreeIdx, sm, sv, sw, true_and]
    exact ⟨inQ, inP⟩
  have agR : Agree skelBases (skelReg A B) ρ'
      (.store (.store sm (skelPtr 0 1) sv) (skelPtr 1 2) sw) := by
    simp only [Agree, skelPtr, AgreeIdx, sm, sv, sw, true_and]
    exact ⟨inP, inQ⟩
  have e1 := bridge_lift hown ρ' _ agL
  have e2 := bridge_lift hown ρ' _ agR
  have hs := wow_commute_O skelBases (canonicalOwner skelBases (skelReg A B)) (EnvO.lift ρ')
    sm (skelPtr 0 1) (skelPtr 1 2) sv sw 0 1 (by simp [provO, skelPtr, skelBases])
    (by simp [provO, skelPtr, skelBases]) (by decide)
  simp only [projO] at e1 e2
  rw [hs, e2] at e1
  simp only [Term.eval, sm, sv, sw] at e1
  rw [hpa, hqa] at e1
  have hv : ρ' (.bv 8) 0 = v.eval ρ :=
    skelEnv2_va (m.eval ρ) (v.eval ρ) (w.eval ρ) (p.eval ρ).addr (q.eval ρ).addr
  have hw : ρ' (.bv 8) 3 = w.eval ρ :=
    skelEnv2_vb (m.eval ρ) (v.eval ρ) (w.eval ρ) (p.eval ρ).addr (q.eval ρ).addr
  have hm : ρ' .memory 0 = m.eval ρ := rfl
  rw [hv, hw, hm] at e1
  simpa [observe, Term.eval] using e1.symm

end SeaM.Pointer.Object
