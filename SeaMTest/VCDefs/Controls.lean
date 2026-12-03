-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.VCDefs.Narrow
import SeaM.VCDefs.SumNames

/-! Examples and negative controls for `SeaM.VCDefs` (`--narrow-offsets`,
`--vc-defs`). Each control removes one hypothesis of a theorem and shows the
conclusion fails. -/
namespace SeaMTest.VCDefs
open SeaM.VCDefs

/-! ## LowBits and narrowed indices -/

/-- `low_add` needs `k ≤ w`: at `k > w` truncation is not a homomorphism
(`1 + 1 = 0` at one bit, `1 + 1 = 2` at two). The C++ asserts `k ≤ width(e)`
and `BE.lowBits` falls back to `extract` there. -/
example : ((1#1 + 1#1).setWidth 2) ≠ (1#1).setWidth 2 + (1#1).setWidth 2 := by decide

/-- `lowBits` rebuilds `x + y` at 4 bits from the truncated operands. -/
example : (BE.add (.var 8 0) (.var 8 1)).lowBits 4 =
    .add ((BE.var 8 0).cut 4) ((BE.var 8 1).cut 4) := by
  simp [BE.lowBits]

/-- B2 needs the A-INB bound: an offset of `2^k` is narrowed to `0`
(`k = 2`, `w = 4`, `S = 4`). -/
example : (0#4) + ((4#4).setWidth 2).setWidth 4 ≠ 0#4 + 4#4 := by decide

/-- B3 needs `k ≤ w`: two `2`-bit offsets that differ, `0` and `2`, have one
`1`-bit extension. The C++ narrows only for `k < w`. -/
example : (0#1) + (0#2).setWidth 1 = 0#1 + (2#2).setWidth 1 ∧ (0#2) ≠ 2#2 := by decide

/-! ## SumNames: the parent order is load-bearing

The informal specification allows as parent "the same multiset with another c".
Without the C++ rule that this parent is the *first* unit of the multiset,
whose own parent is strictly smaller (`Plan.WF.smaller`), two units of one
multiset can be each other's parents. The definitions then form a cycle, do
not fix the names, and the named query is satisfiable where the query is
not. -/

namespace Cycle
open SeaM.VCDefs.Sums

/-- `x + y` (unit 0, `c = 0`) and `x + y + 1` (unit 1, `c = 1`), each the
other's parent. Only `x + y` occurs in the query. -/
def P : Plan 2 where
  n := 2
  nameOf
    | [.var 0, .var 1] => some 0
    | _ => none
  M _ := [.var 0, .var 1]
  c k := if k = 0 then 0 else 1
  parent k := if k = 0 then some 1 else some 0
  R _ := []

def ρ : Env 2 := ⟨fun _ => 0, fun _ _ => 0⟩

def q : Tm 2 := .add [.var 0, .var 1]

/-- Every invariant but `smaller` holds. -/
theorem wf_but_smaller :
    (∀ args k, P.nameOf args = some k → k < P.n) ∧
    (∀ args k, P.nameOf args = some k → (nonNum args).Perm (P.M k) ∧ numSum args = P.c k) ∧
    (∀ k < P.n, ∀ p, P.parent k = some p → p < P.n) ∧
    (∀ k < P.n, ∀ p, P.parent k = some p → (P.M k).Perm (P.M p ++ P.R k)) ∧
    (∀ k < P.n, ∀ t ∈ P.M k, t.noNames = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro args k h
    simp only [P] at h; split at h
    · cases h; decide
    · cases h
  · intro args k h
    simp only [P] at h; split at h
    · cases h; exact ⟨by simp [nonNum, Tm.isNum, P], by simp [numSum, P]⟩
    · cases h
  · intro k hk p h; simp only [P] at h hk ⊢; split at h <;> (cases h; omega)
  · intro k _ p _; simp [P]
  · intro k _ t ht; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl

theorem not_smaller : ¬ ∀ k < P.n, ∀ p, P.parent k = some p →
    (P.M p).length < (P.M k).length ∨
    ((P.M p).length = (P.M k).length ∧ ∀ q, P.parent p = some q → (P.M q).length < (P.M p).length) := by
  intro h
  rcases h 0 (by decide) 1 (by simp [P]) with h | ⟨_, h⟩
  · simp [P] at h
  · have := h 0 (by simp [P]); simp [P] at this

/-- **Negative control**: the query `x + y = 1` is false at `x = y = 0`, but
the named query with the cyclic definitions holds (`def.0 = 1`, `def.1 = 2`). -/
theorem equisat_fails :
    (∃ δ, (P.rw q).eval ρ δ = 1 ∧ P.Defs ρ δ) ∧ ¬ q.eval ρ (fun _ => 0) = 1 := by
  refine ⟨⟨fun k => if k = 0 then 1 else 2, ?_, ?_⟩, ?_⟩
  · simp [q, P, Plan.rw, Tm.eval]
  · intro k hk
    simp only [P] at hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · decide

end Cycle

/-! ## SumNames: a plan with a parent chain meets `Plan.WF` -/

namespace Chain
open SeaM.VCDefs.Sums

/-- `x + y` (unit 0, no parent), `x + y + z` (unit 1, parent 0) and
`x + y + 1` (unit 2, parent 0 with the same multiset). -/
def P : Plan 8 where
  n := 3
  nameOf
    | [.var 0, .var 1] => some 0
    | [.var 0, .var 1, .var 2] => some 1
    | [.var 0, .var 1, .num 1] => some 2
    | _ => none
  M k := if k = 1 then [.var 0, .var 1, .var 2] else [.var 0, .var 1]
  c k := if k = 2 then 1 else 0
  parent k := if k = 0 then none else some 0
  R k := if k = 1 then [.var 2] else []

theorem P_wf : P.WF where
  name_lt := by intro a k h; simp only [P] at h; split at h <;> (try cases h) <;> (try decide)
  unit := by
    intro a k h; simp only [P] at h; split at h <;> (try cases h) <;>
      exact ⟨by simp [nonNum, Tm.isNum, P], by simp [numSum, P]⟩
  parent_lt := by intro k hk p h; simp only [P] at h hk ⊢; split at h <;> (cases h; try omega)
  rest := by
    intro k hk p h; simp only [P] at h hk ⊢; split at h; · cases h
    cases h; have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> simp
  smaller := by
    intro k hk p h; simp only [P] at h hk ⊢; split at h; · cases h
    cases h; have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> simp
  orig := by
    intro k hk t ht; simp only [P] at ht; split at ht <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
       rcases ht with rfl | rfl | rfl <;> rfl)

/-- The equisatisfiability theorem applies to this plan. -/
example (ρ : Env 8) (q : Tm 8) (hq : q.noNames = true) (Φ : BitVec 8 → Prop) :
    (∃ δ, Φ ((P.rw q).eval ρ δ) ∧ P.Defs ρ δ) ↔ Φ (q.eval ρ (fun _ => 0)) :=
  equisat P P_wf ρ q hq Φ

end Chain

/-! ## B5: the use lemma on one guarded read

One narrowed read with an 8-bit index `100 + σ`, `k = 4`, object size 16,
guarded by `σ < 16`. The query uses the read's value only under the guard. -/

namespace Use
open SeaM.Boundary.Ackermann

abbrev Sg := BitVec 8
def env (σ : Sg) (_ : Nat → Nat) : BEnv :=
  ⟨fun w _ => σ.setWidth w, fun _ => true, fun _ _ a _ => a⟩
def off : BE 8 := .var 8 0
def R : Nat → Read 8 Sg Nat := fun _ => ⟨0, fun σ _ => 100#8 + σ⟩
def R' : Nat → Read 8 Sg Nat := fun _ =>
  ⟨0, fun σ ν => 100#8 + ((off.lowBits 4).eval (env σ ν)).setWidth 8⟩
def γ : Nat → Sg → (Nat → Nat) → Prop := fun _ σ _ => σ.toNat < 16
def φ : Sg → (Nat → Nat) → Prop := fun σ ν => σ.toNat < 16 ∧ ν 0 = 7

example (α : Nat → BitVec 8 → Nat) (σ : Sg) (ν ν' : Nat → Nat)
    (hs : Solution 1 R α σ ν) (hs' : Solution 1 R' α σ ν') : φ σ ν ↔ φ σ ν' := by
  refine use_lemma_lowBits 1 R R' γ φ (fun _ => True) (fun _ _ _ => 100#8 + 0) (fun _ => off)
    (fun _ => 4) (fun _ => 16) env (fun _ _ => rfl) (fun _ _ h => absurd trivial h) ?_ ?_
    (fun _ _ _ => by decide) (fun _ _ _ _ _ _ _ => rfl) ?_ α σ ν ν' hs hs' ?_
  · intro k _ _ σ ν; simp [R, off, BE.eval, env]
  · intro k _ _ σ ν; rfl
  · intro σ ν ν' h; simp only [φ]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h 0 (by decide) h1) ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h 0 (by decide) h1).symm ▸ h2⟩
  · intro k _ _ hg; simp [off, BE.eval, env] <;> exact hg

/-- Off the guard (`σ = 16`) the narrowed index differs from the original
one: the use hypothesis (`huse`) is needed. -/
example : (R 0).idx 16#8 (fun _ => 0) ≠ (R' 0).idx 16#8 (fun _ => 0) := by
  simp [R, R', off, BE.lowBits, BE.cut, BE.eval, env]

end Use

/-- A4 holds at width `0` too. -/
example (a b : BitVec 0) : (a ≤ b ∧ b ≤ a) ↔ a = b := Sums.hidden_iff a b

end SeaMTest.VCDefs
