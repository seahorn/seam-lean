-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.FoldTopEqs

/-! Examples and negative controls for the fold of the top-level facts
(`SeaM.Boundary.FoldTopEqs`). -/
namespace SeaMTest.Boundary.FoldTopEqs
open SeaM SeaM.Boundary SeaM.Boundary.FoldTop

/-- `x` (8-bit constant 0), `y` (8-bit constant 1), `b` (Boolean constant 2),
`h` and `l` (4-bit constants 3 and 4). -/
abbrev x : Target 8 (.bv 8) := .var (.bv 8) 0
abbrev y : Target 8 (.bv 8) := .var (.bv 8) 1
abbrev b : Target 8 .bool := .var .bool 2
abbrev h : Target 8 (.bv 4) := .var (.bv 4) 3
abbrev l : Target 8 (.bv 4) := .var (.bv 4) 4

/-- No term is skipped. -/
abbrev noSkip : TermPred 8 := fun _ _ => false
/-- Every concatenation is skipped, as if it mentioned an object. -/
abbrev skipConcat : TermPred 8 := fun _ t => t.isConcat

@[local simp] theorem skip_h : skipConcat (.bv 4) h = false := rfl
@[local simp] theorem skip_l : skipConcat (.bv 4) l = false := rfl
@[local simp] theorem skip_hl : skipConcat (.bv 8) (.concat h l) = true := rfl

/-- The simp set that evaluates `factsOn` on a concrete conjunct. -/
macro "facts_simp" : tactic =>
  `(tactic| simp (disch := decide) [factsOf, factsOn, numeral?, topFacts, masked, selfFact,
    partFacts_concat, partFacts_other, partFacts_lit, Target.isLit, Target.isConcat])
/-- `facts_simp` at a hypothesis. -/
macro "facts_simp" " at " h:ident : tactic =>
  `(tactic| simp (disch := decide) [factsOf, factsOn, numeral?, topFacts, masked, selfFact,
    partFacts_concat, partFacts_other, partFacts_lit, Target.isLit, Target.isConcat] at $h:ident)

/-! ## The facts (`factsOf`) -/

/-- `x = 5` and `5 = x` give `x := 5` (`term`). -/
example : factsOf noSkip (.eq x (.bv 5)) = [⟨_, x, .bv 5⟩] := by facts_simp
example : factsOf noSkip (.eq (.bv 5) x) = [⟨_, x, .bv 5⟩] := by facts_simp
/-- `concat(h, l) = 0x5a` gives the term and its parts `h := 5`, `l := 0xa` (`split`). -/
example : factsOf noSkip (.eq (.concat h l) (.bv 0x5a)) =
    [⟨_, .concat h l, .bv 0x5a⟩, ⟨_, h, .bv 5⟩, ⟨_, l, .bv 0xa⟩] := by facts_simp
/-- A skipped concatenation is no fact; its parts still are. -/
example : factsOf skipConcat (.eq (.concat h l) (.bv 0x5a)) =
    [⟨_, h, .bv 5⟩, ⟨_, l, .bv 0xa⟩] := by facts_simp
/-- A numeral part gives no fact. -/
example : factsOf noSkip (.eq (.concat h (.bv (0xa : BitVec 4))) (.bv (0x5a : BitVec 8))) =
    [⟨_, .concat h (.bv (0xa : BitVec 4)), .bv 0x5a⟩, ⟨_, h, .bv 5⟩] := by facts_simp
/-- `bvand(x, 0x0f) = 3` fixes some bits only: no fact (`skipped-masked`). -/
example : factsOf noSkip (.eq (.bvAnd x (.bv 0x0f)) (.bv 3)) = [] := by facts_simp
/-- Two numerals, or none: no fact. -/
example : factsOf noSkip (.eq (.bv (1 : BitVec 8)) (.bv 1)) = [] := by facts_simp
example : factsOf noSkip (.eq x y) = [] := by facts_simp
/-- A Boolean constant and its negation (`bool`). -/
example : factsOf noSkip b = [⟨_, b, .bool true⟩] := by facts_simp
example : factsOf noSkip (.boolNot b) = [⟨_, b, .bool false⟩] := by facts_simp

/-! ## One round -/

/-- The fact map `x := 5`. -/
def F₅ : List (Fact 8) := [⟨_, x, .bv 5⟩]

/-- Its lookup: `x` gives `5`, nothing else is a key. -/
def look₅ : Look 8 := fun _ t => match t with
  | .var (.bv 8) 0 => some (.bv 5)
  | _ => none

theorem look₅_sound : Look.Sound F₅ look₅ := by
  intro s k v hk
  unfold look₅ at hk
  split at hk
  · cases hk; simp [F₅]
  · cases hk

/-- The fact map `l := 0xa`, from `concat(h, l) = 0x5a` with the concatenation
skipped. -/
def Fl : List (Fact 8) := [⟨_, l, .bv 0xa⟩]

def lookL : Look 8 := fun _ t => match t with
  | .var (.bv 4) 4 => some (.bv 0xa)
  | _ => none

theorem lookL_sound : Look.Sound Fl lookL := by
  intro s k v hk
  unfold lookL at hk
  split at hk
  · cases hk; simp [Fl]
  · cases hk

@[local simp] theorem look₅_x : look₅ (.bv 8) x = some (.bv 5) := rfl
@[local simp] theorem look₅_y : look₅ (.bv 8) y = none := rfl
@[local simp] theorem look₅_bool (t : Target 8 .bool) : look₅ .bool t = none := by
  cases t <;> rfl
@[local simp] theorem lookL_h : lookL (.bv 4) h = none := rfl
@[local simp] theorem lookL_l : lookL (.bv 4) l = some (.bv 0xa) := rfl
@[local simp] theorem lookL_bool (t : Target 8 .bool) : lookL .bool t = none := by
  cases t <;> rfl
@[local simp] theorem lookL_hl : lookL (.bv 8) (.concat h l) = none := rfl

/-- Every key is owned; a conjunct is kept when it is an equation. -/
abbrev ownAll : Target 8 .bool → TermPred 8 := fun _ _ _ => true
def keptEq : Target 8 .bool → Bool
  | .eq _ _ => true
  | _ => false
/-- No conjunct is kept: the defining conjunct is substituted too. -/
abbrev keptNone : Target 8 .bool → Bool := fun _ => false

/-- The simp set that evaluates `foldConj` on a concrete conjunct. -/
macro "fold_simp" : tactic =>
  `(tactic| simp (disch := first | decide | rfl) [foldConj, keptEq, keep_of_protects,
    keep_of_not_protects, replace_of_not_lit, replace_lit, Target.mapKids,
    protects, Target.isEq, Target.isConcat])

def Q₀ : List (Target 8 .bool) := [.eq x (.bv 5), .ult x y]

/-- The round keeps `x = 5` and turns `x < y` into `5 < y`. -/
theorem fold₅ : Q₀.map (foldConj look₅ ownAll keptEq noSkip) = [.eq x (.bv 5), .ult (.bv 5) y] := by
  unfold Q₀; fold_simp

/-- A run of one round with no re-simplification; its trail is `[x := 5]`. -/
theorem run₅ : TrailRun Q₀ ([] ++ [F₅]) [.eq x (.bv 5), .ult (.bv 5) y] := by
  refine .round (own := ownAll) (kept := keptEq) (skip := noSkip) .start ?_
    (by simpa using look₅_sound) (fun ρ => by rw [fold₅])
  intro f hf
  simp only [F₅, List.mem_singleton] at hf
  subst hf
  exact ⟨.eq x (.bv 5), by simp [Q₀], by facts_simp⟩

/-- The result still states `x = 5`, so it alone is equivalent to `Q₀`. -/
example (ρ : Env 8) : Conj.Holds ρ Q₀ ↔ Conj.Holds ρ [.eq x (.bv 5), .ult (.bv 5) y] := by
  refine run₅.iff_of_stated noSkip ?_ ρ
  intro f hf
  simp only [F₅, List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_singleton] at hf
  subst hf
  exact ⟨.eq x (.bv 5), List.mem_cons_self, by facts_simp⟩

/-! ## Negative controls -/

/-- An environment with `x = 0` and `y = 6`; `h`, `l` are `0`. -/
def ρ₀ : Env 8
  | .bv 8, 0 => 0
  | .bv 8, _ => 6
  | .bv _, _ => 0
  | .bool, _ => false
  | .memory, _ => fun _ => 0

/-- **Control (the defining conjunct dropped)**: `x = 5 ∧ x < y` and `5 < y`
differ at `x = 0`, `y = 6`. -/
theorem dropped_defining :
    ¬ ∀ ρ : Env 8, Conj.Holds ρ Q₀ ↔ Conj.Holds ρ [.ult (.bv 5) y] := by
  intro hall
  have h := (hall ρ₀).mpr (by intro c hc; simp at hc; subst hc; decide)
  have := h _ List.mem_cons_self
  revert this; decide

/-- **Control (the defining conjunct substituted)**: with no conjunct kept,
`x = 5` becomes `5 = 5`. The result alone loses the fact; with the trail
`[x := 5]` it is equivalent to `Q₀` (`TrailRun.iff`). -/
theorem substituted_defining :
    Q₀.map (foldConj look₅ ownAll keptNone noSkip) =
      [.eq (.bv (5 : BitVec 8)) (.bv 5), .ult (.bv 5) y] ∧
    ¬ (∀ ρ : Env 8, Conj.Holds ρ Q₀ ↔
      Conj.Holds ρ (Q₀.map (foldConj look₅ ownAll keptNone noSkip))) ∧
    TrailRun Q₀ ([] ++ [F₅]) (Q₀.map (foldConj look₅ ownAll keptNone noSkip)) := by
  have hQ : Q₀.map (foldConj look₅ ownAll keptNone noSkip) =
      [.eq (.bv (5 : BitVec 8)) (.bv 5), .ult (.bv 5) y] := by unfold Q₀; fold_simp
  refine ⟨hQ, ?_, ?_⟩
  · intro hall
    rw [hQ] at hall
    have h := (hall ρ₀).mpr (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide)
    have := h _ List.mem_cons_self
    revert this; decide
  · refine .round .start ?_ (by simpa using look₅_sound) fun _ => Iff.rfl
    intro f hf
    simp only [F₅, List.mem_singleton] at hf
    subst hf
    exact ⟨.eq x (.bv 5), by simp [Q₀], by facts_simp⟩

/-! ## The defining path through a skipped concatenation -/

/-- The conjunct owns `l` only (`h` is no fact in this control). -/
def ownL : Target 8 .bool → TermPred 8 := fun _ _ t => match t with
  | .var (.bv 4) 4 => true
  | _ => false

def Qc : List (Target 8 .bool) := [.eq (.concat h l) (.bv (0x5a : BitVec 8))]

/-- With the concatenation skipped, `keep` rebuilds it on the defining path and
the conjunct stays as it is. -/
theorem skipped_path_kept : Qc.map (foldConj lookL ownL keptEq skipConcat) = Qc := by
  unfold Qc ownL; fold_simp

/-- **Control (the skipped concatenation not protected)**: if `keep` substituted
the concatenation on the defining path, `concat(h, l) = 0x5a` would become
`concat(h, 0xa) = 0x5a`, and the fact `l = 0xa` would leave the query
(`lib/VC/FoldTopEqs.cpp:440-445` at cfe9cc3). Here the skip is off, so nothing
protects the concatenation, and the result alone is weaker (`h = 5`, `l = 0`
satisfies the result only). -/
theorem unprotected_path :
    Qc.map (foldConj lookL ownL keptEq noSkip) =
      [.eq (.concat h (.bv (0xa : BitVec 4))) (.bv (0x5a : BitVec 8))] ∧
    ¬ (∀ ρ : Env 8, Conj.Holds ρ Qc ↔
      Conj.Holds ρ (Qc.map (foldConj lookL ownL keptEq noSkip))) := by
  have hQ : Qc.map (foldConj lookL ownL keptEq noSkip) =
      [.eq (.concat h (.bv (0xa : BitVec 4))) (.bv (0x5a : BitVec 8))] := by
    unfold Qc ownL; fold_simp
  refine ⟨hQ, ?_⟩
  intro hall
  rw [hQ] at hall
  let ρ : Env 8 := fun
    | .bv 4, 3 => 5 | .bv _, _ => 0 | .bool, _ => false | .memory, _ => fun _ => 0
  have h := (hall ρ).mpr (by intro c hc; simp at hc; subst hc; decide)
  have := h _ List.mem_cons_self
  revert this; decide

/-! ## A fact no conjunct keeps -/

/-- The value-preserving rewrite of `t = 5` into `t ≤ 5 ∧ t ≥ 5`, after round 1
kept `t = 5`. -/
theorem split_iff (t : Target 8 (.bv 8)) (ρ : Env 8) :
    Conj.Holds ρ [.eq t (.bv 5)] ↔ Conj.Holds ρ [.ule t (.bv 5), .uge t (.bv 5)] := by
  simp only [Conj.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Target.eval]
  have key : ∀ v : BitVec 8, ((v == 5) = true ↔
      (decide (v.toNat ≤ (5 : BitVec 8).toNat) = true ∧
        decide (v.toNat ≥ (5 : BitVec 8).toNat) = true)) := by decide
  exact key (t.eval ρ)

/-- **Control (a fact no conjunct keeps)**: round 1 keeps `x = 5`; the
re-simplification turns it into `x ≤ 5 ∧ x ≥ 5`; round 2 still substitutes
`x := 5` (the C++ map keeps it), no conjunct owns `x`, and the query becomes
`5 ≤ 5 ∧ 5 ≥ 5`. At `x = 6` the result holds and `Q₀` does not; the trail
`[x := 5]` excludes it. -/
theorem unowned_fact :
    TrailRun [.eq x (.bv 5)] ([] ++ [F₅] ++ [[]])
      [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] ∧
    ∃ ρ : Env 8,
      Conj.Holds ρ [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] ∧
      ¬ Conj.Holds ρ [.eq x (.bv 5)] ∧
      ¬ Conj.Holds ρ (trailConj ([] ++ [F₅] ++ [[]]) ++
        [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)]) := by
  have r1 : TrailRun [.eq x (.bv 5)] ([] ++ [F₅]) [.ule x (.bv 5), .uge x (.bv 5)] := by
    refine .round (own := ownAll) (kept := keptEq) (skip := noSkip) .start ?_
      (by simpa using look₅_sound) ?_
    · intro f hf
      simp only [F₅, List.mem_singleton] at hf
      subst hf
      exact ⟨_, List.mem_cons_self, by facts_simp⟩
    · intro ρ
      rw [show [Target.eq x (.bv 5)].map (foldConj look₅ ownAll keptEq noSkip) =
        [.eq x (.bv 5)] by fold_simp]
      exact split_iff x ρ
  have r2 : TrailRun [.eq x (.bv 5)] ([] ++ [F₅] ++ [[]])
      [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] := by
    refine .round (own := ownAll) (kept := keptNone) (skip := noSkip) r1 (by simp)
      (by simpa using look₅_sound) ?_
    intro ρ
    rw [show [Target.ule x (.bv 5), .uge x (.bv 5)].map (foldConj look₅ ownAll keptNone noSkip) =
        [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] by fold_simp]
  let ρ : Env 8 := fun | .bv _, _ => 6 | .bool, _ => false | .memory, _ => fun _ => 0
  have hQ : Conj.Holds ρ
      [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] := by
    intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide
  have h0 : ¬ Conj.Holds ρ [.eq x (.bv 5)] := by
    intro h; have := h _ List.mem_cons_self; revert this; decide
  exact ⟨r2, ρ, hQ, h0, fun h => h0 ((r2.iff ρ).mpr h)⟩

/-! ## The result alone is not equisatisfiable -/

/-- `x * x`, 8 bits. -/
abbrev sq : Target 8 (.bv 8) := .mul x x
def Fsq : List (Fact 8) := [⟨_, sq, .bv 5⟩]
def lookSq : Look 8 := fun _ t => match t with
  | .mul (.var (.bv 8) 0) (.var (.bv 8) 0) => some (.bv 5)
  | _ => none

theorem lookSq_sound : Look.Sound Fsq lookSq := by
  intro s k v hk
  unfold lookSq at hk
  split at hk
  · cases hk; simp [Fsq]
  · cases hk

@[local simp] theorem lookSq_bool (t : Target 8 .bool) : lookSq .bool t = none := by
  cases t <;> rfl

/-- `x * x = 5` has no model over 8 bits (an odd square is 1 mod 8). -/
theorem sq_unsat : ¬ ∃ ρ : Env 8, Conj.Holds ρ [.eq sq (.bv 5)] := by
  rintro ⟨ρ, h⟩
  have := h _ List.mem_cons_self
  simp only [Target.eval, beq_iff_eq] at this
  revert this; generalize ρ (.bv 8) 0 = v; revert v; decide

/-- **Control (the result alone is not enough)**: the run of `unowned_fact` on
the unsatisfiable `x * x = 5` gives `5 ≤ 5 ∧ 5 ≥ 5`, which is satisfiable. With
its trail `[x * x := 5]` the result is unsatisfiable, as `Q₀` is
(`TrailRun.sat_iff`). -/
theorem sat_without_trail :
    TrailRun [.eq sq (.bv 5)] ([] ++ [Fsq] ++ [[]])
      [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] ∧
    (∃ ρ : Env 8,
      Conj.Holds ρ [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)]) ∧
    ¬ (∃ ρ : Env 8, Conj.Holds ρ [.eq sq (.bv 5)]) ∧
    ¬ (∃ ρ : Env 8, Conj.Holds ρ (trailConj ([] ++ [Fsq] ++ [[]]) ++
      [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)])) := by
  have r1 : TrailRun [.eq sq (.bv 5)] ([] ++ [Fsq]) [.ule sq (.bv 5), .uge sq (.bv 5)] := by
    refine .round (own := ownAll) (kept := keptEq) (skip := noSkip) .start ?_
      (by simpa using lookSq_sound) ?_
    · intro f hf
      simp only [Fsq, List.mem_singleton] at hf
      subst hf
      exact ⟨_, List.mem_cons_self, by facts_simp⟩
    · intro ρ
      rw [show [Target.eq sq (.bv 5)].map (foldConj lookSq ownAll keptEq noSkip) =
        [.eq sq (.bv 5)] by fold_simp]
      exact split_iff sq ρ
  have r2 : TrailRun [.eq sq (.bv 5)] ([] ++ [Fsq] ++ [[]])
      [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] := by
    refine .round (own := ownAll) (kept := keptNone) (skip := noSkip) r1 (by simp)
      (by simpa using lookSq_sound) ?_
    intro ρ
    rw [show [Target.ule sq (.bv 5), .uge sq (.bv 5)].map
        (foldConj lookSq ownAll keptNone noSkip) =
        [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] by
      simp (disch := first | decide | rfl) [foldConj, replace_of_not_lit, replace_lit,
        Target.mapKids]
      constructor <;> rfl]
  refine ⟨r2, ⟨ρ₀, ?_⟩, sq_unsat, fun h => sq_unsat (r2.sat_iff.mpr h)⟩
  intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide

/-! ## The concat-ite hoist -/

open SeaM.Target in
/-- `concat(ite(b, 1, 2), 3) = ite(b, concat(1, 3), concat(2, 3))`, 4-bit parts. -/
example (ρ : Env 8) :
    (ConcatList.fold (.cons (.ite b (.bv (1 : BitVec 4)) (.bv 2)) (.cons (.bv (3 : BitVec 4)) .nil))
      : Target 8 _).eval ρ =
    (Target.ite b (ConcatList.fold (.cons (.bv (1 : BitVec 4)) (.cons (.bv 3) .nil)))
      (ConcatList.fold (.cons (.bv (2 : BitVec 4)) (.cons (.bv 3) .nil)))).eval ρ :=
  hoist_eval (.ite (.same .nil)) ρ

open SeaM.Target in
/-- **Control (two conditions)**: parts on different conditions do not hoist on
one of them. `concat(ite(b, 1, 2), ite(c, 3, 4))` differs from
`ite(b, concat(1, 3), concat(2, 4))` where `b` holds and `c` does not; the C++
takes the condition of every ite part to be one node (`condOf`). -/
theorem two_conditions :
    ¬ ∀ ρ : Env 8,
      (ConcatList.fold (.cons (.ite b (.bv (1 : BitVec 4)) (.bv 2))
        (.cons (.ite (.var .bool 5) (.bv (3 : BitVec 4)) (.bv 4)) .nil)) : Target 8 _).eval ρ =
      (Target.ite b (ConcatList.fold (.cons (.bv (1 : BitVec 4)) (.cons (.bv 3) .nil)))
        (ConcatList.fold (.cons (.bv (2 : BitVec 4)) (.cons (.bv 4) .nil)))).eval ρ := by
  intro hall
  let ρ : Env 8 := fun
    | .bool, 2 => true | .bool, _ => false | .bv _, _ => 0 | .memory, _ => fun _ => 0
  have := hall ρ
  revert this; decide

/-! ## Lost facts (`LostRun`) -/

@[local simp] theorem numeral?_bv {w : Nat} (v : BitVec w) :
    numeral? (Target.bv (n := 8) v) = some v := rfl

/-- The simp set that evaluates a round on a concrete query: its result, the facts
it substitutes and those it loses. The facts of the query's conjuncts, the
lookups and the kept conjuncts are passed as lemmas, with the literals in simp
normal form (`5#8`). -/
syntax "hits_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| hits_simp [$ts,*]) =>
    `(tactic| simp (disch := first | decide | rfl | simp [protects, ownOf, Target.isEq,
        Target.isConcat, Target.isLit, $ts,*])
      [lostOf, foldHits, foldConj, keepHits_of_protects, keepHits_of_not_protects,
        replaceHits_of_not_lit, replaceHits_lit, keep_lit, keep_of_protects, keep_of_not_protects,
        replace_of_not_lit, replace_lit, Target.mapKids, Target.kids, protects, Target.isEq,
        Target.isConcat, Target.isLit, ownOf, $ts,*])

/-- The round loses a model: its result and its lost facts hold, its query does
not (the negation of `round_of_lost`'s conclusion). -/
def RoundLoses (look : Look 8) (own : Target 8 .bool → TermPred 8)
    (kept : Target 8 .bool → Bool) (skip : TermPred 8) (Q : List (Target 8 .bool)) : Prop :=
  ∃ ρ : Env 8, Conj.Holds ρ (Q.map (foldConj look own kept skip)) ∧
    (∀ f ∈ lostOf look own kept skip Q, f.Holds ρ) ∧ ¬ Conj.Holds ρ Q

theorem factsOf_x5 : factsOf noSkip (.eq x (.bv 5#8)) = [⟨_, x, .bv 5#8⟩] := by facts_simp
theorem factsOf_ult : factsOf noSkip (.ult x y) = [] := by facts_simp
theorem factsOf_ule : factsOf noSkip (.ule x (.bv 5#8)) = [] := by facts_simp
theorem factsOf_uge : factsOf noSkip (.uge x (.bv 5#8)) = [] := by facts_simp

theorem kept_x5 : keptOf look₅ noSkip (.eq x (.bv 5#8)) = true :=
  keptOf_of_own _ _ _ _ x (by simp [ownOf, factsOf_x5])
theorem kept_ult : keptOf look₅ noSkip (.ult x y) = false := by simp [keptOf, ownOf, factsOf_ult]
theorem kept_ule : keptOf look₅ noSkip (.ule x (.bv 5#8)) = false := by
  simp [keptOf, ownOf, factsOf_ule]
theorem kept_uge : keptOf look₅ noSkip (.uge x (.bv 5#8)) = false := by
  simp [keptOf, ownOf, factsOf_uge]

/-! ### An owned fact is not lost -/

theorem fold₅_own : Q₀.map (foldConj look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip) =
    [.eq x (.bv 5), .ult (.bv 5) y] := by
  hits_simp [Q₀, factsOf_x5, factsOf_ult, kept_x5, kept_ult]

theorem lost₅ : lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Q₀ = [] := by
  hits_simp [Q₀, factsOf_x5, factsOf_ult, kept_x5, kept_ult]

/-- `run₅` with the C++ ownership: `x = 5` owns `x`. -/
theorem lostRun₅ : LostRun Q₀ ([] ++ [F₅])
    ([] ++ lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Q₀)
    [.eq x (.bv 5), .ult (.bv 5) y] := by
  refine .roundOf .start ?_ (by simpa using look₅_sound) ?_ fun ρ => by rw [fold₅_own]
  · intro f hf
    simp only [F₅, List.mem_singleton] at hf
    subst hf
    exact ⟨.eq x (.bv 5), by simp [Q₀], by facts_simp⟩
  · intro c hc f hf
    simp only [Q₀, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · facts_simp at hf; subst hf; rfl
    · facts_simp at hf

/-- **An owned fact substituted elsewhere is not lost**: `x = 5` owns `x`, so
the substitution of `x` in `x < y` loses nothing; the result alone is equivalent
to `Q₀` (`LostRun.iff`), its owner keeps the fact. -/
theorem owned_not_lost :
    lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Q₀ = [] ∧
    ∀ ρ : Env 8, Conj.Holds ρ Q₀ ↔ Conj.Holds ρ [.eq x (.bv 5), .ult (.bv 5) y] :=
  ⟨lost₅, fun ρ => by simpa [lost₅, lostConj] using lostRun₅.iff ρ⟩

/-! ### A lost fact is added back -/

def Qx : List (Target 8 .bool) := [.eq x (.bv 5)]
def Qs : List (Target 8 .bool) := [.ule x (.bv 5), .uge x (.bv 5)]
def Qf : List (Target 8 .bool) := [.ule (.bv (5 : BitVec 8)) (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)]

theorem lostR1 : lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qx = [] := by
  hits_simp [Qx, factsOf_x5, kept_x5]

/-- The second round of `unowned_fact` with the C++ ownership: no conjunct owns
`x`, both substitute it, so it is lost (once per occurrence; the C++ records a
key once). -/
theorem lostR2 : lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qs =
    [⟨_, x, .bv 5⟩, ⟨_, x, .bv 5⟩] := by
  hits_simp [Qs, factsOf_ule, factsOf_uge, kept_ule, kept_uge]

/-- The run of `unowned_fact` with the C++ ownership. -/
theorem lostRunSplit : LostRun Qx ([] ++ [F₅] ++ [[]])
    ([] ++ lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qx ++
      lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qs) Qf := by
  have hreg₁ : ∀ c ∈ Qx, ∀ f ∈ factsOf noSkip c, (look₅ f.s f.key).isSome := by
    intro c hc f hf
    simp only [Qx, List.mem_singleton] at hc
    subst hc
    facts_simp at hf; subst hf; rfl
  have r1 : LostRun Qx ([] ++ [F₅])
      ([] ++ lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qx) Qs := by
    refine .roundOf .start ?_ (by simpa using look₅_sound) hreg₁ ?_
    · intro f hf
      simp only [F₅, List.mem_singleton] at hf
      subst hf
      exact ⟨.eq x (.bv 5), by simp [Qx], by facts_simp⟩
    · intro ρ
      rw [show Qx.map (foldConj look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip) =
          [.eq x (.bv 5)] by hits_simp [Qx, factsOf_x5, kept_x5]]
      exact split_iff x ρ
  refine .roundOf r1 (by simp) (by simpa using look₅_sound) ?_ fun ρ => ?_
  · intro c hc f hf
    simp only [Qs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> facts_simp at hf
  · rw [show Qs.map (foldConj look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip) = Qf by
      hits_simp [Qs, Qf, factsOf_ule, factsOf_uge, kept_ule, kept_uge]]

/-- **A lost fact is added back**: in the run of `unowned_fact`, the second
round substitutes `x` where no conjunct owns it; with the lost fact `x = 5` added
back, the result `5 ≤ 5 ∧ 5 ≥ 5` is equivalent to `x = 5`
(`LostRun.iff_readd`; the result alone is not, `unowned_fact`). -/
theorem lost_readded :
    lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qs =
      [⟨_, x, .bv 5⟩, ⟨_, x, .bv 5⟩] ∧
    ∀ ρ : Env 8, Conj.Holds ρ Qx ↔ Conj.Holds ρ ([.eq x (.bv 5), .eq x (.bv 5)] ++ Qf) := by
  refine ⟨lostR2, fun ρ => ?_⟩
  have := lostRunSplit.iff_readd noSkip (fun _ => false) (by simp) ρ
  simpa [lostR1, lostR2, lostConj, Fact.conj] using this

/-- **Control (a lost fact reported as stated)**: if the test `stated` reported
`x = 5` as stated by the result, which no conjunct of `5 ≤ 5 ∧ 5 ≥ 5` does
(hypothesis `hst` of `LostRun.iff_readd` fails), nothing would be added back and
the result would admit `x = 6` (`unowned_fact`). -/
theorem unstated_needed :
    ¬ (∀ f ∈ [] ++ lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qx ++
        lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qs,
      (fun _ => true : Fact 8 → Bool) f = true → ∃ c ∈ Qf, f ∈ factsOf noSkip c) ∧
    ¬ ∀ ρ : Env 8, Conj.Holds ρ Qx ↔
      Conj.Holds ρ (lostConj (([] ++ lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip)
        noSkip Qx ++ lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip
          Qs).filter fun _ => !true) ++ Qf) := by
  constructor
  · intro hst
    obtain ⟨c, hc, hf⟩ := hst ⟨_, x, .bv 5⟩ (by simp [lostR1, lostR2]) rfl
    simp only [Qf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> facts_simp at hf
  · intro hall
    obtain ⟨_, ρ, hQ, h0, _⟩ := unowned_fact
    have := (hall ρ).mpr
    rw [List.filter_eq_nil_iff.mpr (by simp)] at this
    simp only [lostConj, List.map_nil, List.nil_append] at this
    exact h0 (this hQ)

@[local simp] theorem lookSq_x : lookSq (.bv 8) x = none := rfl
@[local simp] theorem lookSq_sq : lookSq (.bv 8) sq = some (.bv 5) := rfl

def Qsq : List (Target 8 .bool) := [.eq sq (.bv 5)]
def QsqS : List (Target 8 .bool) := [.ule sq (.bv 5), .uge sq (.bv 5)]

theorem factsOf_sq5 : factsOf noSkip (.eq sq (.bv 5#8)) = [⟨_, sq, .bv 5#8⟩] := by facts_simp
theorem factsOf_sqS : factsOf noSkip (.ule sq (.bv 5#8)) = [] ∧
    factsOf noSkip (.uge sq (.bv 5#8)) = [] := by constructor <;> facts_simp

theorem kept_sq : keptOf lookSq noSkip (.eq sq (.bv 5#8)) = true ∧
    keptOf lookSq noSkip (.ule sq (.bv 5#8)) = false ∧
    keptOf lookSq noSkip (.uge sq (.bv 5#8)) = false :=
  ⟨keptOf_of_own _ _ _ _ sq (by simp [ownOf, factsOf_sq5]),
    by simp [keptOf, ownOf, factsOf_sqS], by simp [keptOf, ownOf, factsOf_sqS]⟩

/-- **The design note's example, fixed**: `x * x = 5` over 8 bits is
unsatisfiable; the run of `sat_without_trail` loses `x * x = 5` in its second
round, and the result with it added back, `x * x = 5 ∧ 5 ≤ 5 ∧ 5 ≥ 5`, is
unsatisfiable too (`LostRun.sat_iff_readd`). -/
theorem readded_unsat :
    lostOf lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip QsqS =
      [⟨_, sq, .bv 5⟩, ⟨_, sq, .bv 5⟩] ∧
    ¬ ∃ ρ : Env 8, Conj.Holds ρ ([.eq sq (.bv 5), .eq sq (.bv 5)] ++ Qf) := by
  have hl1 : lostOf lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip Qsq = [] := by
    hits_simp [Qsq, factsOf_sq5, kept_sq]
  have hl2 : lostOf lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip QsqS =
      [⟨_, sq, .bv 5⟩, ⟨_, sq, .bv 5⟩] := by
    hits_simp [QsqS, factsOf_sqS, kept_sq]
  have r1 : LostRun Qsq ([] ++ [Fsq])
      ([] ++ lostOf lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip Qsq) QsqS := by
    refine .roundOf .start ?_ (by simpa using lookSq_sound) ?_ fun ρ => ?_
    · intro f hf
      simp only [Fsq, List.mem_singleton] at hf
      subst hf
      exact ⟨.eq sq (.bv 5), by simp [Qsq], by facts_simp⟩
    · intro c hc f hf
      simp only [Qsq, List.mem_singleton] at hc
      subst hc
      facts_simp at hf; subst hf; rfl
    · rw [show Qsq.map (foldConj lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip) =
          [.eq sq (.bv 5)] by hits_simp [Qsq, factsOf_sq5, kept_sq]]
      exact split_iff sq ρ
  have r2 : LostRun Qsq ([] ++ [Fsq] ++ [[]])
      ([] ++ lostOf lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip Qsq ++
        lostOf lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip QsqS) Qf := by
    refine .roundOf r1 (by simp) (by simpa using lookSq_sound) ?_ fun ρ => ?_
    · intro c hc f hf
      simp only [QsqS, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> facts_simp at hf
    · rw [show QsqS.map (foldConj lookSq (ownOf lookSq noSkip) (keptOf lookSq noSkip) noSkip) =
          Qf by hits_simp [QsqS, Qf, factsOf_sqS, kept_sq]]
  refine ⟨hl2, fun hsat => sq_unsat ?_⟩
  have := (r2.sat_iff_readd noSkip (fun _ => false) (by simp)).mpr
  obtain ⟨ρ, hρ⟩ := hsat
  exact this ⟨ρ, by simpa [hl1, hl2, lostConj, Fact.conj] using hρ⟩

/-! ### A dropped round's lost facts do not count -/

/-- `x * y`, and `3 * y` after the substitution of `x = 3`. -/
abbrev T : Target 8 (.bv 8) := .mul x y
abbrev T' : Target 8 (.bv 8) := .mul (.bv 3) y

/-- `x = 3 ∧ x * y = 7 ∧ x * y ≤ x * y`. -/
def Qd₀ : List (Target 8 .bool) := [.eq x (.bv 3), .eq T (.bv 7), .ule T T]
/-- The first round's result `x = 3 ∧ 3 * y = 7 ∧ 7 ≤ 7`, with the last conjunct
rewritten back to `x * y ≤ x * y` (an injected rewrite: both are true). -/
def Qd₁ : List (Target 8 .bool) := [.eq x (.bv 3), .eq T' (.bv 7), .ule T T]

def Δd₁ : List (Fact 8) := [⟨_, x, .bv 3⟩, ⟨_, T, .bv 7⟩]
def Δd₂ : List (Fact 8) := [⟨_, T', .bv 7⟩]

/-- The map after the first round: `x := 3`, `x * y := 7`. -/
def lookD₁ : Look 8 := fun _ t => match t with
  | .var (.bv 8) 0 => some (.bv 3)
  | .mul (.var (.bv 8) 0) (.var (.bv 8) 1) => some (.bv 7)
  | _ => none

/-- The map after the second round: also `3 * y := 7`. -/
def lookD₂ : Look 8 := fun _ t => match t with
  | .var (.bv 8) 0 => some (.bv 3)
  | .mul a (.var (.bv 8) 1) => match a with
    | .var (.bv 8) 0 => some (.bv 7)
    | .bv c => if c = 3 then some (.bv 7) else none
    | _ => none
  | _ => none

theorem lookD₁_sound : Look.Sound Δd₁ lookD₁ := by
  intro s k v hk
  unfold lookD₁ at hk
  split at hk
  · cases hk; simp [Δd₁]
  · cases hk; simp [Δd₁]
  · cases hk

theorem lookD₂_sound : Look.Sound (Δd₁ ++ Δd₂) lookD₂ := by
  intro s k v hk
  unfold lookD₂ at hk
  split at hk
  · cases hk; simp [Δd₁]
  · split at hk
    · cases hk; simp [Δd₁]
    · split at hk
      · cases hk; subst_vars; simp [Δd₂]
      · cases hk
    · cases hk
  · cases hk

@[local simp] theorem lookD₁_x : lookD₁ (.bv 8) x = some (.bv 3) := rfl
@[local simp] theorem lookD₁_y : lookD₁ (.bv 8) y = none := rfl
@[local simp] theorem lookD₁_T : lookD₁ (.bv 8) T = some (.bv 7) := rfl
@[local simp] theorem lookD₁_bool (t : Target 8 .bool) : lookD₁ .bool t = none := by
  cases t <;> rfl
@[local simp] theorem lookD₂_x : lookD₂ (.bv 8) x = some (.bv 3) := rfl
@[local simp] theorem lookD₂_y : lookD₂ (.bv 8) y = none := rfl
@[local simp] theorem lookD₂_T : lookD₂ (.bv 8) T = some (.bv 7) := rfl
@[local simp] theorem lookD₂_T' : lookD₂ (.bv 8) T' = some (.bv 7) := rfl
@[local simp] theorem lookD₂_bool (t : Target 8 .bool) : lookD₂ .bool t = none := by
  cases t <;> rfl

theorem factsOf_x3 : factsOf noSkip (.eq x (.bv 3#8)) = [⟨_, x, .bv 3#8⟩] := by facts_simp
theorem factsOf_T7 : factsOf noSkip (.eq T (.bv 7#8)) = [⟨_, T, .bv 7#8⟩] := by facts_simp
theorem factsOf_T'7 : factsOf noSkip (.eq T' (.bv 7#8)) = [⟨_, T', .bv 7#8⟩] := by facts_simp
theorem factsOf_TT : factsOf noSkip (.ule T T) = [] := by facts_simp

theorem keptD₁ : keptOf lookD₁ noSkip (.eq x (.bv 3#8)) = true ∧
    keptOf lookD₁ noSkip (.eq T (.bv 7#8)) = true ∧ keptOf lookD₁ noSkip (.ule T T) = false :=
  ⟨keptOf_of_own _ _ _ _ x (by simp [ownOf, factsOf_x3]),
    keptOf_of_own _ _ _ _ T (by simp [ownOf, factsOf_T7]),
    by simp [keptOf, ownOf, factsOf_TT]⟩

theorem keptD₂ : keptOf lookD₂ noSkip (.eq x (.bv 3#8)) = true ∧
    keptOf lookD₂ noSkip (.eq T' (.bv 7#8)) = true ∧
    keptOf lookD₂ noSkip (.ule T T) = false :=
  ⟨keptOf_of_own _ _ _ _ x (by simp [ownOf, factsOf_x3]),
    keptOf_of_own _ _ _ _ T' (by simp [ownOf, factsOf_T'7]),
    by simp [keptOf, ownOf, factsOf_TT]⟩

/-- Both rounds give `x = 3 ∧ 3 * y = 7 ∧ 7 ≤ 7`. -/
def Qd : List (Target 8 .bool) := [.eq x (.bv 3), .eq T' (.bv 7), .ule (.bv (7 : BitVec 8)) (.bv 7)]

theorem foldD₁ : Qd₀.map (foldConj lookD₁ (ownOf lookD₁ noSkip) (keptOf lookD₁ noSkip) noSkip) =
    Qd := by
  hits_simp [Qd₀, Qd, factsOf_x3, factsOf_T7, factsOf_TT, keptD₁]

theorem foldD₂ : Qd₁.map (foldConj lookD₂ (ownOf lookD₂ noSkip) (keptOf lookD₂ noSkip) noSkip) =
    Qd := by
  hits_simp [Qd₁, Qd, factsOf_x3, factsOf_T'7, factsOf_TT, keptD₂]

theorem lostD₁ : lostOf lookD₁ (ownOf lookD₁ noSkip) (keptOf lookD₁ noSkip) noSkip Qd₀ = [] := by
  hits_simp [Qd₀, factsOf_x3, factsOf_T7, factsOf_TT, keptD₁]

theorem lostD₂ : lostOf lookD₂ (ownOf lookD₂ noSkip) (keptOf lookD₂ noSkip) noSkip Qd₁ =
    [⟨_, T, .bv 7⟩, ⟨_, T, .bv 7⟩] := by
  hits_simp [Qd₁, factsOf_x3, factsOf_T'7, factsOf_TT, keptD₂]

/-- The injected rewrite `7 ≤ 7` to `x * y ≤ x * y` keeps the models. -/
theorem qd_iff (ρ : Env 8) : Conj.Holds ρ Qd ↔ Conj.Holds ρ Qd₁ := by
  simp [Conj.Holds, Qd, Qd₁, Target.eval]

/-- **A dropped round's lost facts do not count**: the first round of `Qd₀` is
kept and loses nothing (`x` and `x * y` are owned), so `Qd₀` is equivalent to
`Qd₁` alone. The second round loses `x * y = 7`: `3 * y = 7` now owns `3 * y`,
and `x * y ≤ x * y` still holds `x * y`. Its result is its query `Qd₁`, so the
C++ drops it with its lost facts (`lib/VC/FoldTopEqs.cpp:559-560` at
a8ea692) and adds nothing back: that round is no round of the `LostRun`. -/
theorem dropped_round :
    lostOf lookD₂ (ownOf lookD₂ noSkip) (keptOf lookD₂ noSkip) noSkip Qd₁ =
      [⟨_, T, .bv 7⟩, ⟨_, T, .bv 7⟩] ∧
    (∀ ρ : Env 8, Conj.Holds ρ
      (Qd₁.map (foldConj lookD₂ (ownOf lookD₂ noSkip) (keptOf lookD₂ noSkip) noSkip)) ↔
        Conj.Holds ρ Qd₁) ∧
    ∀ ρ : Env 8, Conj.Holds ρ Qd₀ ↔ Conj.Holds ρ Qd₁ := by
  have r1 : LostRun Qd₀ ([] ++ [Δd₁])
      ([] ++ lostOf lookD₁ (ownOf lookD₁ noSkip) (keptOf lookD₁ noSkip) noSkip Qd₀) Qd₁ := by
    refine .roundOf .start ?_ (by simpa using lookD₁_sound) ?_ fun ρ => by
      rw [foldD₁]; exact qd_iff ρ
    · intro f hf
      simp only [Δd₁, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨.eq x (.bv 3), by simp [Qd₀], by facts_simp⟩
      · exact ⟨.eq T (.bv 7), by simp [Qd₀], by facts_simp⟩
    · intro c hc f hf
      simp only [Qd₀, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> facts_simp at hf <;> subst hf <;> rfl
  refine ⟨lostD₂, fun ρ => by rw [foldD₂]; exact qd_iff ρ, fun ρ => ?_⟩
  simpa [lostD₁, lostConj] using r1.iff ρ

/-! ### Each round hypothesis is needed -/

/-- **Control (an owner substituted, hypothesis 6)**: with the C++ ownership but
no conjunct kept, `x = 5` owns `x` and is substituted into `5 = 5`; `x` is owned,
so nothing is lost, and the result `5 = 5 ∧ 5 < y` admits `x = 0`. The other
hypotheses hold (`ownOf_sound`, `ownOf_complete`, and every fact registered). -/
theorem owner_substituted :
    (∀ c ∈ Q₀, ∀ f ∈ factsOf noSkip c, (look₅ f.s f.key).isSome) ∧
    ¬ (∀ c ∈ Q₀, ∀ s t, ownOf look₅ noSkip c s t = true → keptNone c = true) ∧
    RoundLoses look₅ (ownOf look₅ noSkip) keptNone noSkip Q₀ := by
  refine ⟨?_, ?_, ρ₀, ?_, ?_, ?_⟩
  · intro c hc f hf
    simp only [Q₀, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · facts_simp at hf; subst hf; rfl
    · facts_simp at hf
  · intro h
    have := h (.eq x (.bv 5)) (by simp [Q₀]) _ x (by simp [ownOf]; facts_simp)
    cases this
  · rw [show Q₀.map (foldConj look₅ (ownOf look₅ noSkip) keptNone noSkip) =
        [.eq (.bv (5 : BitVec 8)) (.bv 5), .ult (.bv 5) y] by
      hits_simp [Q₀, factsOf_x5, factsOf_ult]]
    intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide
  · rw [show lostOf look₅ (ownOf look₅ noSkip) keptNone noSkip Q₀ = [] by
      hits_simp [Q₀, factsOf_x5, factsOf_ult]]
    simp
  · intro h; have := h _ List.mem_cons_self; revert this; decide

open Classical in
/-- The keys of the facts `F`. -/
noncomputable def keyIn (F : List (Fact 8)) : TermPred 8 :=
  fun s t => decide (∃ v, (⟨s, t, v⟩ : Fact 8) ∈ F)

theorem keyIn_sub {F G : List (Fact 8)} {look : Look 8}
    (hF : ∀ f ∈ F, f ∈ G ∧ look f.s f.key = some f.val) {s : Ty} {t : Target 8 s}
    (h : keyIn F s t = true) : ∃ v, (⟨s, t, v⟩ : Fact 8) ∈ G ∧ look s t = some v := by
  obtain ⟨v, hv⟩ : ∃ v, (⟨s, t, v⟩ : Fact 8) ∈ F := by simpa [keyIn] using h
  exact ⟨v, (hF _ hv).1, (hF _ hv).2⟩

/-- Every conjunct is rebuilt by `keep`. -/
abbrev keptAll : Target 8 .bool → Bool := fun _ => true

/-- `x ≤ 5` claims to own `x`. -/
noncomputable def ownUle : Target 8 .bool → TermPred 8
  | .ule _ _ => keyIn F₅
  | _ => fun _ _ => false

/-- **Control (an unsound owner, hypothesis 4)**: if `x ≤ 5` owned `x`, which it
does not state, `x ≥ 5` would become `5 ≥ 5` with nothing lost, and the result
`x ≤ 5 ∧ 5 ≥ 5` admits `x = 3`. -/
theorem unsound_owner :
    (∀ c ∈ Qs, ∀ f ∈ factsOf noSkip c, (look₅ f.s f.key).isSome) ∧
    (∀ c ∈ Qs, ∀ f ∈ factsOf noSkip c, look₅ f.s f.key = some f.val → ownUle c f.s f.key = true) ∧
    (∀ c ∈ Qs, ∀ s t, ownUle c s t = true → keptAll c = true) ∧
    ¬ (∀ c ∈ Qs, ∀ s t, ownUle c s t = true →
      ∃ v, ⟨s, t, v⟩ ∈ factsOf noSkip c ∧ look₅ s t = some v) ∧
    RoundLoses look₅ ownUle keptAll noSkip Qs := by
  have hnil : ∀ c ∈ Qs, factsOf noSkip c = [] := by
    intro c hc
    simp only [Qs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> facts_simp
  refine ⟨fun c hc f hf => by simp [hnil c hc] at hf, fun c hc f hf => by simp [hnil c hc] at hf,
    fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, _⟩ := h (.ule x (.bv 5)) (by simp [Qs]) _ x (by simp [ownUle, keyIn, F₅])
    simp [factsOf_ule] at hv
  · let ρ : Env 8 := fun | .bv 8, 0 => 3 | .bv _, _ => 0 | .bool, _ => false | .memory, _ => fun _ => 0
    refine ⟨ρ, ?_, ?_, ?_⟩
    · rw [show Qs.map (foldConj look₅ ownUle keptAll noSkip) =
          [.ule x (.bv 5), .uge (.bv (5 : BitVec 8)) (.bv 5)] by
        hits_simp [Qs, ownUle, keyIn, F₅]]
      intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide
    · rw [show lostOf look₅ ownUle keptAll noSkip Qs = [] by
        hits_simp [Qs, ownUle, keyIn, F₅]]
      simp
    · intro h; have := h _ (List.mem_cons_of_mem _ List.mem_cons_self); revert this; decide

/-- The facts of `concat(h, l) = 0x5a`, either side. -/
def Fi : List (Fact 8) := [⟨_, .concat h l, .bv 0x5a⟩, ⟨_, h, .bv 5⟩, ⟨_, l, .bv 0xa⟩]

/-- `concat(h, l) = 0x5a` and `0x5a = concat(h, l)`. -/
def Qi : List (Target 8 .bool) :=
  [.eq (.concat h l) (.bv (0x5a : BitVec 8)), .eq (.bv (0x5a : BitVec 8)) (.concat h l)]

theorem factsOf_Qi : ∀ c ∈ Qi, factsOf noSkip c = Fi := by
  intro c hc
  simp only [Qi, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> facts_simp <;> rfl

/-- The map `concat(h, l) := 0x5a`, `h := 5`, `l := 0xa`. -/
def lookHL : Look 8 := fun _ t => match t with
  | .concat (.var (.bv 4) 3) (.var (.bv 4) 4) => some (.bv 0x5a)
  | .var (.bv 4) 3 => some (.bv 5)
  | .var (.bv 4) 4 => some (.bv 0xa)
  | _ => none

@[local simp] theorem lookHL_h : lookHL (.bv 4) h = some (.bv 5) := rfl
@[local simp] theorem lookHL_l : lookHL (.bv 4) l = some (.bv 0xa) := rfl
@[local simp] theorem lookHL_hl : lookHL (.bv (4 + 4)) (.concat h l) = some (.bv 0x5a) := rfl
@[local simp] theorem lookHL_bool (t : Target 8 .bool) : lookHL .bool t = none := by
  cases t <;> rfl

/-- The first conjunct owns the parts `h`, `l` only; the second the
concatenation only. -/
noncomputable def ownI : Target 8 .bool → TermPred 8
  | .eq a _ => if (numeral? a).isSome then keyIn [⟨_, .concat h l, .bv 0x5a⟩]
    else keyIn [⟨_, h, .bv 5⟩, ⟨_, l, .bv 0xa⟩]
  | _ => fun _ _ => false

/-- **Control (an incomplete owner, hypothesis 5)**: if `concat(h, l) = 0x5a`
owned its parts but not the concatenation it states, `keep` would substitute the
concatenation (`0x5a = 0x5a`), and its owner `0x5a = concat(h, l)` would have
the parts substituted (`0x5a = concat(5, 0xa)`). Every key is owned somewhere,
nothing is lost, and the result is true everywhere, `h = 0` included. -/
theorem incomplete_owner :
    (∀ c ∈ Qi, ∀ f ∈ factsOf noSkip c, (lookHL f.s f.key).isSome) ∧
    (∀ c ∈ Qi, ∀ s t, ownI c s t = true →
      ∃ v, ⟨s, t, v⟩ ∈ factsOf noSkip c ∧ lookHL s t = some v) ∧
    (∀ c ∈ Qi, ∀ s t, ownI c s t = true → keptAll c = true) ∧
    ¬ (∀ c ∈ Qi, ∀ f ∈ factsOf noSkip c, lookHL f.s f.key = some f.val →
      ownI c f.s f.key = true) ∧
    RoundLoses lookHL ownI keptAll noSkip Qi := by
  refine ⟨?_, ?_, fun _ _ _ _ _ => rfl, ?_, ρ₀, ?_, ?_, ?_⟩
  · intro c hc f hf
    rw [factsOf_Qi c hc] at hf
    simp only [Fi, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  · intro c hc s t ho
    rw [factsOf_Qi c hc]
    simp only [Qi, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine keyIn_sub (F := [⟨_, h, .bv 5⟩, ⟨_, l, .bv 0xa⟩]) ?_ ho
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact ⟨by simp [Fi], rfl⟩
    · refine keyIn_sub (F := [⟨_, .concat h l, .bv 0x5a⟩]) ?_ ho
      intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact ⟨by simp [Fi], rfl⟩
  · intro h'
    have := h' (.eq (.concat h l) (.bv (0x5a : BitVec 8))) (by simp [Qi])
      ⟨_, .concat h l, .bv 0x5a⟩ (by rw [factsOf_Qi _ (by simp [Qi])]; simp [Fi]) rfl
    simp [ownI, numeral?, keyIn] at this
  · rw [show Qi.map (foldConj lookHL ownI keptAll noSkip) =
        [.eq (.bv (0x5a : BitVec 8)) (.bv 0x5a),
          .eq (.bv (0x5a : BitVec 8))
            (.concat (.bv (5 : BitVec 4)) (.bv (0xa : BitVec 4)) : Target 8 (.bv 8))] by
      hits_simp [Qi, ownI, numeral?, keyIn]]
    intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide
  · rw [show lostOf lookHL ownI keptAll noSkip Qi = [] by hits_simp [Qi, ownI, numeral?, keyIn]]
    simp
  · intro h'; have := h' _ List.mem_cons_self; revert this; decide

/-- The map `h := 5`, `l := 0xa`: the concatenation is not registered. -/
def lookP : Look 8 := fun _ t => match t with
  | .var (.bv 4) 3 => some (.bv 5)
  | .var (.bv 4) 4 => some (.bv 0xa)
  | _ => none

@[local simp] theorem lookP_h : lookP (.bv 4) h = some (.bv 5) := rfl
@[local simp] theorem lookP_l : lookP (.bv 4) l = some (.bv 0xa) := rfl
@[local simp] theorem lookP_hl : lookP (.bv (4 + 4)) (.concat h l) = none := rfl
@[local simp] theorem lookP_bool (t : Target 8 .bool) : lookP .bool t = none := by
  cases t <;> rfl

theorem factsOf_hl : factsOf noSkip (.eq (.concat h l) (.bv 0x5a#8)) = Fi :=
  factsOf_Qi _ (by simp [Qi])

theorem ownOf_P : ownOf lookP noSkip (.eq (.concat h l) (.bv 0x5a#8)) =
    keyIn [⟨_, h, .bv 5⟩, ⟨_, l, .bv 0xa⟩] := by
  funext s t
  unfold ownOf keyIn
  rw [factsOf_Qi _ (by simp [Qi])]
  congr 1
  apply propext
  simp only [Fi, List.mem_cons, List.not_mem_nil, or_false, Fact.mk.injEq]
  constructor
  · rintro ⟨v, ⟨rfl, ht, hv⟩ | ⟨rfl, ht, hv⟩ | ⟨rfl, ht, hv⟩, hl⟩
    · obtain ⟨rfl⟩ := eq_of_heq ht; simp at hl
    · exact ⟨v, Or.inl ⟨rfl, ht, hv⟩⟩
    · exact ⟨v, Or.inr ⟨rfl, ht, hv⟩⟩
  · rintro ⟨v, ⟨rfl, ht, hv⟩ | ⟨rfl, ht, hv⟩⟩
    · obtain ⟨rfl⟩ := eq_of_heq ht; obtain ⟨rfl⟩ := eq_of_heq hv
      exact ⟨_, Or.inr (Or.inl ⟨rfl, HEq.rfl, HEq.rfl⟩), rfl⟩
    · obtain ⟨rfl⟩ := eq_of_heq ht; obtain ⟨rfl⟩ := eq_of_heq hv
      exact ⟨_, Or.inr (Or.inr ⟨rfl, HEq.rfl, HEq.rfl⟩), rfl⟩

theorem keptOf_P : keptOf lookP noSkip (.eq (.concat h l) (.bv 0x5a#8)) = true :=
  keptOf_of_own _ _ _ _ h (by rw [ownOf_P]; simp [keyIn])

/-- **Control (a stated key not registered, hypothesis 3)**: with the C++
ownership over a map that lacks `concat(h, l)`, the conjunct owns `h` and `l`,
`keep` substitutes the concatenation on the defining path, which is no key, and
the parts inside it: `concat(5, 0xa) = 0x5a`. They are owned, nothing is lost,
and the result is true everywhere. The C++ registers every fact of the round
before it substitutes. -/
theorem unregistered_path :
    ¬ (∀ c ∈ Qc, ∀ f ∈ factsOf noSkip c, (lookP f.s f.key).isSome) ∧
    RoundLoses lookP (ownOf lookP noSkip) (keptOf lookP noSkip) noSkip Qc := by
  refine ⟨?_, ρ₀, ?_, ?_, ?_⟩
  · intro h'
    have := h' (.eq (.concat h l) (.bv (0x5a : BitVec 8))) (by simp [Qc]) ⟨_, .concat h l, .bv 0x5a⟩
      (by rw [factsOf_Qi _ (by simp [Qi])]; simp [Fi])
    simp at this
  · rw [show Qc.map (foldConj lookP (ownOf lookP noSkip) (keptOf lookP noSkip) noSkip) =
        [.eq (.concat (.bv (5 : BitVec 4)) (.bv (0xa : BitVec 4)) : Target 8 (.bv 8))
          (.bv (0x5a : BitVec 8))] by
      hits_simp [Qc, ownOf_P, keptOf_P, keyIn]]
    intro c hc; simp at hc; subst hc; decide
  · rw [show lostOf lookP (ownOf lookP noSkip) (keptOf lookP noSkip) noSkip Qc = [] by
      hits_simp [Qc, ownOf_P, keptOf_P, keyIn, factsOf_hl, Fi]]
    simp
  · intro h'; have := h' _ List.mem_cons_self; revert this; decide

/-- The round's query is not the result with its lost facts: some environment
satisfies one and not the other (the failure of `LostRun.iff_holds` for the
round's `Q'`). -/
def RoundBreaks (look : Look 8) (own : Target 8 .bool → TermPred 8)
    (kept : Target 8 .bool → Bool) (skip : TermPred 8) (Q Q' : List (Target 8 .bool)) : Prop :=
  ∃ ρ : Env 8, ¬ (Conj.Holds ρ Q ↔
    (∀ f ∈ lostOf look own kept skip Q, f.Holds ρ) ∧ Conj.Holds ρ Q')

/-- The map `x := 6`, which is no fact of `x = 5`. -/
def look₆ : Look 8 := fun _ t => match t with
  | .var (.bv 8) 0 => some (.bv 6)
  | _ => none

@[local simp] theorem look₆_x : look₆ (.bv 8) x = some (.bv 6) := rfl
@[local simp] theorem look₆_bool (t : Target 8 .bool) : look₆ .bool t = none := by
  cases t <;> rfl

theorem kept_6 : keptOf look₆ noSkip (.eq x (.bv 5#8)) = false := by
  unfold keptOf
  rw [decide_eq_false_iff_not]
  rintro ⟨s, t, h⟩
  simp only [ownOf, decide_eq_true_eq] at h
  obtain ⟨v, hv, hl⟩ := h
  rw [factsOf_x5, List.mem_singleton] at hv
  cases hv
  simp at hl

/-- **Control (an unsound lookup, hypothesis 2 of a `LostRun` round)**: a lookup
that gives `x := 6` on `x = 5` (whose new facts are `x := 5`, so hypothesis 1
holds) has the round's other hypotheses: `x` is registered, and the C++
ownership holds (`x = 5` states `x` with the value 5, not the lookup's, so it
owns nothing and is substituted). The result `6 = 5` is false and the lost fact
is `x = 6`, so `x = 5` holds where its result with the lost fact cannot. -/
theorem unsound_lookup :
    (∀ f ∈ F₅, ∃ c ∈ Qx, f ∈ factsOf noSkip c) ∧
    (∀ c ∈ Qx, ∀ f ∈ factsOf noSkip c, (look₆ f.s f.key).isSome) ∧
    ¬ Look.Sound F₅ look₆ ∧
    RoundBreaks look₆ (ownOf look₆ noSkip) (keptOf look₆ noSkip) noSkip Qx
      (Qx.map (foldConj look₆ (ownOf look₆ noSkip) (keptOf look₆ noSkip) noSkip)) := by
  have hfold : Qx.map (foldConj look₆ (ownOf look₆ noSkip) (keptOf look₆ noSkip) noSkip) =
      [.eq (.bv (6 : BitVec 8)) (.bv 5)] := by
    hits_simp [Qx, factsOf_x5, kept_6]
  have hlost : lostOf look₆ (ownOf look₆ noSkip) (keptOf look₆ noSkip) noSkip Qx =
      [⟨_, x, .bv 6⟩] := by
    hits_simp [Qx, factsOf_x5, kept_6]
  let ρ : Env 8 := fun | .bv 8, 0 => 5 | .bv _, _ => 0 | .bool, _ => false | .memory, _ => fun _ => 0
  refine ⟨?_, ?_, ?_, ρ, ?_⟩
  · intro f hf
    simp only [F₅, List.mem_singleton] at hf
    subst hf
    exact ⟨.eq x (.bv 5), by simp [Qx], by facts_simp⟩
  · intro c hc f hf
    simp only [Qx, List.mem_singleton] at hc
    subst hc
    facts_simp at hf; subst hf; rfl
  · intro h
    have := h _ _ _ (look₆_x)
    simp [F₅] at this
  · rw [hfold, hlost]
    intro h
    have := (h.mp (by simp [Conj.Holds, Qx]; decide)).2 _ List.mem_cons_self
    revert this; decide

/-- The new facts of the round: `x := 5`, which `x < y` does not state. -/
def Qu : List (Target 8 .bool) := [.ult x y]

/-- **Control (a new fact no conjunct states, hypothesis 1 of a `LostRun`
round)**: the round of `x < y` with the new fact `x := 5` (a sound lookup; every
fact of `x < y`, none, is registered, and nothing is owned or kept) substitutes
`x` and loses it, so the result `5 < y` with the lost fact `x = 5` is stronger
than `x < y`, which holds at `x = 0`, `y = 6`. -/
theorem unstated_new_fact :
    ¬ (∀ f ∈ F₅, ∃ c ∈ Qu, f ∈ factsOf noSkip c) ∧
    Look.Sound F₅ look₅ ∧
    (∀ c ∈ Qu, ∀ f ∈ factsOf noSkip c, (look₅ f.s f.key).isSome) ∧
    RoundBreaks look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qu
      (Qu.map (foldConj look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip)) := by
  have hlost : lostOf look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qu =
      [⟨_, x, .bv 5⟩] := by
    hits_simp [Qu, factsOf_ult, kept_ult]
  refine ⟨?_, look₅_sound, ?_, ρ₀, ?_⟩
  · intro h
    obtain ⟨c, hc, hf⟩ := h ⟨_, x, .bv 5⟩ (by simp [F₅])
    simp only [Qu, List.mem_singleton] at hc
    subst hc
    simp [factsOf_ult] at hf
  · intro c hc f hf
    simp only [Qu, List.mem_singleton] at hc
    subst hc
    simp [factsOf_ult] at hf
  · rw [hlost]
    intro h
    have := (h.mp (by simp [Conj.Holds, Qu]; decide)).1 _ List.mem_cons_self
    revert this; unfold Fact.Holds; decide

/-- **Control (a re-simplification that changes the models, hypothesis 7 of a
`LostRun` round)**: the round of `x = 5` with the C++ ownership (the new fact
`x := 5` is its own, the lookup is sound, `x = 5` owns `x` and is kept, nothing
is lost) gives `x = 5`; a re-simplification to the empty query holds at `x = 0`
where `x = 5` does not. -/
theorem simp_changes_models :
    (∀ f ∈ F₅, ∃ c ∈ Qx, f ∈ factsOf noSkip c) ∧
    Look.Sound F₅ look₅ ∧
    (∀ c ∈ Qx, ∀ f ∈ factsOf noSkip c, (look₅ f.s f.key).isSome) ∧
    ¬ (∀ ρ : Env 8, Conj.Holds ρ (Qx.map (foldConj look₅ (ownOf look₅ noSkip)
      (keptOf look₅ noSkip) noSkip)) ↔ Conj.Holds ρ []) ∧
    RoundBreaks look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip Qx [] := by
  have hfold : Qx.map (foldConj look₅ (ownOf look₅ noSkip) (keptOf look₅ noSkip) noSkip) =
      [.eq x (.bv 5)] := by
    hits_simp [Qx, factsOf_x5, kept_x5]
  refine ⟨?_, look₅_sound, ?_, ?_, ρ₀, ?_⟩
  · intro f hf
    simp only [F₅, List.mem_singleton] at hf
    subst hf
    exact ⟨.eq x (.bv 5), by simp [Qx], by facts_simp⟩
  · intro c hc f hf
    simp only [Qx, List.mem_singleton] at hc
    subst hc
    facts_simp at hf; subst hf; rfl
  · intro h
    have := (h ρ₀).mpr (by simp [Conj.Holds])
    rw [hfold] at this
    exact absurd (this _ List.mem_cons_self) (by decide)
  · rw [lostR1]
    intro h
    have := h.mpr ⟨by simp, by simp [Conj.Holds]⟩ _ List.mem_cons_self
    revert this; decide

end SeaMTest.Boundary.FoldTopEqs
