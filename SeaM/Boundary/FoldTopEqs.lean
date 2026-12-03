-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.ModelTrail
import SeaM.Target.ConcatList

/-! # Folding the top-level facts of the query

sea-mlir v0.6.1 (cfe9cc3), `--vc-fold-top-eqs`, first step: `TopEqFolder::fold`
(`lib/VC/FoldTopEqs.cpp:460-508`), on by default where it applies, run on the
query before the solver boundary. The query is a conjunction (`conjuncts`,
`:27-44`). Its conjuncts that fix a term to a constant are facts of every model
(`factsOf`, `:399-432`): `T = c` with `c` a numeral on either side, the parts of
a concatenation `concat(a, b) = c` (`a = hi(c)`, `b = lo(c)`, recursively,
`splitConcat`, `:367-397`), and a Boolean constant `b` or `not b`. Every other
occurrence of a fact's key becomes its value (`substMap`, `:52-92`); the
defining conjunct stays, rebuilt with its own key kept (`keep`, `:438-458`), so
`T = c` never becomes `c = c`. The query is then simplified again and the
concat-ite hoist applied (`hoistConcatItes`, `:202-233`); the rounds repeat
until the query stops changing, or for 64 rounds. The line numbers above, and
those of `TrailRun` and the lemmas before it, are at cfe9cc3; since sea-mlir
a8ea692 (`fold` at `:509-580` there) the fold also adds back, after the last
round, the facts a round substituted where no conjunct stated them (`LostRun`).

The substitution removes facts: a key whose defining conjunct a later
re-simplification rewrote is substituted with no conjunct left that states its
value. The facts registered by the rounds form a trail, as the eliminations of
the second step do (`SeaM.Boundary.ElimInv`), and the query is equivalent to the
trail conjoined with the result. This module proves it over `Target` conjuncts:

* `eval_replace` and `eval_keep`: substituting facts that hold keeps the value
  of a term.
* `factsOn own skip c`: the facts of conjunct `c` on the positions `keep`
  protects, for the keys `own` the conjunct owns; `factsOf` takes every
  position, as the C++ registration does. `factsOn_sound`: the facts hold where
  the conjunct does.
* `TrailRun Q₀ T Q`: a run of rounds from `Q₀` to `Q` that produced the trail
  `T`, the facts each round registered (`roundMaps`). `TrailRun.iff`: **for
  every environment, `Q₀` holds iff `trailConj T ++ Q` holds**.
  `TrailRun.sat_iff`: equisatisfiable. `TrailRun.imp`: every model of `Q₀` is a
  model of `Q` alone, so an unsat answer for `Q` is one for `Q₀`.
  `TrailRun.iff_of_stated`: `Q` alone is equivalent to `Q₀` when it still
  states every trail fact; `TrailRun.iff_of_kept`: a part of the trail
  suffices when `Q` states the rest.
* `LostRun Q₀ T L Q` (`TopEqFolder::fold` at sea-mlir a8ea692): a run whose rounds
  decide ownership each round (`ownOf`, `keptOf`) and record the facts they
  lose, those substituted where no conjunct owns the key (`lostOf`).
  `round_of_lost`: a round's result with its lost facts implies its query.
  `LostRun.iff`: **for every environment, `Q₀` holds iff `lostConj L ++ Q`
  holds**; `LostRun.iff_readd`: the same with the lost facts that `Q` states
  left out, the fold's result after the fix; `LostRun.sat_iff_readd`.
* `hoist_eval`: the concat-ite hoist is an equation.

`Q` alone can be weaker than `Q₀`: `SeaMTest.Boundary.FoldTopEqs.sat_without_trail`
folds the unsatisfiable `x * x = 5` over 8 bits into a satisfiable query. Since
sea-mlir a8ea692 the fold adds back the facts lost on the way, and its result is then
equivalent to `Q₀` (`LostRun.iff_readd`; on that query,
`SeaMTest.Boundary.FoldTopEqs.readded_unsat`). Line numbers cited for `LostRun`
and its lemmas are those of `lib/VC/FoldTopEqs.cpp` at a8ea692.

The skip predicate (`mentionsObject`, counted `skipped-base`) is a parameter:
every theorem holds for any skip, no skip included. The C++ skips terms that
mention an object so that the premise rules keep the objects they read; the
value of the query does not need it.

The re-simplification fires SeaM rules, each covered by its own theorem; a
premise rule's theorem gives the same models only under its premise, so the
re-simplification step is exact only where those premises hold. Open: whether a
value fact substituted here can enable a premise-rule firing whose premise the
program does not give; `--seam-check` reports the trail context `fold-top-eqs`
as unexpressible, so no oracle checks such firings.

Not modelled: the flattening and deduplication of `conjuncts` and
`boolop::land` (the query is a list); hash-consed node identity (the lookup is
any function that returns facts of the map); the n-ary concatenation (binary
here; the nested concatenations are keys the C++ does not have). The reading of
n-ary nodes (concat, bvadd, bvand) as nested binary ones is not injective
(`concat(a, b, c)` and `concat(a, concat(b, c))` read alike), so taking the C++
as an instance needs the reading injective on the nodes that occur, which the
hash-consing and boundary-target-reading assumptions cover. Also not modelled: a
part of unknown width (`skipped-untyped`; `Target` terms carry their width);
which keys a conjunct owns and which conjuncts are kept (round arguments of
`TrailRun`; a `LostRun` round constrains them as the C++ decides them); the
order and the repetitions of the lost facts (the C++ records a key once); the
re-simplification (a query with the same models); the hoist's traversal and its
`numeral` mode (the equation holds for any part); `image` (at cfe9cc3 and at
a8ea692 sea-vc uses the round maps for origins only). -/
namespace SeaM.Boundary.FoldTop

open SeaM

variable {n : Nat}

/-! ## Children -/

/-- `t` with each child `u` replaced by `f u`; `f` receives the proof that `u`
is smaller than `t`, so that a recursion through it terminates. A leaf is
returned as it is. -/
def _root_.SeaM.Target.mapKids : {s : Ty} → (t : Target n s) →
    (f : {s' : Ty} → (u : Target n s') → sizeOf u < sizeOf t → Target n s') → Target n s
  | _, .var s x, _ => .var s x
  | _, .bool b, _ => .bool b
  | _, .bv v, _ => .bv v
  | _, .ite c t e, f =>
    .ite (f c (by simp <;> omega)) (f t (by simp <;> omega)) (f e (by simp <;> omega))
  | _, .eq a b, f => .eq (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .ne a b, f => .ne (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .boolNe a b, f => .boolNe (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .boolNot a, f => .boolNot (f a (by simp <;> omega))
  | _, .boolAnd a b, f => .boolAnd (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .boolOr a b, f => .boolOr (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .boolImpl a b, f => .boolImpl (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .boolEq a b, f => .boolEq (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .ult a b, f => .ult (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .add a b, f => .add (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .sub a b, f => .sub (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .mul a b, f => .mul (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .bvAnd a b, f => .bvAnd (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .bvOr a b, f => .bvOr (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .bvXor a b, f => .bvXor (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .udiv a b, f => .udiv (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .sdiv a b, f => .sdiv (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .urem a b, f => .urem (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .srem a b, f => .srem (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .shl a b, f => .shl (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .lshr a b, f => .lshr (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .ashr a b, f => .ashr (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .sext k v, f => .sext k (f v (by simp <;> omega))
  | _, .zext k v, f => .zext k (f v (by simp <;> omega))
  | _, .ule a b, f => .ule (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .ugt a b, f => .ugt (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .uge a b, f => .uge (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .slt a b, f => .slt (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .sle a b, f => .sle (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .sgt a b, f => .sgt (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .sge a b, f => .sge (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .umulNoOverflow a b, f => .umulNoOverflow (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .smulNoOverflow a b, f => .smulNoOverflow (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .smulNoUnderflow a b, f =>
    .smulNoUnderflow (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .extract s l v, f => .extract s l (f v (by simp <;> omega))
  | _, .concat a b, f => .concat (f a (by simp <;> omega)) (f b (by simp <;> omega))
  | _, .cast h v, f => .cast h (f v (by simp <;> omega))
  | _, .constMem v, f => .constMem (f v (by simp <;> omega))
  | _, .select m a, f => .select (f m (by simp <;> omega)) (f a (by simp <;> omega))
  | _, .store m a v, f =>
    .store (f m (by simp <;> omega)) (f a (by simp <;> omega)) (f v (by simp <;> omega))

/-- Evaluation is compositional: replacing every child by a term of the same
value keeps the value. -/
theorem _root_.SeaM.Target.eval_mapKids (ρ : Env n) {s : Ty} (t : Target n s)
    (f : {s' : Ty} → (u : Target n s') → sizeOf u < sizeOf t → Target n s')
    (hf : ∀ {s' : Ty} (u : Target n s') (h : sizeOf u < sizeOf t), (f u h).eval ρ = u.eval ρ) :
    (t.mapKids f).eval ρ = t.eval ρ := by
  cases t <;> simp [Target.mapKids, Target.eval, hf]

/-! ## Facts, lookup, substitution -/

/-- A predicate on terms of every sort: the keys a conjunct owns, the terms the
C++ skips for mentioning an object. -/
abbrev TermPred (n : Nat) := (s : Ty) → Target n s → Bool

/-- A fact: `key` has the value of `val`. -/
structure Fact (n : Nat) where
  s : Ty
  key : Target n s
  val : Target n s

/-- The fact holds in `ρ`. -/
def Fact.Holds (ρ : Env n) (f : Fact n) : Prop := f.key.eval ρ = f.val.eval ρ

/-- The fact map's lookup (`facts.find`, node identity). -/
abbrev Look (n : Nat) := (s : Ty) → Target n s → Option (Target n s)

/-- The lookup returns only the facts of `F`. -/
def Look.Sound (F : List (Fact n)) (look : Look n) : Prop :=
  ∀ (s : Ty) (k v : Target n s), look s k = some v → (⟨s, k, v⟩ : Fact n) ∈ F

/-- A literal (a numeral or `true`/`false`). -/
def _root_.SeaM.Target.isLit : {s : Ty} → Target n s → Bool
  | _, .bool _ => true
  | _, .bv _ => true
  | _, _ => false

/-- An equation (the root of a defining conjunct). -/
def _root_.SeaM.Target.isEq : {s : Ty} → Target n s → Bool
  | _, .eq _ _ => true
  | _, .boolEq _ _ => true
  | _, _ => false

/-- A concatenation. -/
def _root_.SeaM.Target.isConcat : {s : Ty} → Target n s → Bool
  | _, .concat _ _ => true
  | _, _ => false

/-- `substMap` (`lib/VC/FoldTopEqs.cpp:52-92` at cfe9cc3): top-down, a term the
lookup finds is replaced by its value, else its children are. The lookup is not
consulted at a literal: no fact has a literal key (`factsOf`). -/
def replace (look : Look n) {s : Ty} (t : Target n s) : Target n s :=
  if t.isLit then t else
  match look s t with
  | some v => v
  | none => t.mapKids fun u _ => replace look u
termination_by sizeOf t
decreasing_by assumption

/-- The positions `keep` rebuilds instead of replacing
(`lib/VC/FoldTopEqs.cpp:446-447` at cfe9cc3): the conjunct itself, a key the
conjunct owns, and a concatenation on the defining path that the C++ skips. -/
def protects (own skip : TermPred n) (root path : Bool) {s : Ty} (t : Target n s) : Bool :=
  root || own s t || (path && t.isConcat && skip s t)

/-- `TopEqFolder::keep` (`lib/VC/FoldTopEqs.cpp:438-458` at cfe9cc3): a
protected position is rebuilt from its children, any other is substituted. The
operands of the root equation and the parts of a concatenation on the defining
path are on the path (`path`). -/
def keep (look : Look n) (own skip : TermPred n) (root path : Bool) {s : Ty} (t : Target n s) :
    Target n s :=
  if protects own skip root path t then
    t.mapKids fun u _ => keep look own skip false ((root && t.isEq) || (path && t.isConcat)) u
  else replace look t
termination_by sizeOf t
decreasing_by assumption

theorem replace_lit (look : Look n) {s : Ty} (t : Target n s) (h : t.isLit = true) :
    replace look t = t := by
  rw [replace]; simp [h]

theorem keep_lit (look : Look n) (own skip : TermPred n) (root path : Bool) {s : Ty}
    (t : Target n s) (h : t.isLit = true) : keep look own skip root path t = t := by
  rw [keep]
  split
  · cases t <;> simp_all [Target.isLit, Target.mapKids]
  · exact replace_lit look t h

theorem keep_of_protects {look : Look n} {own skip : TermPred n} {root path : Bool} {s : Ty}
    {t : Target n s} (h : protects own skip root path t = true) :
    keep look own skip root path t =
      t.mapKids fun u _ =>
        keep look own skip false ((root && t.isEq) || (path && t.isConcat)) u := by
  rw [keep]; simp [h]

theorem keep_of_not_protects {look : Look n} {own skip : TermPred n} {root path : Bool} {s : Ty}
    {t : Target n s} (h : protects own skip root path t = false) :
    keep look own skip root path t = replace look t := by
  rw [keep]; simp [h]

theorem replace_of_look {look : Look n} {s : Ty} {t v : Target n s} (hl : t.isLit = false)
    (h : look s t = some v) : replace look t = v := by
  rw [replace]; simp [hl, h]

theorem replace_of_not_look {look : Look n} {s : Ty} {t : Target n s} (hl : t.isLit = false)
    (h : look s t = none) : replace look t = t.mapKids fun u _ => replace look u := by
  rw [replace]; simp [hl, h]

theorem replace_of_not_lit (look : Look n) {s : Ty} {t : Target n s} (hl : t.isLit = false) :
    replace look t = match look s t with
      | some v => v
      | none => t.mapKids fun u _ => replace look u := by
  rw [replace]; simp [hl]

/-- **The substitution lemma**: where the facts no larger than `t` hold,
substituting them keeps the value of `t`. -/
theorem eval_replace {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (ρ : Env n) {s : Ty} (t : Target n s)
    (hF : ∀ g ∈ F, sizeOf g.key ≤ sizeOf t → g.Holds ρ) :
    (replace look t).eval ρ = t.eval ρ := by
  cases hl : t.isLit
  · cases hk : look s t with
    | some v =>
      rw [replace_of_look hl hk]
      exact (hF _ (hlook s t v hk) (Nat.le_refl _)).symm
    | none =>
      rw [replace_of_not_look hl hk]
      apply Target.eval_mapKids
      intro s' u hu
      exact eval_replace hlook ρ u fun g hg hle => hF g hg (by omega)
  · rw [replace_lit look t hl]
termination_by sizeOf t

/-- `keep` at a protected position needs only the facts strictly smaller than
`t`: its own key is not substituted. -/
theorem eval_keep_lt {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) (root path : Bool) {s : Ty} (t : Target n s)
    (hp : protects own skip root path t = true)
    (hF : ∀ g ∈ F, sizeOf g.key < sizeOf t → g.Holds ρ) :
    (keep look own skip root path t).eval ρ = t.eval ρ := by
  rw [keep_of_protects hp]
  apply Target.eval_mapKids
  intro s' u hu
  cases hq : protects own skip false ((root && t.isEq) || (path && t.isConcat)) u
  · rw [keep_of_not_protects hq]
    exact eval_replace hlook ρ u fun g hg hle => hF g hg (by omega)
  · exact eval_keep_lt hlook own skip ρ _ _ u hq fun g hg hlt => hF g hg (by omega)
termination_by sizeOf t

/-- `keep` keeps the value of `t` where the facts no larger than `t` hold. -/
theorem eval_keep {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) (root path : Bool) {s : Ty} (t : Target n s)
    (hF : ∀ g ∈ F, sizeOf g.key ≤ sizeOf t → g.Holds ρ) :
    (keep look own skip root path t).eval ρ = t.eval ρ := by
  cases hp : protects own skip root path t
  · rw [keep_of_not_protects hp]; exact eval_replace hlook ρ t hF
  · exact eval_keep_lt hlook own skip ρ root path t hp fun g hg hlt => hF g hg (Nat.le_of_lt hlt)

/-! ## The facts of a conjunct -/

/-- The fact `t = v` if `t` is owned and not skipped. -/
def selfFact (own skip : TermPred n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w) :
    List (Fact n) :=
  if own _ t && !skip _ t then [⟨.bv w, t, .bv v⟩] else []

/-- `splitConcat` (`lib/VC/FoldTopEqs.cpp:367-397` at cfe9cc3) on the positions
`keep` protects: `t = v` itself, and for a protected concatenation the facts of
its parts, `a = hi(v)` and `b = lo(v)`. A numeral part gives no fact
(`:387-388`); a skipped part gives none but its own parts do (`:390-395`). -/
def partFacts (own skip : TermPred n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w) :
    List (Fact n) :=
  match w, t, v with
  | _, .bv _, _ => []
  | _, .concat (hi := hi) (lo := lo) a b, v =>
    selfFact own skip (.concat a b) v ++
      (if own _ (.concat a b) || skip _ (.concat a b) then
        partFacts own skip a (v.extractLsb' lo hi) ++ partFacts own skip b (v.extractLsb' 0 lo)
      else [])
  | _, t, v => selfFact own skip t v

theorem partFacts_lit (own skip : TermPred n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w)
    (hl : t.isLit = true) : partFacts own skip t v = [] := by
  cases t <;> simp_all [Target.isLit, partFacts]

theorem partFacts_concat (own skip : TermPred n) {hi lo : Nat} (a : Target n (.bv hi))
    (b : Target n (.bv lo)) (v : BitVec (hi + lo)) :
    partFacts own skip (.concat a b) v =
      selfFact own skip (.concat a b) v ++
        (if own _ (.concat a b) || skip _ (.concat a b) then
          partFacts own skip a (v.extractLsb' lo hi) ++ partFacts own skip b (v.extractLsb' 0 lo)
        else []) := by
  simp only [partFacts]

theorem partFacts_other (own skip : TermPred n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w)
    (hl : t.isLit = false) (hc : t.isConcat = false) :
    partFacts own skip t v = selfFact own skip t v := by
  cases t <;> first
    | (rw [partFacts.eq_def]; done)
    | (simp [Target.isConcat, Target.isLit] at hc hl)

/-- `bvand(x, m) = c` with a numeral operand fixes some bits of `x` only
(`skipped-masked`, `lib/VC/FoldTopEqs.cpp:406-412` at cfe9cc3). -/
def masked : {w : Nat} → Target n (.bv w) → Bool
  | _, .bvAnd a b => (numeral? a).isSome || (numeral? b).isSome
  | _, _ => false

/-- The facts of the defining term `t = v`: none if masked. -/
def topFacts (own skip : TermPred n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w) :
    List (Fact n) :=
  if masked t then [] else partFacts own skip t v

/-- `factsOf` (`lib/VC/FoldTopEqs.cpp:399-432` at cfe9cc3), on the positions
`keep` protects for the owned keys `own`: `T = c` with `c` a numeral on either
side and `T` not one (`term`), the parts of a concatenation (`split`), a Boolean
constant `b` as the conjunct (`b := true`, owned or not: `keep` always protects
the conjunct itself) or `not b` (`b := false`, if `b` is owned). -/
def factsOn (own skip : TermPred n) : Target n .bool → List (Fact n)
  | .eq a b =>
    match numeral? a, numeral? b with
    | none, some v => topFacts own skip a v
    | some v, none => topFacts own skip b v
    | _, _ => []
  | .boolNot (.var _ x) =>
    if own .bool (.var .bool x) then [⟨.bool, .var .bool x, .bool false⟩] else []
  | .var _ x => [⟨.bool, .var .bool x, .bool true⟩]
  | _ => []

/-- The facts the C++ registers for a conjunct (`factsOf`): every position is
taken. -/
def factsOf (skip : TermPred n) (c : Target n .bool) : List (Fact n) :=
  factsOn (fun _ _ => true) skip c

theorem numeral?_lit {w : Nat} {t : Target n (.bv w)} {v : BitVec w} (h : numeral? t = some v) :
    t = .bv v := by
  unfold numeral? at h
  split at h
  · cases h; rfl
  · cases h

theorem selfFact_recover {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w)
    (ht : (keep look own skip false true t).eval ρ = v) :
    ∀ f ∈ selfFact own skip t v, (∀ g ∈ F, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ := by
  intro f hf hsmall
  unfold selfFact at hf
  split at hf
  · rename_i ho
    simp only [List.mem_singleton] at hf
    subst hf
    have hp : protects own skip false true t = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho; simp [protects, ho.1]
    show t.eval ρ = v
    rw [← eval_keep_lt hlook own skip ρ false true t hp hsmall, ht]
  · cases hf

theorem partFacts_recover_aux {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) :
    ∀ (N : Nat) {w : Nat} (t : Target n (.bv w)) (v : BitVec w), sizeOf t < N →
    (keep look own skip false true t).eval ρ = v →
    ∀ f ∈ partFacts own skip t v, (∀ g ∈ F, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ
  | 0, _, _, _, hN, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, _, t, v, hN, ht => by
    cases t with
    | bv _ => intro f hf; simp [partFacts] at hf
    | concat a b =>
      intro f hf hsmall
      simp only [partFacts] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact selfFact_recover hlook own skip ρ _ v ht f hf hsmall
      · split at hf
        · rename_i hprot
          have hp : protects own skip false true (Target.concat a b) = true := by
            simp only [Bool.or_eq_true] at hprot
            rcases hprot with h | h <;> simp [protects, h, Target.isConcat]
          rw [keep_of_protects hp] at ht
          simp only [Target.mapKids, Target.eval, Bool.false_and, Bool.true_and, Target.isConcat,
            Bool.false_or, append_eq_iff] at ht
          simp only [Target.concat.sizeOf_spec] at hN
          rcases List.mem_append.mp hf with hf | hf
          · exact partFacts_recover_aux hlook own skip ρ N a _ (by omega) ht.1 f hf hsmall
          · exact partFacts_recover_aux hlook own skip ρ N b _ (by omega) ht.2 f hf hsmall
        · cases hf
    | _ => rw [partFacts.eq_def]; exact selfFact_recover hlook own skip ρ _ v ht

/-- **A fact is read back from its rebuilt conjunct.** If the term `keep`
rebuilt for `t = v` has the value `v`, each fact on a protected position holds
once the facts with smaller keys do: on the path from the equation to the key
nothing was substituted, and inside the key only smaller keys were. -/
theorem partFacts_recover {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w)
    (ht : (keep look own skip false true t).eval ρ = v) :
    ∀ f ∈ partFacts own skip t v, (∀ g ∈ F, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ :=
  partFacts_recover_aux hlook own skip ρ _ t v (Nat.lt_succ_self _) ht

theorem topFacts_recover {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) {w : Nat} (t : Target n (.bv w)) (v : BitVec w)
    (ht : (keep look own skip false true t).eval ρ = v) :
    ∀ f ∈ topFacts own skip t v, (∀ g ∈ F, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ := by
  unfold topFacts
  split
  · intro f hf; cases hf
  · exact partFacts_recover hlook own skip ρ t v ht

/-- **The facts of a kept conjunct are read back from it**: if the conjunct
`keep` rebuilt holds, each of its facts holds once the facts with smaller keys
do. -/
theorem factsOn_recover {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own skip : TermPred n) (ρ : Env n) (c : Target n .bool)
    (hc : (keep look own skip true false c).eval ρ = true) :
    ∀ f ∈ factsOn own skip c, (∀ g ∈ F, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ := by
  have hroot : protects own skip true false c = true := by simp [protects]
  rw [keep_of_protects hroot] at hc
  unfold factsOn
  split
  · rename_i w a b
    simp only [Target.mapKids, Target.eval, Target.isEq, Bool.true_and, Bool.false_and,
      Bool.or_false, beq_iff_eq] at hc
    split
    · rename_i v _ hb
      rw [numeral?_lit hb, keep_lit look own skip false true (.bv v) rfl] at hc
      exact topFacts_recover hlook own skip ρ a _ hc
    · rename_i v ha _
      rw [numeral?_lit ha, keep_lit look own skip false true (.bv v) rfl] at hc
      exact topFacts_recover hlook own skip ρ b _ hc.symm
    · intro f hf; cases hf
  · rename_i x
    split
    · rename_i ho
      intro f hf _
      simp only [List.mem_singleton] at hf
      subst hf
      have hp : protects own skip false false (Target.var .bool x) = true := by
        simp [protects, ho]
      simp only [Target.mapKids, Target.eval, Target.isEq, Bool.true_and, Bool.false_and,
        Bool.or_false, keep_of_protects hp, Bool.not_eq_true'] at hc
      show _ = false
      exact hc
    · intro f hf; cases hf
  · rename_i x
    intro f hf _
    simp only [List.mem_singleton] at hf
    subst hf
    exact hc
  · intro f hf; cases hf

/-- With no lookup, `keep` changes no value. -/
theorem eval_keep_none (own skip : TermPred n) (ρ : Env n) (root path : Bool) {s : Ty}
    (t : Target n s) : (keep (fun _ _ => none) own skip root path t).eval ρ = t.eval ρ :=
  eval_keep (F := []) (fun _ _ _ h => by cases h) own skip ρ root path t (by simp)

/-- **The facts hold where their conjunct does.** -/
theorem factsOn_sound (own skip : TermPred n) (ρ : Env n) (c : Target n .bool)
    (hc : c.eval ρ = true) : ∀ f ∈ factsOn own skip c, f.Holds ρ := by
  intro f hf
  have hc' : (keep (fun _ _ => none) own skip true false c).eval ρ = true := by
    rw [eval_keep_none]; exact hc
  exact factsOn_recover (F := []) (fun _ _ _ h => by cases h) own skip ρ c hc' f hf (by simp)

/-! ## One round -/

/-- A conjunct after the substitution (`lib/VC/FoldTopEqs.cpp:492-495` at
cfe9cc3): a conjunct that owns keys (`kept`) is rebuilt by `keep` with its
owned keys `own c`, any other is substituted. -/
def foldConj (look : Look n) (own : Target n .bool → TermPred n) (kept : Target n .bool → Bool)
    (skip : TermPred n) (c : Target n .bool) : Target n .bool :=
  if kept c then keep look (own c) skip true false c else replace look c

/-- Where the facts hold, a conjunct and its substituted form have one value. -/
theorem eval_foldConj {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own : Target n .bool → TermPred n) (kept : Target n .bool → Bool) (skip : TermPred n)
    (ρ : Env n) (hF : ∀ g ∈ F, g.Holds ρ) (c : Target n .bool) :
    (foldConj look own kept skip c).eval ρ = c.eval ρ := by
  unfold foldConj
  split
  · exact eval_keep hlook _ skip ρ true false c fun g hg _ => hF g hg
  · exact eval_replace hlook ρ c fun g hg _ => hF g hg

/-- **In the models of the facts, the round changes nothing.** -/
theorem round_iff_of_facts {F : List (Fact n)} {look : Look n} (hlook : Look.Sound F look)
    (own : Target n .bool → TermPred n) (kept : Target n .bool → Bool) (skip : TermPred n)
    (Q : List (Target n .bool)) (ρ : Env n) (hF : ∀ g ∈ F, g.Holds ρ) :
    Conj.Holds ρ Q ↔ Conj.Holds ρ (Q.map (foldConj look own kept skip)) := by
  simp only [Conj.Holds, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    eval_foldConj hlook own kept skip ρ hF]

/-! ## The trail -/

/-- A fact as a conjunct: `key = val` (bit-vector or Boolean equality). A
memory fact does not occur (`factsOn_not_memory`); it reads as `true`. -/
def Fact.conj (f : Fact n) : Target n .bool :=
  match f with
  | ⟨.bv _, k, v⟩ => .eq k v
  | ⟨.bool, k, v⟩ => .boolEq k v
  | ⟨.memory, _, _⟩ => .bool true

theorem Fact.conj_iff (ρ : Env n) (f : Fact n) (h : f.s ≠ .memory) :
    f.conj.eval ρ = true ↔ f.Holds ρ := by
  rcases f with ⟨s, k, v⟩
  cases s with
  | bv w => simp [Fact.conj, Fact.Holds, Target.eval]
  | bool => simp [Fact.conj, Fact.Holds, Target.eval]
  | memory => exact absurd rfl h

theorem selfFact_not_memory (own skip : TermPred n) {w : Nat} (t : Target n (.bv w))
    (v : BitVec w) : ∀ f ∈ selfFact own skip t v, f.s ≠ .memory := by
  intro f hf
  unfold selfFact at hf
  split at hf
  · simp only [List.mem_singleton] at hf; subst hf; simp
  · cases hf

theorem partFacts_not_memory_aux (own skip : TermPred n) :
    ∀ (N : Nat) {w : Nat} (t : Target n (.bv w)) (v : BitVec w), sizeOf t < N →
      ∀ f ∈ partFacts own skip t v, f.s ≠ .memory
  | 0, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, _, t, v, hN => by
    cases t with
    | bv _ => intro f hf; simp [partFacts] at hf
    | concat a b =>
      intro f hf
      simp only [partFacts] at hf
      simp only [Target.concat.sizeOf_spec] at hN
      rcases List.mem_append.mp hf with hf | hf
      · exact selfFact_not_memory own skip _ v f hf
      · split at hf
        · rcases List.mem_append.mp hf with hf | hf
          · exact partFacts_not_memory_aux own skip N a _ (by omega) f hf
          · exact partFacts_not_memory_aux own skip N b _ (by omega) f hf
        · cases hf
    | _ => rw [partFacts.eq_def]; exact selfFact_not_memory own skip _ v

/-- No fact has the memory sort. -/
theorem factsOn_not_memory (own skip : TermPred n) (c : Target n .bool) :
    ∀ f ∈ factsOn own skip c, f.s ≠ .memory := by
  have htop : ∀ {w : Nat} (t : Target n (.bv w)) (v : BitVec w),
      ∀ f ∈ topFacts own skip t v, f.s ≠ .memory := by
    intro w t v f hf
    unfold topFacts at hf
    split at hf
    · cases hf
    · exact partFacts_not_memory_aux own skip _ t v (Nat.lt_succ_self _) f hf
  unfold factsOn
  split
  · split
    · exact htop _ _
    · exact htop _ _
    · intro f hf; cases hf
  · split
    · intro f hf; simp only [List.mem_singleton] at hf; subst hf; simp
    · intro f hf; cases hf
  · intro f hf; simp only [List.mem_singleton] at hf; subst hf; simp
  · intro f hf; cases hf

/-- The trail (`roundMaps`, `lib/VC/FoldTopEqs.cpp:500-505` at cfe9cc3): the
facts each round registered, in order. The C++ keeps each round's accumulated
map; its entries are the facts of this round and the earlier ones. Later rounds
never rewrite it. -/
abbrev Trail (n : Nat) := List (List (Fact n))

/-- The trail as conjuncts. -/
def trailConj (T : Trail n) : List (Target n .bool) := T.flatten.map Fact.conj

/-- A run of the fold from `Q₀` to `Q` that produced the trail `T`. A round
registers the facts `Δ` of conjuncts of its query (`factsOf`, the new entries
of the map `facts`, `:476-487`), substitutes with the lookup of the whole map
(`T.flatten ++ Δ`), and is followed by the re-simplification and the concat-ite hoist,
given as a query `Q'` with the models of the substituted one (`hsimp`; the rewrite
rules' theorems, and `hoist_eval`). The fixpoint test and the 64-round bound
(`:461-465,500-501`) only decide where the run stops. A last round that changes
nothing pushes no map in the C++; its facts are facts of the result itself. -/
inductive TrailRun (Q₀ : List (Target n .bool)) : Trail n → List (Target n .bool) → Prop
  | start : TrailRun Q₀ [] Q₀
  | round {T : Trail n} {Δ : List (Fact n)} {Q Q' : List (Target n .bool)} {look : Look n}
      {own : Target n .bool → TermPred n} {kept : Target n .bool → Bool} {skip : TermPred n} :
      TrailRun Q₀ T Q → (∀ f ∈ Δ, ∃ c ∈ Q, f ∈ factsOf skip c) →
      Look.Sound (T.flatten ++ Δ) look →
      (∀ ρ : Env n, Conj.Holds ρ (Q.map (foldConj look own kept skip)) ↔ Conj.Holds ρ Q') →
      TrailRun Q₀ (T ++ [Δ]) Q'

theorem TrailRun.not_memory {Q₀ Q : List (Target n .bool)} {T : Trail n}
    (h : TrailRun Q₀ T Q) : ∀ f ∈ T.flatten, f.s ≠ .memory := by
  induction h with
  | start => simp
  | round _ hΔ _ _ ih =>
    intro f hf
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hf
    rcases hf with hf | hf
    · exact ih f hf
    · obtain ⟨c, _, hfc⟩ := hΔ f hf
      exact factsOn_not_memory _ _ c f hfc

theorem conj_trailConj_iff {Q₀ Q : List (Target n .bool)} {T : Trail n} (h : TrailRun Q₀ T Q)
    (ρ : Env n) (Q' : List (Target n .bool)) :
    Conj.Holds ρ (trailConj T ++ Q') ↔ (∀ f ∈ T.flatten, f.Holds ρ) ∧ Conj.Holds ρ Q' := by
  simp only [Conj.Holds, trailConj, List.mem_append, List.mem_map]
  constructor
  · intro hc
    exact ⟨fun f hf => (Fact.conj_iff ρ f (h.not_memory f hf)).mp (hc _ (Or.inl ⟨f, hf, rfl⟩)),
      fun c hc' => hc c (Or.inr hc')⟩
  · rintro ⟨hT, hQ⟩ c (⟨f, hf, rfl⟩ | hc)
    · exact (Fact.conj_iff ρ f (h.not_memory f hf)).mpr (hT f hf)
    · exact hQ c hc

/-- **The fold keeps the models with its trail**: for every environment, the
query holds iff the trail and the folded query hold. Every registered fact holds
where the query it was read from holds (`factsOn_sound`), and with the trail
present every substitution keeps the value (`eval_replace`, `eval_keep`). -/
theorem TrailRun.iff {Q₀ Q : List (Target n .bool)} {T : Trail n} (h : TrailRun Q₀ T Q)
    (ρ : Env n) : Conj.Holds ρ Q₀ ↔ Conj.Holds ρ (trailConj T ++ Q) := by
  rw [conj_trailConj_iff h ρ Q]
  induction h with
  | start => simp
  | @round T Δ Q Q' look own kept skip _ hΔ hlook hsimp ih =>
    rw [ih]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append]
    constructor
    · rintro ⟨hT, hQ⟩
      have hΔ' : ∀ f ∈ Δ, f.Holds ρ := by
        intro f hf
        obtain ⟨c, hc, hfc⟩ := hΔ f hf
        exact factsOn_sound _ _ ρ c (hQ c hc) f hfc
      have hall : ∀ f ∈ T.flatten ++ Δ, f.Holds ρ := by
        intro f hf; rcases List.mem_append.mp hf with hf | hf
        · exact hT f hf
        · exact hΔ' f hf
      refine ⟨fun f hf => hf.elim (hT f) (hΔ' f), (hsimp ρ).mp ?_⟩
      exact (round_iff_of_facts hlook own kept skip Q ρ hall).mp hQ
    · rintro ⟨hall, hQ'⟩
      have hall' : ∀ f ∈ T.flatten ++ Δ, f.Holds ρ := fun f hf => hall f (List.mem_append.mp hf)
      exact ⟨fun f hf => hall f (Or.inl hf),
        (round_iff_of_facts hlook own kept skip Q ρ hall').mpr ((hsimp ρ).mpr hQ')⟩

/-- **Equisatisfiable with the trail**: the query is satisfiable iff the trail
and the folded query are. -/
theorem TrailRun.sat_iff {Q₀ Q : List (Target n .bool)} {T : Trail n} (h : TrailRun Q₀ T Q) :
    (∃ ρ : Env n, Conj.Holds ρ Q₀) ↔ (∃ ρ : Env n, Conj.Holds ρ (trailConj T ++ Q)) :=
  ⟨fun ⟨ρ, hρ⟩ => ⟨ρ, (h.iff ρ).mp hρ⟩, fun ⟨ρ, hρ⟩ => ⟨ρ, (h.iff ρ).mpr hρ⟩⟩

/-- **Without the trail, models carry over**: every model of the query is a
model of the folded query alone, so an unsat answer for it is one for `Q₀`. -/
theorem TrailRun.imp {Q₀ Q : List (Target n .bool)} {T : Trail n} (h : TrailRun Q₀ T Q)
    (ρ : Env n) (h₀ : Conj.Holds ρ Q₀) : Conj.Holds ρ Q :=
  ((conj_trailConj_iff h ρ Q).mp ((h.iff ρ).mp h₀)).2

/-- **The folded query alone suffices** when it still states every trail fact:
each is a fact of one of its conjuncts. -/
theorem TrailRun.iff_of_stated {Q₀ Q : List (Target n .bool)} {T : Trail n}
    (h : TrailRun Q₀ T Q) (skip : TermPred n)
    (hst : ∀ f ∈ T.flatten, ∃ c ∈ Q, f ∈ factsOf skip c) (ρ : Env n) :
    Conj.Holds ρ Q₀ ↔ Conj.Holds ρ Q := by
  rw [h.iff ρ, conj_trailConj_iff h ρ Q]
  constructor
  · exact fun hc => hc.2
  · intro hQ
    refine ⟨fun f hf => ?_, hQ⟩
    obtain ⟨c, hc, hfc⟩ := hst f hf
    exact factsOn_sound _ _ ρ c (hQ c hc) f hfc

/-- **A part of the trail suffices** when the result still states the rest: for
a sub-list `K` of the trail such that every trail fact outside `K` is a fact of
a conjunct of `Q`, the query holds iff `K` and `Q` hold. -/
theorem TrailRun.iff_of_kept {Q₀ Q : List (Target n .bool)} {T : Trail n}
    (h : TrailRun Q₀ T Q) (skip : TermPred n) (K : List (Fact n))
    (hK : ∀ f ∈ K, f ∈ T.flatten)
    (hst : ∀ f ∈ T.flatten, f ∉ K → ∃ c ∈ Q, f ∈ factsOf skip c) (ρ : Env n) :
    Conj.Holds ρ Q₀ ↔ Conj.Holds ρ (trailConj [K] ++ Q) := by
  rw [h.iff ρ, conj_trailConj_iff h ρ Q]
  simp only [Conj.Holds, trailConj, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_map]
  constructor
  · rintro ⟨hT, hQ⟩ c (⟨f, hf, rfl⟩ | hc)
    · exact (Fact.conj_iff ρ f (h.not_memory f (hK f hf))).mpr (hT f (hK f hf))
    · exact hQ c hc
  · intro hc
    have hQ : ∀ c ∈ Q, c.eval ρ = true := fun c h' => hc c (Or.inr h')
    refine ⟨fun f hf => ?_, hQ⟩
    by_cases hfK : f ∈ K
    · exact (Fact.conj_iff ρ f (h.not_memory f hf)).mp (hc _ (Or.inl ⟨f, hfK, rfl⟩))
    · obtain ⟨c, hc', hfc⟩ := hst f hf hfK
      exact factsOn_sound _ _ ρ c (hQ c hc') f hfc

/-! ## The facts a round substitutes -/

/-- The children of `t`, those `mapKids` replaces, with their sorts. -/
def _root_.SeaM.Target.kids : {s : Ty} → Target n s → List (Σ s', Target n s')
  | _, .var _ _ => []
  | _, .bool _ => []
  | _, .bv _ => []
  | _, .ite c t e => [⟨_, c⟩, ⟨_, t⟩, ⟨_, e⟩]
  | _, .eq a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .ne a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolNe a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolNot a => [⟨_, a⟩]
  | _, .boolAnd a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolOr a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolImpl a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolEq a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .ult a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .add a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .sub a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .mul a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .bvAnd a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .bvOr a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .bvXor a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .udiv a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .sdiv a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .urem a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .srem a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .shl a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .lshr a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .ashr a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .sext _ v => [⟨_, v⟩]
  | _, .zext _ v => [⟨_, v⟩]
  | _, .ule a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .ugt a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .uge a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .slt a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .sle a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .sgt a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .sge a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .umulNoOverflow a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .smulNoOverflow a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .smulNoUnderflow a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .extract _ _ v => [⟨_, v⟩]
  | _, .concat a b => [⟨_, a⟩, ⟨_, b⟩]
  | _, .cast _ v => [⟨_, v⟩]
  | _, .constMem v => [⟨_, v⟩]
  | _, .select m a => [⟨_, m⟩, ⟨_, a⟩]
  | _, .store m a v => [⟨_, m⟩, ⟨_, a⟩, ⟨_, v⟩]

theorem _root_.SeaM.Target.sizeOf_kids {s : Ty} (t : Target n s) :
    ∀ p ∈ t.kids, sizeOf p.2 < sizeOf t := by
  intro p hp
  cases t <;> simp only [Target.kids, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;> simp <;> omega

/-- `eval_mapKids` with the hypothesis on the children only. -/
theorem _root_.SeaM.Target.eval_mapKids_of_kids (ρ : Env n) {s : Ty} (t : Target n s)
    (f : {s' : Ty} → (u : Target n s') → sizeOf u < sizeOf t → Target n s')
    (hf : ∀ {s' : Ty} (u : Target n s') (h : sizeOf u < sizeOf t), ⟨s', u⟩ ∈ t.kids →
      (f u h).eval ρ = u.eval ρ) :
    (t.mapKids f).eval ρ = t.eval ρ := by
  cases t <;> simp only [Target.mapKids, Target.eval] <;> (repeat rw [hf _ _ ?_]) <;>
    simp [Target.kids]

/-- The facts `replace` substitutes in `t`, each key with the value it got:
`substMap` reports each key it replaces (`onKey`, `lib/VC/FoldTopEqs.cpp:58-59,88-89`
at a8ea692). The C++ memoizes over the round and reports a key once; as a
list of facts the repetitions do not matter. -/
def replaceHits (look : Look n) {s : Ty} (t : Target n s) : List (Fact n) :=
  if t.isLit then [] else
  match look s t with
  | some v => [⟨s, t, v⟩]
  | none => t.kids.attach.flatMap fun p => replaceHits look p.1.2
termination_by sizeOf t
decreasing_by exact Target.sizeOf_kids t _ p.2

/-- The facts `keep` substitutes in `t`: none at a protected position, its
children's below it, `replaceHits` elsewhere (`keep` calls `subst` with the report
on, `lib/VC/FoldTopEqs.cpp:495-497` at a8ea692). -/
def keepHits (look : Look n) (own skip : TermPred n) (root path : Bool) {s : Ty}
    (t : Target n s) : List (Fact n) :=
  if protects own skip root path t then
    t.kids.attach.flatMap fun p =>
      keepHits look own skip false ((root && t.isEq) || (path && t.isConcat)) p.1.2
  else replaceHits look t
termination_by sizeOf t
decreasing_by exact Target.sizeOf_kids t _ p.2

theorem replaceHits_lit (look : Look n) {s : Ty} (t : Target n s) (h : t.isLit = true) :
    replaceHits look t = [] := by
  rw [replaceHits]; simp [h]

theorem replaceHits_of_look {look : Look n} {s : Ty} {t v : Target n s} (hl : t.isLit = false)
    (h : look s t = some v) : replaceHits look t = [⟨s, t, v⟩] := by
  rw [replaceHits]; simp [hl, h]

theorem replaceHits_of_not_look {look : Look n} {s : Ty} {t : Target n s} (hl : t.isLit = false)
    (h : look s t = none) :
    replaceHits look t = t.kids.attach.flatMap fun p => replaceHits look p.1.2 := by
  rw [replaceHits]; simp [hl, h]

theorem replaceHits_of_not_lit (look : Look n) {s : Ty} {t : Target n s} (hl : t.isLit = false) :
    replaceHits look t = match look s t with
      | some v => [⟨s, t, v⟩]
      | none => t.kids.attach.flatMap fun p => replaceHits look p.1.2 := by
  rw [replaceHits]; simp [hl]

theorem keepHits_of_protects {look : Look n} {own skip : TermPred n} {root path : Bool} {s : Ty}
    {t : Target n s} (h : protects own skip root path t = true) :
    keepHits look own skip root path t =
      t.kids.attach.flatMap fun p =>
        keepHits look own skip false ((root && t.isEq) || (path && t.isConcat)) p.1.2 := by
  rw [keepHits]; simp [h]

theorem keepHits_of_not_protects {look : Look n} {own skip : TermPred n} {root path : Bool}
    {s : Ty} {t : Target n s} (h : protects own skip root path t = false) :
    keepHits look own skip root path t = replaceHits look t := by
  rw [keepHits]; simp [h]

theorem replaceHits_kid {look : Look n} {s : Ty} {t : Target n s} (hl : t.isLit = false)
    (h : look s t = none) {s' : Ty} {u : Target n s'} (hu : ⟨s', u⟩ ∈ t.kids) {g : Fact n}
    (hg : g ∈ replaceHits look u) : g ∈ replaceHits look t := by
  rw [replaceHits_of_not_look hl h]
  exact List.mem_flatMap.mpr ⟨⟨⟨s', u⟩, hu⟩, List.mem_attach _ _, hg⟩

theorem keepHits_kid {look : Look n} {own skip : TermPred n} {root path : Bool} {s : Ty}
    {t : Target n s} (h : protects own skip root path t = true) {s' : Ty} {u : Target n s'}
    (hu : ⟨s', u⟩ ∈ t.kids) {g : Fact n}
    (hg : g ∈ keepHits look own skip false ((root && t.isEq) || (path && t.isConcat)) u) :
    g ∈ keepHits look own skip root path t := by
  rw [keepHits_of_protects h]
  exact List.mem_flatMap.mpr ⟨⟨⟨s', u⟩, hu⟩, List.mem_attach _ _, hg⟩

/-- A substituted fact is a fact of the lookup, its key no larger than `t`. -/
theorem replaceHits_look {look : Look n} {s : Ty} (t : Target n s) :
    ∀ g ∈ replaceHits look t, look g.s g.key = some g.val ∧ sizeOf g.key ≤ sizeOf t := by
  intro g hg
  cases hl : t.isLit
  · cases hk : look s t with
    | some v =>
      rw [replaceHits_of_look hl hk] at hg
      simp only [List.mem_singleton] at hg
      subst hg; exact ⟨hk, Nat.le_refl _⟩
    | none =>
      rw [replaceHits_of_not_look hl hk] at hg
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hg
      have ih := replaceHits_look p.1.2 g hp
      have := Target.sizeOf_kids t p.1 p.2
      exact ⟨ih.1, by omega⟩
  · rw [replaceHits_lit look t hl] at hg; cases hg
termination_by sizeOf t
decreasing_by exact Target.sizeOf_kids t _ p.2

/-- A fact `keep` substitutes is a fact of the lookup; its key is smaller than
`t`, or no larger if `t` is not protected. -/
theorem keepHits_look {look : Look n} (own skip : TermPred n) (root path : Bool) {s : Ty}
    (t : Target n s) :
    ∀ g ∈ keepHits look own skip root path t, look g.s g.key = some g.val ∧
      (sizeOf g.key < sizeOf t ∨ (protects own skip root path t = false ∧ sizeOf g.key ≤ sizeOf t)) := by
  intro g hg
  cases hp : protects own skip root path t
  · rw [keepHits_of_not_protects hp] at hg
    have := replaceHits_look t g hg
    exact ⟨this.1, Or.inr ⟨rfl, this.2⟩⟩
  · rw [keepHits_of_protects hp] at hg
    obtain ⟨p, _, hq⟩ := List.mem_flatMap.mp hg
    have ih := keepHits_look own skip _ _ p.1.2 g hq
    have := Target.sizeOf_kids t p.1 p.2
    refine ⟨ih.1, Or.inl ?_⟩
    rcases ih.2 with h | ⟨_, h⟩ <;> omega
termination_by sizeOf t
decreasing_by exact Target.sizeOf_kids t _ p.2

/-- Under a protected position, every substituted key is strictly smaller. -/
theorem keepHits_lt {look : Look n} {own skip : TermPred n} {root path : Bool} {s : Ty}
    {t : Target n s} (hp : protects own skip root path t = true) {g : Fact n}
    (hg : g ∈ keepHits look own skip root path t) : sizeOf g.key < sizeOf t := by
  rcases (keepHits_look own skip root path t g hg).2 with h | ⟨h, _⟩
  · exact h
  · rw [hp] at h; cases h

/-- Substituting keeps the value of `t` where the facts it substitutes hold. -/
theorem eval_replace_hits (look : Look n) (ρ : Env n) {s : Ty} (t : Target n s)
    (h : ∀ g ∈ replaceHits look t, g.Holds ρ) : (replace look t).eval ρ = t.eval ρ := by
  cases hl : t.isLit
  · cases hk : look s t with
    | some v =>
      rw [replace_of_look hl hk]
      exact (h ⟨s, t, v⟩ (by rw [replaceHits_of_look hl hk]; simp)).symm
    | none =>
      rw [replace_of_not_look hl hk]
      apply Target.eval_mapKids_of_kids
      intro s' u hu hmem
      exact eval_replace_hits look ρ u fun g hg => h g (replaceHits_kid hl hk hmem hg)
  · rw [replace_lit look t hl]
termination_by sizeOf t

/-- `keep` keeps the value of `t` where the facts it substitutes hold. -/
theorem eval_keep_hits (look : Look n) (own skip : TermPred n) (ρ : Env n) (root path : Bool)
    {s : Ty} (t : Target n s) (h : ∀ g ∈ keepHits look own skip root path t, g.Holds ρ) :
    (keep look own skip root path t).eval ρ = t.eval ρ := by
  cases hp : protects own skip root path t
  · rw [keep_of_not_protects hp]
    exact eval_replace_hits look ρ t fun g hg => h g (by rw [keepHits_of_not_protects hp]; exact hg)
  · rw [keep_of_protects hp]
    apply Target.eval_mapKids_of_kids
    intro s' u hu hmem
    exact eval_keep_hits look own skip ρ _ _ u fun g hg => h g (keepHits_kid hp hmem hg)
termination_by sizeOf t

/-! ## The facts an owner states -/

/-- A literal of a bit-vector sort is a numeral. -/
theorem _root_.SeaM.Target.bv_of_isLit {w : Nat} (t : Target n (.bv w)) (h : t.isLit = true) :
    ∃ x, t = .bv x := by
  cases t <;> simp_all [Target.isLit]

/-- An owned key that `keep` rebuilt on the defining path has the value the
conjunct gives it, once the facts substituted under it hold. -/
theorem selfFact_owned (look : Look n) (own skip : TermPred n) (ρ : Env n) {w : Nat}
    (t : Target n (.bv w)) (u : BitVec w) (ht : (keep look own skip false true t).eval ρ = u) :
    ∀ f ∈ selfFact (fun _ _ => true) skip t u, own f.s f.key = true →
      (∀ g ∈ keepHits look own skip false true t, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ := by
  intro f hf hown hsmall
  unfold selfFact at hf
  split at hf
  · simp only [List.mem_singleton] at hf
    subst hf
    have hp : protects own skip false true t = true := by simp [protects, hown]
    show t.eval ρ = u
    rw [← eval_keep_hits look own skip ρ false true t fun g hg => hsmall g hg (keepHits_lt hp hg), ht]
  · cases hf

/-- The facts on the defining path of `t = u`, as `factsOf` reads them (every
position): each one the conjunct owns holds where the rebuilt term has the value
`u` and the facts substituted under its key hold. A concatenation on the path
that `keep` did not protect is a key the conjunct states but does not own
(registered, complete), so the map holds it with another numeral, and the
rebuilt term has that numeral there: no model gives it the value `u`. -/
theorem partFacts_owned_aux (look : Look n) (own skip : TermPred n) (ρ : Env n)
    (hlit : ∀ s k v, look s k = some v → v.isLit = true) :
    ∀ (N : Nat) {w : Nat} (t : Target n (.bv w)) (u : BitVec w), sizeOf t < N →
    (∀ f ∈ partFacts (fun _ _ => true) skip t u, look f.s f.key = some f.val →
      own f.s f.key = true) →
    (∀ f ∈ partFacts (fun _ _ => true) skip t u, (look f.s f.key).isSome) →
    (keep look own skip false true t).eval ρ = u →
    ∀ f ∈ partFacts (fun _ _ => true) skip t u, own f.s f.key = true →
      (∀ g ∈ keepHits look own skip false true t, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ
  | 0, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, _, t, u, hN => by
    intro hcomp hreg ht f hf hown hsmall
    cases t with
    | bv _ => simp [partFacts] at hf
    | concat a b =>
      rw [partFacts_concat] at hf hcomp hreg
      simp only [Bool.true_or, ite_true] at hf hcomp hreg
      cases hp : protects own skip false true (Target.concat a b)
      · exfalso
        simp only [protects, Bool.false_or, Bool.true_and, Target.isConcat, Bool.or_eq_false_iff]
          at hp
        have hself : (⟨_, Target.concat a b, .bv u⟩ : Fact n) ∈
            selfFact (fun _ _ => true) skip (Target.concat a b) u := by simp [selfFact, hp.2]
        obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (hreg _ (List.mem_append_left _ hself))
        obtain ⟨x, rfl⟩ := Target.bv_of_isLit w' (hlit _ _ _ hw')
        have hp' : protects own skip false true (Target.concat a b) = false := by
          simp [protects, Target.isConcat, hp.1, hp.2]
        rw [keep_of_not_protects hp', replace_of_look rfl hw'] at ht
        simp only [Target.eval] at ht
        subst ht
        have := hcomp _ (List.mem_append_left _ hself) hw'
        simp only [hp.1] at this
        cases this
      · have ht' := ht
        rw [keep_of_protects hp] at ht'
        simp only [Target.mapKids, Target.eval, Bool.false_and, Bool.true_and, Target.isConcat,
          Bool.false_or, append_eq_iff] at ht'
        rcases List.mem_append.mp hf with hf | hf
        · exact selfFact_owned look own skip ρ (Target.concat a b) u ht f hf hown hsmall
        · simp only [Target.concat.sizeOf_spec] at hN
          rcases List.mem_append.mp hf with hf | hf
          · exact partFacts_owned_aux look own skip ρ hlit N a _ (by omega)
              (fun f h => hcomp f (List.mem_append_right _ (List.mem_append_left _ h)))
              (fun f h => hreg f (List.mem_append_right _ (List.mem_append_left _ h)))
              ht'.1 f hf hown
              (fun g hg hlt => hsmall g (keepHits_kid hp (by simp [Target.kids]) hg) hlt)
          · exact partFacts_owned_aux look own skip ρ hlit N b _ (by omega)
              (fun f h => hcomp f (List.mem_append_right _ (List.mem_append_right _ h)))
              (fun f h => hreg f (List.mem_append_right _ (List.mem_append_right _ h)))
              ht'.2 f hf hown
              (fun g hg hlt => hsmall g (keepHits_kid hp (by simp [Target.kids]) hg) hlt)
    | _ =>
      rw [partFacts_other _ _ _ _ rfl rfl] at hf
      exact selfFact_owned look own skip ρ _ u ht f hf hown hsmall

/-- **An owner states its facts**: where the conjunct `keep` rebuilt holds, every
fact of the conjunct (`factsOf`) whose key it owns holds once the facts
substituted under that key hold. Hypotheses: the conjunct owns every key it
states with the lookup's value (complete), and every fact of the conjunct is a
key of the lookup (registered). -/
theorem factsOf_owned (look : Look n) (own skip : TermPred n) (ρ : Env n) (c : Target n .bool)
    (hlit : ∀ s k v, look s k = some v → v.isLit = true)
    (hc : (keep look own skip true false c).eval ρ = true) :
    (∀ f ∈ factsOf skip c, look f.s f.key = some f.val → own f.s f.key = true) →
    (∀ f ∈ factsOf skip c, (look f.s f.key).isSome) →
    ∀ f ∈ factsOf skip c, own f.s f.key = true →
      (∀ g ∈ keepHits look own skip true false c, sizeOf g.key < sizeOf f.key → g.Holds ρ) →
      f.Holds ρ := by
  have hroot : protects own skip true false c = true := by simp [protects]
  have hkid : ∀ {s' : Ty} {u : Target n s'}, ⟨s', u⟩ ∈ c.kids → ∀ g,
      g ∈ keepHits look own skip false ((true && c.isEq) || (false && c.isConcat)) u →
      g ∈ keepHits look own skip true false c := fun hu g hg => keepHits_kid hroot hu hg
  rw [keep_of_protects hroot] at hc
  unfold factsOf factsOn
  split
  · rename_i w a b
    simp only [Target.mapKids, Target.eval, Target.isEq, Bool.true_and, Bool.false_and,
      Bool.or_false, beq_iff_eq] at hc
    have htop : ∀ (t : Target n (.bv w)) (v : BitVec w),
        (keep look own skip false true t).eval ρ = v → ⟨_, t⟩ ∈ (Target.eq a b).kids →
        (∀ f ∈ topFacts (fun _ _ => true) skip t v, look f.s f.key = some f.val →
          own f.s f.key = true) →
        (∀ f ∈ topFacts (fun _ _ => true) skip t v, (look f.s f.key).isSome) →
        ∀ f ∈ topFacts (fun _ _ => true) skip t v, own f.s f.key = true →
          (∀ g ∈ keepHits look own skip true false (Target.eq a b), sizeOf g.key < sizeOf f.key →
            g.Holds ρ) → f.Holds ρ := by
      intro t v ht hmem
      unfold topFacts
      split
      · intro _ _ f hf; cases hf
      · intro hcomp hreg f hf hown hsmall
        exact partFacts_owned_aux look own skip ρ hlit _ t v (Nat.lt_succ_self _) hcomp hreg ht f
          hf hown fun g hg hlt => hsmall g (hkid hmem g hg) hlt
    split
    · rename_i v _ hb
      rw [numeral?_lit hb, keep_lit look own skip false true (.bv v) rfl] at hc
      exact htop a _ hc (by simp [Target.kids])
    · rename_i v ha _
      rw [numeral?_lit ha, keep_lit look own skip false true (.bv v) rfl] at hc
      exact htop b _ hc.symm (by simp [Target.kids])
    · intro _ _ f hf; cases hf
  · rename_i x
    intro _ _ f hf hown _
    simp only [ite_true, List.mem_singleton] at hf
    subst hf
    have hp : protects own skip false false (Target.var .bool x) = true := by
      simp [protects, hown]
    simp only [Target.mapKids, Target.eval, Target.isEq, Bool.true_and, Bool.false_and,
      Bool.or_false, keep_of_protects hp, Bool.not_eq_true'] at hc
    show _ = false
    exact hc
  · rename_i x
    intro _ _ f hf _ _
    simp only [List.mem_singleton] at hf
    subst hf
    exact hc
  · intro _ _ f hf; cases hf

/-! ## The lost facts -/

/-- The facts `foldConj` substitutes in `c`. -/
def foldHits (look : Look n) (own : Target n .bool → TermPred n) (kept : Target n .bool → Bool)
    (skip : TermPred n) (c : Target n .bool) : List (Fact n) :=
  if kept c then keepHits look (own c) skip true false c else replaceHits look c

/-- The facts a round loses (`roundLost`, `lib/VC/FoldTopEqs.cpp:443-452` at
a8ea692): the facts it substitutes whose key no conjunct of the round owns
(`owned`, `:522,536-539`). -/
def lostOf (look : Look n) (own : Target n .bool → TermPred n) (kept : Target n .bool → Bool)
    (skip : TermPred n) (Q : List (Target n .bool)) : List (Fact n) :=
  (Q.flatMap (foldHits look own kept skip)).filter fun f => !Q.any fun c => own c f.s f.key

/-- Where the facts it substitutes hold, a conjunct and its substituted form have
one value. -/
theorem eval_foldConj_hits (look : Look n) (own : Target n .bool → TermPred n)
    (kept : Target n .bool → Bool) (skip : TermPred n) (ρ : Env n) (c : Target n .bool)
    (h : ∀ g ∈ foldHits look own kept skip c, g.Holds ρ) :
    (foldConj look own kept skip c).eval ρ = c.eval ρ := by
  unfold foldConj
  unfold foldHits at h
  split
  · rename_i hk; simp only [hk, ite_true] at h; exact eval_keep_hits look _ skip ρ true false c h
  · rename_i hk; simp only [hk] at h; exact eval_replace_hits look ρ c h

/-- A substituted fact is a fact of the lookup. -/
theorem foldHits_look {look : Look n} {own : Target n .bool → TermPred n}
    {kept : Target n .bool → Bool} {skip : TermPred n} {c : Target n .bool} {g : Fact n}
    (hg : g ∈ foldHits look own kept skip c) : look g.s g.key = some g.val := by
  unfold foldHits at hg
  split at hg
  · exact (keepHits_look _ skip true false c g hg).1
  · exact (replaceHits_look c g hg).1

/-- A lost fact is a fact of the lookup. -/
theorem lostOf_look {look : Look n} {own : Target n .bool → TermPred n}
    {kept : Target n .bool → Bool} {skip : TermPred n} {Q : List (Target n .bool)} {g : Fact n}
    (hg : g ∈ lostOf look own kept skip Q) : look g.s g.key = some g.val := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hg).1
  exact foldHits_look hc

/-- **A round with its lost facts loses no model**: where the round's result and
its lost facts hold, its query holds. A key the round substituted is lost, or a
conjunct owns it, is rebuilt by `keep` and states it (`factsOf_owned`); by
induction on the size of the key every substituted fact holds, and the
substitution keeps every value (`eval_foldConj_hits`). The hypotheses are
hypotheses 3-6 of a `LostRun` round (registered, sound and complete ownership,
owners kept) and the literal values of the lookup (`factsOn_val_lit`). Each of
3-6 is needed: the controls `unregistered_path`, `unsound_owner`,
`incomplete_owner` and `owner_substituted` in `SeaMTest.Boundary.FoldTopEqs`.
Hypotheses 1, 2 and 7 of a `LostRun` round have the controls `unstated_new_fact`,
`unsound_lookup` and `simp_changes_models` there. -/
theorem round_of_lost {look : Look n} (hlit : ∀ s k v, look s k = some v → v.isLit = true)
    (own : Target n .bool → TermPred n) (kept : Target n .bool → Bool) (skip : TermPred n)
    (Q : List (Target n .bool))
    (hown : ∀ c ∈ Q, ∀ s t, own c s t = true → ∃ v, ⟨s, t, v⟩ ∈ factsOf skip c ∧ look s t = some v)
    (hcomp : ∀ c ∈ Q, ∀ f ∈ factsOf skip c, look f.s f.key = some f.val → own c f.s f.key = true)
    (hreg : ∀ c ∈ Q, ∀ f ∈ factsOf skip c, (look f.s f.key).isSome)
    (hkept : ∀ c ∈ Q, ∀ s t, own c s t = true → kept c = true)
    (ρ : Env n) (hQ' : Conj.Holds ρ (Q.map (foldConj look own kept skip)))
    (hL : ∀ f ∈ lostOf look own kept skip Q, f.Holds ρ) : Conj.Holds ρ Q := by
  have hall : ∀ N, ∀ g ∈ Q.flatMap (foldHits look own kept skip), sizeOf g.key < N → g.Holds ρ := by
    intro N
    induction N with
    | zero => intro g _ h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro g hg hN
      cases ho : Q.any fun c => own c g.s g.key
      · exact hL g (List.mem_filter.mpr ⟨hg, by simp [ho]⟩)
      · obtain ⟨c, hc, hoc⟩ := List.any_eq_true.mp ho
        obtain ⟨v, hv, hlv⟩ := hown c hc _ _ hoc
        obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp hg
        have hgv : look g.s g.key = some g.val := foldHits_look hc'
        rw [hlv] at hgv
        cases hgv
        have hk := hkept c hc _ _ hoc
        have hcv : (keep look (own c) skip true false c).eval ρ = true := by
          have := hQ' _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
          simpa [foldConj, hk] using this
        exact factsOf_owned look (own c) skip ρ c hlit hcv (hcomp c hc) (hreg c hc) _ hv hoc
          fun g' hg' hlt => ih g' (List.mem_flatMap.mpr ⟨c, hc, by simp [foldHits, hk, hg']⟩)
            (by omega)
  intro c hc
  have := hQ' _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  rwa [eval_foldConj_hits look own kept skip ρ c fun g hg =>
    hall _ g (List.mem_flatMap.mpr ⟨c, hc, hg⟩) (Nat.lt_succ_self _)] at this

theorem partFacts_val_lit_aux (own skip : TermPred n) :
    ∀ (N : Nat) {w : Nat} (t : Target n (.bv w)) (v : BitVec w), sizeOf t < N →
      ∀ f ∈ partFacts own skip t v, f.val.isLit = true
  | 0, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, _, t, v, hN => by
    have hself : ∀ {w : Nat} (t : Target n (.bv w)) (v : BitVec w),
        ∀ f ∈ selfFact own skip t v, f.val.isLit = true := by
      intro w t v f hf
      unfold selfFact at hf
      split at hf
      · simp only [List.mem_singleton] at hf; subst hf; rfl
      · cases hf
    cases t with
    | bv _ => intro f hf; simp [partFacts] at hf
    | concat a b =>
      intro f hf
      simp only [partFacts] at hf
      simp only [Target.concat.sizeOf_spec] at hN
      rcases List.mem_append.mp hf with hf | hf
      · exact hself _ v f hf
      · split at hf
        · rcases List.mem_append.mp hf with hf | hf
          · exact partFacts_val_lit_aux own skip N a _ (by omega) f hf
          · exact partFacts_val_lit_aux own skip N b _ (by omega) f hf
        · cases hf
    | _ => rw [partFacts.eq_def]; exact hself _ v

/-- A fact's value is a literal (a numeral, `true` or `false`). -/
theorem factsOn_val_lit (own skip : TermPred n) (c : Target n .bool) :
    ∀ f ∈ factsOn own skip c, f.val.isLit = true := by
  have htop : ∀ {w : Nat} (t : Target n (.bv w)) (v : BitVec w),
      ∀ f ∈ topFacts own skip t v, f.val.isLit = true := by
    intro w t v f hf
    unfold topFacts at hf
    split at hf
    · cases hf
    · exact partFacts_val_lit_aux own skip _ t v (Nat.lt_succ_self _) f hf
  unfold factsOn
  split
  · split
    · exact htop _ _
    · exact htop _ _
    · intro f hf; cases hf
  · split
    · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
    · intro f hf; cases hf
  · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
  · intro f hf; cases hf

/-- The trail's values are literals. -/
theorem TrailRun.val_lit {Q₀ Q : List (Target n .bool)} {T : Trail n}
    (h : TrailRun Q₀ T Q) : ∀ f ∈ T.flatten, f.val.isLit = true := by
  induction h with
  | start => simp
  | round _ hΔ _ _ ih =>
    intro f hf
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hf
    rcases hf with hf | hf
    · exact ih f hf
    · obtain ⟨c, _, hfc⟩ := hΔ f hf
      exact factsOn_val_lit _ _ c f hfc

/-- The lost facts as conjuncts (`lostAtoms`, `lib/VC/FoldTopEqs.cpp:480-482` at
a8ea692: `k = v`, `b`, `!b`; `Fact.conj` reads the last two as `b = true`,
`b = false`). -/
def lostConj (L : List (Fact n)) : List (Target n .bool) := L.map Fact.conj

/-- A run of the fold with its lost facts (`TopEqFolder::fold` at sea-mlir a8ea692;
line numbers at a8ea692). `LostRun Q₀ T L Q`: the rounds from `Q₀` to `Q`
registered the trail `T`, as in `TrailRun`, and lost the facts `L`. Ownership is
decided each round: `own c` are the keys the conjunct `c` owns in that round.
Every round here is a kept round: the C++ drops a round whose result is the
query it started from, with its lost facts (`lib/VC/FoldTopEqs.cpp:559-560`), so
it is no round of the run, and `Q` is the last kept query; the round bound
(`:511-514`) stops before a round. A round of the C++ is a round here under
these hypotheses:

1. The new facts `Δ` are facts of conjuncts of `Q` (`factsOf`, `:525-541`).
2. The lookup returns facts of the trail and `Δ` (`Look.Sound`; `facts.find`,
   the first value registered for a key, `:529`).
3. Registered: every fact of a conjunct of `Q` has a key the lookup finds; the
   round registers them all before it substitutes (`:525-541` before `:543-549`).
4. Sound ownership: a conjunct owns a key only if it states it with the
   lookup's value (`:536-539`).
5. Complete ownership: a conjunct owns every key it states with the lookup's
   value (`:536-539`).
6. A conjunct that owns a key is rebuilt by `keep`; the others are substituted
   (`:546-549`).
7. The re-simplification and the concat-ite hoist give a query `Q'` with the
   models of the substituted one (`:550-553`).

The round adds its lost facts `lostOf` to `L` (`:561-563`); `L` is never
rewritten. Each of 1-7 is needed: the controls are `unstated_new_fact` (1),
`unsound_lookup` (2), `unregistered_path` (3), `unsound_owner` (4),
`incomplete_owner` (5), `owner_substituted` (6) and `simp_changes_models` (7)
in `SeaMTest.Boundary.FoldTopEqs`. -/
inductive LostRun (Q₀ : List (Target n .bool)) :
    Trail n → List (Fact n) → List (Target n .bool) → Prop
  | start : LostRun Q₀ [] [] Q₀
  | round {T : Trail n} {L Δ : List (Fact n)} {Q Q' : List (Target n .bool)} {look : Look n}
      {own : Target n .bool → TermPred n} {kept : Target n .bool → Bool} {skip : TermPred n} :
      LostRun Q₀ T L Q →
      (∀ f ∈ Δ, ∃ c ∈ Q, f ∈ factsOf skip c) →
      Look.Sound (T.flatten ++ Δ) look →
      (∀ c ∈ Q, ∀ f ∈ factsOf skip c, (look f.s f.key).isSome) →
      (∀ c ∈ Q, ∀ s t, own c s t = true →
        ∃ v, ⟨s, t, v⟩ ∈ factsOf skip c ∧ look s t = some v) →
      (∀ c ∈ Q, ∀ f ∈ factsOf skip c, look f.s f.key = some f.val → own c f.s f.key = true) →
      (∀ c ∈ Q, ∀ s t, own c s t = true → kept c = true) →
      (∀ ρ : Env n, Conj.Holds ρ (Q.map (foldConj look own kept skip)) ↔ Conj.Holds ρ Q') →
      LostRun Q₀ (T ++ [Δ]) (L ++ lostOf look own kept skip Q) Q'

open Classical in
/-- The keys the conjunct `c` owns in a round (`own[i]`,
`lib/VC/FoldTopEqs.cpp:528-539` at a8ea692): those it states (`factsOf`)
with the lookup's value. Hypotheses 4 and 5 of a `LostRun` round say that `own`
is this predicate. -/
noncomputable def ownOf (look : Look n) (skip : TermPred n) (c : Target n .bool) : TermPred n :=
  fun s t => decide (∃ v, (⟨s, t, v⟩ : Fact n) ∈ factsOf skip c ∧ look s t = some v)

open Classical in
/-- The conjunct is rebuilt by `keep` iff it owns a key (`!own[i].empty()`,
`lib/VC/FoldTopEqs.cpp:547` at a8ea692). -/
noncomputable def keptOf (look : Look n) (skip : TermPred n) (c : Target n .bool) : Bool :=
  decide (∃ s t, ownOf look skip c s t = true)

/-- `ownOf` is sound ownership (hypothesis 4 of a `LostRun` round). -/
theorem ownOf_sound (look : Look n) (skip : TermPred n) (c : Target n .bool) (s : Ty)
    (t : Target n s) (h : ownOf look skip c s t = true) :
    ∃ v, (⟨s, t, v⟩ : Fact n) ∈ factsOf skip c ∧ look s t = some v := by
  simpa [ownOf] using h

/-- `ownOf` is complete ownership (hypothesis 5 of a `LostRun` round). -/
theorem ownOf_complete (look : Look n) (skip : TermPred n) (c : Target n .bool) (f : Fact n)
    (hf : f ∈ factsOf skip c) (hl : look f.s f.key = some f.val) :
    ownOf look skip c f.s f.key = true := by
  simpa [ownOf] using ⟨f.val, hf, hl⟩

/-- `keptOf` keeps every owner (hypothesis 6 of a `LostRun` round). -/
theorem keptOf_of_own (look : Look n) (skip : TermPred n) (c : Target n .bool) (s : Ty)
    (t : Target n s) (h : ownOf look skip c s t = true) : keptOf look skip c = true := by
  simpa [keptOf] using ⟨s, t, h⟩

/-- A round with the C++ ownership (`ownOf`, `keptOf`): hypotheses 4-6 hold. -/
theorem LostRun.roundOf {Q₀ : List (Target n .bool)} {T : Trail n} {L Δ : List (Fact n)}
    {Q Q' : List (Target n .bool)} {look : Look n} {skip : TermPred n}
    (h : LostRun Q₀ T L Q) (hΔ : ∀ f ∈ Δ, ∃ c ∈ Q, f ∈ factsOf skip c)
    (hlook : Look.Sound (T.flatten ++ Δ) look)
    (hreg : ∀ c ∈ Q, ∀ f ∈ factsOf skip c, (look f.s f.key).isSome)
    (hsimp : ∀ ρ : Env n,
      Conj.Holds ρ (Q.map (foldConj look (ownOf look skip) (keptOf look skip) skip)) ↔
        Conj.Holds ρ Q') :
    LostRun Q₀ (T ++ [Δ])
      (L ++ lostOf look (ownOf look skip) (keptOf look skip) skip Q) Q' :=
  .round h hΔ hlook hreg (fun c _ => ownOf_sound look skip c)
    (fun c _ => ownOf_complete look skip c) (fun c _ => keptOf_of_own look skip c) hsimp

/-- A run with lost facts is a run with its trail. -/
theorem LostRun.trailRun {Q₀ Q : List (Target n .bool)} {T : Trail n} {L : List (Fact n)}
    (h : LostRun Q₀ T L Q) : TrailRun Q₀ T Q := by
  induction h with
  | start => exact .start
  | round _ hΔ hlook _ _ _ _ hsimp ih => exact .round ih hΔ hlook hsimp

/-- The lost facts are facts of the trail. -/
theorem LostRun.lost_trail {Q₀ Q : List (Target n .bool)} {T : Trail n} {L : List (Fact n)}
    (h : LostRun Q₀ T L Q) : ∀ f ∈ L, f ∈ T.flatten := by
  induction h with
  | start => simp
  | round _ _ hlook _ _ _ _ _ ih =>
    intro f hf
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (ih f hf)
    · exact hlook _ _ _ (lostOf_look hf)

/-- `LostRun.iff` with the lost facts as facts. -/
theorem LostRun.iff_holds {Q₀ Q : List (Target n .bool)} {T : Trail n} {L : List (Fact n)}
    (h : LostRun Q₀ T L Q) (ρ : Env n) :
    Conj.Holds ρ Q₀ ↔ (∀ f ∈ L, f.Holds ρ) ∧ Conj.Holds ρ Q := by
  induction h with
  | start => simp
  | @round T L Δ Q Q' look own kept skip prev hΔ hlook hreg hown hcomp hkept hsimp ih =>
    rw [ih]
    have hlit : ∀ s k v, look s k = some v → v.isLit = true := by
      intro s k v hk
      rcases List.mem_append.mp (hlook s k v hk) with hf | hf
      · exact prev.trailRun.val_lit _ hf
      · obtain ⟨c, _, hfc⟩ := hΔ _ hf
        exact factsOn_val_lit _ _ c _ hfc
    simp only [List.mem_append]
    constructor
    · rintro ⟨hL, hQ⟩
      have hT := ((conj_trailConj_iff prev.trailRun ρ Q).mp
        ((prev.trailRun.iff ρ).mp ((ih).mpr ⟨hL, hQ⟩))).1
      have hall : ∀ f ∈ T.flatten ++ Δ, f.Holds ρ := by
        intro f hf; rcases List.mem_append.mp hf with hf | hf
        · exact hT f hf
        · obtain ⟨c, hc, hfc⟩ := hΔ f hf
          exact factsOn_sound _ _ ρ c (hQ c hc) f hfc
      refine ⟨fun f hf => hf.elim (hL f) fun hf => hall f (hlook _ _ _ (lostOf_look hf)), ?_⟩
      exact (hsimp ρ).mp ((round_iff_of_facts hlook own kept skip Q ρ hall).mp hQ)
    · rintro ⟨hL, hQ'⟩
      exact ⟨fun f hf => hL f (Or.inl hf),
        round_of_lost hlit own kept skip Q hown hcomp hreg hkept ρ ((hsimp ρ).mpr hQ')
          fun f hf => hL f (Or.inr hf)⟩

/-- **The lost facts and the result are the query**: for every environment, `Q₀`
holds iff the lost facts and `Q` hold. A fact a round substituted where a
conjunct owned it stays stated by that conjunct, so of the trail
(`TrailRun.iff`) only the lost facts are needed. -/
theorem LostRun.iff {Q₀ Q : List (Target n .bool)} {T : Trail n} {L : List (Fact n)}
    (h : LostRun Q₀ T L Q) (ρ : Env n) :
    Conj.Holds ρ Q₀ ↔ Conj.Holds ρ (lostConj L ++ Q) := by
  rw [h.iff_holds ρ]
  simp only [Conj.Holds, lostConj, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨hL, hQ⟩ c (⟨f, hf, rfl⟩ | hc)
    · exact (Fact.conj_iff ρ f (h.trailRun.not_memory f (h.lost_trail f hf))).mpr (hL f hf)
    · exact hQ c hc
  · intro hc
    exact ⟨fun f hf => (Fact.conj_iff ρ f (h.trailRun.not_memory f (h.lost_trail f hf))).mp
      (hc _ (Or.inl ⟨f, hf, rfl⟩)), fun c h' => hc c (Or.inr h')⟩

/-- **The fold's result is equivalent to the query** (`lib/VC/FoldTopEqs.cpp:568-576`
at a8ea692): for every environment, `Q₀` holds iff `Q` with the lost facts
it does not state holds. `lostAtoms` (`:454-485`) adds back every lost fact
except those a conjunct of `Q` states with the map's value (`stated`,
`:462-472`). Hypothesis `hst`: the test `stated` is sound, a fact it reports is a
fact (`factsOf`) of a conjunct of `Q`. Constant facts (`x = c`, `b`, `!b`) are
added back too (`:478-482`); the second step eliminates them
(`SeaM.Boundary.ElimInv`). The run's hypotheses are those of `LostRun`.

Neither open point of `docs/design/FoldTopEqs.md`, "Step 1's trail", is a
hypothesis: the rewriter's idempotence on a conjunct in normal form, and a later
rewrite that makes a key's node again. They bear on whether `L` is empty, so
that `Q` alone is equivalent to `Q₀`, which is not claimed here. -/
theorem LostRun.iff_readd {Q₀ Q : List (Target n .bool)} {T : Trail n} {L : List (Fact n)}
    (h : LostRun Q₀ T L Q) (skip : TermPred n) (stated : Fact n → Bool)
    (hst : ∀ f ∈ L, stated f = true → ∃ c ∈ Q, f ∈ factsOf skip c) (ρ : Env n) :
    Conj.Holds ρ Q₀ ↔ Conj.Holds ρ (lostConj (L.filter fun f => !stated f) ++ Q) := by
  rw [h.iff_holds ρ]
  have hnm : ∀ f ∈ L, f.s ≠ .memory := fun f hf => h.trailRun.not_memory f (h.lost_trail f hf)
  simp only [Conj.Holds, lostConj, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨hL, hQ⟩ c (⟨f, ⟨hf, _⟩, rfl⟩ | hc)
    · exact (Fact.conj_iff ρ f (hnm f hf)).mpr (hL f hf)
    · exact hQ c hc
  · intro hc
    have hQ : ∀ c ∈ Q, c.eval ρ = true := fun c h' => hc c (Or.inr h')
    refine ⟨fun f hf => ?_, hQ⟩
    cases hs : stated f
    · exact (Fact.conj_iff ρ f (hnm f hf)).mp (hc _ (Or.inl ⟨f, ⟨hf, by simp [hs]⟩, rfl⟩))
    · obtain ⟨c, hc', hfc⟩ := hst f hf hs
      exact factsOn_sound _ _ ρ c (hQ c hc') f hfc

/-- **Equisatisfiable**: the query is satisfiable iff the fold's result is. -/
theorem LostRun.sat_iff_readd {Q₀ Q : List (Target n .bool)} {T : Trail n} {L : List (Fact n)}
    (h : LostRun Q₀ T L Q) (skip : TermPred n) (stated : Fact n → Bool)
    (hst : ∀ f ∈ L, stated f = true → ∃ c ∈ Q, f ∈ factsOf skip c) :
    (∃ ρ : Env n, Conj.Holds ρ Q₀) ↔
      (∃ ρ : Env n, Conj.Holds ρ (lostConj (L.filter fun f => !stated f) ++ Q)) :=
  ⟨fun ⟨ρ, hρ⟩ => ⟨ρ, (h.iff_readd skip stated hst ρ).mp hρ⟩,
    fun ⟨ρ, hρ⟩ => ⟨ρ, (h.iff_readd skip stated hst ρ).mpr hρ⟩⟩

/-! ## The concat-ite hoist -/

open SeaM.Target in
/-- The parts of a concatenation and its two arms under condition `c`
(`ConcatIteHoister::hoist`, `lib/VC/FoldTopEqs.cpp:158-189` at cfe9cc3): an ite
on `c` gives its then- and else-term, any other part goes to both arms. The C++
takes only numerals as other parts (`condOf`, `:140-154`); the equation holds
for any. -/
inductive Hoist (c : Target n .bool) : {ws : List Nat} → ConcatList n ws → ConcatList n ws →
    ConcatList n ws → Prop
  | nil : Hoist c .nil .nil .nil
  | ite {w : Nat} {ws : List Nat} {t e : Target n (.bv w)} {xs ts es : ConcatList n ws} :
      Hoist c xs ts es → Hoist c (.cons (.ite c t e) xs) (.cons t ts) (.cons e es)
  | same {w : Nat} {ws : List Nat} {x : Target n (.bv w)} {xs ts es : ConcatList n ws} :
      Hoist c xs ts es → Hoist c (.cons x xs) (.cons x ts) (.cons x es)

open SeaM.Target in
/-- **The concat-ite hoist is an equation**: `concat(p1, .., pn)` with its parts
ites on `c` (or any other term) equals `ite(c, concat(then-parts),
concat(else-parts))`. The C++ applies it again to the two arms; each is an
instance of this equation, and `Equiv` congruence carries it to the term
around. -/
theorem hoist_eval {c : Target n .bool} {ws : List Nat} {xs ts es : ConcatList n ws}
    (h : Hoist c xs ts es) (ρ : Env n) :
    xs.fold.eval ρ = (Target.ite c ts.fold es.fold).eval ρ := by
  induction h with
  | nil => simp [Target.eval]
  | ite _ ih =>
    simp only [Target.eval] at ih ⊢
    rw [ih]; split <;> rfl
  | same _ ih =>
    simp only [Target.eval] at ih ⊢
    rw [ih]; split <;> rfl

end SeaM.Boundary.FoldTop
