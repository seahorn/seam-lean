-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.Subst

/-! # Const-array definitions inlined for Yices and Bitwuzla

sea-mlir cfe9cc3, `include/sea/Expr/Smt/ConstArrayDefs.hh`,
`lib/Expr/ConstArrayDefs.cpp` (`add` `:96-212`, `joinsExclusive` `:85-94`),
used by `lib/Expr/Yices2SolverImpl.cpp` (`add` `:183`, `validate` `:219-232`)
and `lib/Expr/BitwuzlaSolverImpl.cpp` (`add` `:56`, `validate` `:89-102`).

`add` removes the conjuncts that define an array constant `a` through a term
with a const-array leaf, the joins `g_i → a = t_i` (or one plain `a = t`), and
substitutes `a := ite(g_1, t_1, … ite(g_k, t_k, a!free))` everywhere else
(`a!free` a fresh constant). It requires that `a` does not occur in its
definition (`contains(def, a)`, `:152`, `:176`) and was not in an earlier
formula (`used`, `:118`; modelled by substituting in the whole query).

The model: a query is a Boolean target term and guarded memory equations
(`Query`); one inlining is a `Lowers.step` (a plain `a = t` is the join with
the single guard `true`: `ite(true, t, τ) = t`). Results:

1. `step_holds_lowered` / `lowers_sat` / `lowers_unsat_sound`: **unsat of the
   inlined query is sound with no exclusivity premise**: a model of the
   original, with `a!free := a`, is a model of the inlined query (the first
   guard that holds selects an edge whose equation holds). The premise is
   that the tail is fresh (`TailFresh`: `τ ≠ a`, `τ` in neither the query nor
   the edges); the C++ names the tail `constName(a) + "!free"` and does not
   check it.
2. `step_holds_orig` / `lowers_holds_orig`: a model of the inlined query is
   a model of the original (with `a := ⟦def⟧`) when **at most one guard of
   each join holds** in it (`Exclusive`). `exclusive_back_iff` shows that this
   is what `joinsExclusive` evaluates: each stored guard with every
   definition substituted (`apply`), in the solver's model. `Lowers.Checked`
   substitutes, for the guards of a join, only the definitions made at or
   after it; the C++ `apply` substitutes all of them. The two agree because
   a later guard cannot mention an earlier-defined constant: the rest of the
   sequence starts from the query with that constant substituted out
   (`Query.mentions_substMem_self`), and substituting a constant a term does
   not mention changes nothing (`apply_step_of_not_mentions`). By induction
   over the sequence this needs that no later tail `b!free` is an earlier
   defined constant `a` (a tail is substituted into the query; the C++ names
   are distinct unless they collide, the assumption behind `TailFresh`).
3. Hence every spurious sat answer is caught: if the original is unsat, no
   model of the inlined query passes the check (`check_fails_of_unsat`), and
   the backends answer unknown. Without the check sat is unsound
   (`SeaMTest.Boundary.ConstArrayDefs.spurious_sat`: two guards true, two
   different const-arrays).

Not modelled: a memory equation nested inside a formula (`Target` has no
memory equality; the substitution is the same `expr::replace`), the
search for the definitions (which conjuncts are taken is the step's
argument), `rewriteConstArraySelects` (Yices) and the marshalling. -/
namespace SeaM.Boundary.ConstArrayDefs

open SeaM

variable {n : Nat}

/-- A guarded memory equation `guard → lhs = rhs` (a plain one: guard `true`). -/
structure Eqn (n : Nat) where
  guard : Target n .bool
  lhs : Target n .memory
  rhs : Target n .memory

def Eqn.Holds (ρ : Env n) (e : Eqn n) : Prop :=
  e.guard.eval ρ = true → e.lhs.eval ρ = e.rhs.eval ρ

def Eqn.mentions (a : Nat) (e : Eqn n) : Bool :=
  e.guard.mentions a || e.lhs.mentions a || e.rhs.mentions a

def Eqn.substMem (a : Nat) (d : Target n .memory) (e : Eqn n) : Eqn n :=
  ⟨(Target.substMem a d e.guard), (Target.substMem a d e.lhs), (Target.substMem a d e.rhs)⟩

/-- The conjuncts a solver context holds: a Boolean part and memory equations. -/
structure Query (n : Nat) where
  body : Target n .bool
  eqns : List (Eqn n)

def Query.Holds (ρ : Env n) (q : Query n) : Prop :=
  q.body.eval ρ = true ∧ ∀ e ∈ q.eqns, e.Holds ρ

def Query.Sat (q : Query n) : Prop := ∃ ρ, q.Holds ρ

def Query.mentions (a : Nat) (q : Query n) : Bool :=
  q.body.mentions a || q.eqns.any (Eqn.mentions a)

def Query.substMem (a : Nat) (d : Target n .memory) (q : Query n) : Query n :=
  ⟨(Target.substMem a d q.body), q.eqns.map (Eqn.substMem a d)⟩

/-- An incoming edge of a join: its guard and the memory it brings. -/
abbrev Edge (n : Nat) := Target n .bool × Target n .memory

/-- `ite(g_1, t_1, … ite(g_k, t_k, τ))` (`add`, `:147-151`). -/
def joinDef (E : List (Edge n)) (τ : Nat) : Target n .memory :=
  E.foldr (fun e acc => .ite e.1 e.2 acc) (.var .memory τ)

/-- The query with the edges of `a` as equations `g_i → a = t_i`. -/
def withEdges (q : Query n) (a : Nat) (E : List (Edge n)) : Query n :=
  ⟨q.body, E.map (fun e => ⟨e.1, .var .memory a, e.2⟩) ++ q.eqns⟩

def edgesMention (a : Nat) (E : List (Edge n)) : Bool :=
  E.any (fun e => e.1.mentions a || e.2.mentions a)

/-- `joinsExclusive` on one join: at most one guard holds. -/
def Exclusive (ρ : Env n) (E : List (Edge n)) : Prop :=
  (E.filter (fun e => e.1.eval ρ)).length ≤ 1

/-- The tail `a!free` is a constant of its own (an assumption on the C++ name). -/
def TailFresh (q : Query n) (a τ : Nat) (E : List (Edge n)) : Prop :=
  τ ≠ a ∧ q.mentions τ = false ∧ edgesMention τ E = false

theorem Eqn.eval_substMem (a : Nat) (d : Target n .memory) (ρ : Env n) (e : Eqn n) :
    (e.substMem a d).Holds ρ ↔ e.Holds (updMem ρ a (d.eval ρ)) := by
  simp [Eqn.Holds, Eqn.substMem, Target.eval_substMem]

theorem Query.holds_substMem (a : Nat) (d : Target n .memory) (ρ : Env n) (q : Query n) :
    (q.substMem a d).Holds ρ ↔ q.Holds (updMem ρ a (d.eval ρ)) := by
  simp [Query.Holds, Query.substMem, Target.eval_substMem, Eqn.eval_substMem]

theorem Query.holds_updMem_of_not_mentions (a : Nat) (m : Memory n) (ρ : Env n) (q : Query n)
    (h : q.mentions a = false) : q.Holds (updMem ρ a m) ↔ q.Holds ρ := by
  simp only [Query.mentions, Bool.or_eq_false_iff, List.any_eq_false] at h
  obtain ⟨hb, he⟩ := h
  simp only [Query.Holds, Target.eval_updMem_of_not_mentions a m ρ _ hb]
  refine and_congr Iff.rfl (forall_congr' fun e => imp_congr_right fun hm => ?_)
  have := he e hm
  simp only [Eqn.mentions, Bool.or_eq_true, not_or, Bool.not_eq_true] at this
  simp [Eqn.Holds, Target.eval_updMem_of_not_mentions a m ρ _ this.1.1,
    Target.eval_updMem_of_not_mentions a m ρ _ this.1.2,
    Target.eval_updMem_of_not_mentions a m ρ _ this.2]

/-- The definition evaluates to `a` in a model of the edge equations whose tail is `a`. -/
theorem joinDef_eval_of_edges (a : Nat) (ρ : Env n) (τ : Nat) (E : List (Edge n))
    (hτ : ρ .memory τ = ρ .memory a)
    (hE : ∀ e ∈ E, e.1.eval ρ = true → ρ .memory a = e.2.eval ρ) :
    (joinDef E τ).eval ρ = ρ .memory a := by
  induction E with
  | nil => simpa [joinDef, Target.eval] using hτ
  | cons e E ih =>
      simp only [joinDef, List.foldr_cons, Target.eval] at ih ⊢
      split
      · exact (hE e (by simp) (by assumption)).symm
      · exact ih (fun e' h' => hE e' (by simp [h']))

/-- With at most one guard true, a true guard's edge is the definition's value. -/
theorem joinDef_eval_of_exclusive (ρ : Env n) (τ : Nat) (E : List (Edge n))
    (hx : Exclusive ρ E) (e : Edge n) (he : e ∈ E) (hg : e.1.eval ρ = true) :
    (joinDef E τ).eval ρ = e.2.eval ρ := by
  induction E with
  | nil => simp at he
  | cons e0 E ih =>
      simp only [joinDef, List.foldr_cons, Target.eval] at ih ⊢
      simp only [Exclusive, List.filter_cons] at hx
      rcases List.mem_cons.mp he with rfl | he'
      · simp [hg]
      · by_cases h0 : e0.1.eval ρ = true
        · have : 0 < (E.filter (fun e => e.1.eval ρ)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨he', hg⟩)
          simp only [h0, ite_true, List.length_cons] at hx; omega
        · simp only [h0, Bool.false_eq_true, ite_false] at hx ⊢
          exact ih hx he'

/-! ## One inlining -/

/-- **Unsat is sound** (one inlining): a model of the original query, with the
tail set to `a`, is a model of the inlined one. No exclusivity premise. -/
theorem step_holds_lowered (q : Query n) (a τ : Nat) (E : List (Edge n))
    (hf : TailFresh q a τ E) (ρ : Env n) (h : (withEdges q a E).Holds ρ) :
    (q.substMem a (joinDef E τ)).Holds (updMem ρ τ (ρ .memory a)) := by
  obtain ⟨hτa, hq, hE⟩ := hf
  generalize hρ' : updMem ρ τ (ρ .memory a) = ρ'
  have ha : ρ' .memory a = ρ .memory a := by rw [← hρ']; exact updMem_ne ρ τ a _ (Ne.symm hτa)
  have hτ : ρ' .memory τ = ρ' .memory a := by rw [ha, ← hρ']; exact updMem_self _ _ _
  have hfr : ∀ {s : Ty} (t : Target n s), t.mentions τ = false → t.eval ρ' = t.eval ρ := by
    intro s t ht; rw [← hρ']; exact Target.eval_updMem_of_not_mentions _ _ _ _ ht
  simp only [edgesMention, List.any_eq_false, Bool.or_eq_true, not_or,
    Bool.not_eq_true] at hE
  have hdef : (joinDef E τ).eval ρ' = ρ' .memory a := by
    apply joinDef_eval_of_edges a ρ' τ E hτ
    intro e he hg
    rw [hfr _ (hE e he).1] at hg
    rw [ha, hfr _ (hE e he).2]
    have := h.2 ⟨e.1, .var .memory a, e.2⟩
      (List.mem_append_left _
        (List.mem_map_of_mem (f := fun e : Edge n => (⟨e.1, .var .memory a, e.2⟩ : Eqn n)) he))
    exact this hg
  rw [Query.holds_substMem, hdef, updMem_same, ← hρ',
    Query.holds_updMem_of_not_mentions τ _ ρ q hq]
  exact ⟨h.1, fun e he => h.2 e (by simp [withEdges, he])⟩

/-- **Sat is sound under the check** (one inlining): a model of the inlined
query in which at most one guard holds gives a model of the original, `a`
set to its definition. Needs `a` not in its definition (`contains(def, a)`). -/
theorem step_holds_orig (q : Query n) (a τ : Nat) (E : List (Edge n))
    (hd : (joinDef E τ).mentions a = false) (ρ : Env n)
    (h : (q.substMem a (joinDef E τ)).Holds ρ)
    (hx : Exclusive (updMem ρ a ((joinDef E τ).eval ρ)) E) :
    (withEdges q a E).Holds (updMem ρ a ((joinDef E τ).eval ρ)) := by
  have hq := (Query.holds_substMem a (joinDef E τ) ρ q).mp h
  have hdd : (joinDef E τ).eval (updMem ρ a ((joinDef E τ).eval ρ)) = (joinDef E τ).eval ρ :=
    Target.eval_updMem_of_not_mentions _ _ _ _ hd
  refine ⟨hq.1, fun e he => ?_⟩
  simp only [withEdges, List.mem_append, List.mem_map] at he
  rcases he with ⟨e', he', rfl⟩ | he
  · intro hg
    show updMem ρ a ((joinDef E τ).eval ρ) .memory a = e'.2.eval _
    rw [updMem_self]
    exact hdd.symm.trans (joinDef_eval_of_exclusive _ τ E hx e' he' hg)
  · exact hq.2 e he

/-! ## A sequence of inlinings (the definitions of one solver context) -/

/-- `Lowers Q Q'`: `Q'` is `Q` after inlining definitions one at a time. -/
inductive Lowers : Query n → Query n → Type
  | done (q : Query n) : Lowers q q
  | step (q : Query n) (a τ : Nat) (E : List (Edge n)) {q' : Query n}
      (hf : TailFresh q a τ E) (hd : (joinDef E τ).mentions a = false)
      (rest : Lowers (q.substMem a (joinDef E τ)) q') : Lowers (withEdges q a E) q'

/-- The model of `Q` built from a model of `Q'`: each defined constant set to
its definition (what `apply` makes the solver's model say). -/
def Lowers.back : {Q Q' : Query n} → Lowers Q Q' → Env n → Env n
  | _, _, .done _, ρ => ρ
  | _, _, .step _ a τ E _ _ rest, ρ =>
      updMem (rest.back ρ) a ((joinDef E τ).eval (rest.back ρ))

/-- `apply`: every definition substituted. -/
def Lowers.apply : {Q Q' : Query n} → Lowers Q Q' → {s : Ty} → Target n s → Target n s
  | _, _, .done _, _, t => t
  | _, _, .step _ a τ E _ _ rest, _, t => rest.apply (Target.substMem a (joinDef E τ) t)

/-- `joinsExclusive`: at most one guard of each join holds in the back model. -/
def Lowers.Checked : {Q Q' : Query n} → Lowers Q Q' → Env n → Prop
  | _, _, .done _, _ => True
  | _, _, .step _ a τ E _ _ rest, ρ =>
      rest.Checked ρ ∧ Exclusive (updMem (rest.back ρ) a ((joinDef E τ).eval (rest.back ρ))) E

theorem Lowers.eval_back {Q Q' : Query n} (h : Lowers Q Q') (ρ : Env n) {s : Ty}
    (t : Target n s) : t.eval (h.back ρ) = (h.apply t).eval ρ := by
  induction h generalizing s with
  | done => rfl
  | step q a τ E hf hd rest ih =>
      simp only [Lowers.back, Lowers.apply]
      rw [← Target.eval_substMem, ih]

/-- **The check is `joinsExclusive`**: the guards, every definition substituted,
evaluated in the solver's model. -/
theorem exclusive_back_iff {Q Q' : Query n} (h : Lowers Q Q') (ρ : Env n)
    (E : List (Edge n)) :
    Exclusive (h.back ρ) E ↔ (E.filter (fun e => (h.apply e.1).eval ρ)).length ≤ 1 := by
  simp only [Exclusive, Lowers.eval_back]

/-- The query after inlining `a` does not mention `a`. -/
theorem Query.mentions_substMem_self (a : Nat) (d : Target n .memory)
    (hd : d.mentions a = false) (q : Query n) : (q.substMem a d).mentions a = false := by
  simp only [Query.mentions, Query.substMem, Target.mentions_substMem_self a d hd,
    Bool.false_or, List.any_eq_false, List.mem_map]
  rintro _ ⟨e, -, rfl⟩
  simp [Eqn.mentions, Eqn.substMem, Target.mentions_substMem_self a d hd]

/-- **A later guard sees every definition**: for a term that does not mention
`a` (every term of the query after `a` is inlined), substituting the
definitions from `a` on is substituting those after `a`. -/
theorem apply_step_of_not_mentions (q : Query n) (a τ : Nat) (E : List (Edge n))
    {q' : Query n} (hf : TailFresh q a τ E) (hd : (joinDef E τ).mentions a = false)
    (rest : Lowers (q.substMem a (joinDef E τ)) q') {s : Ty} (t : Target n s)
    (ht : t.mentions a = false) :
    (Lowers.step q a τ E hf hd rest).apply t = rest.apply t := by
  simp only [Lowers.apply, Target.substMem_of_not_mentions a _ t ht]

/-- **Unsat of the inlined query is sound**, whatever the guards. -/
theorem lowers_sat {Q Q' : Query n} (h : Lowers Q Q') : Q.Sat → Q'.Sat := by
  induction h with
  | done => exact id
  | step q a τ E hf hd rest ih =>
      rintro ⟨ρ, hρ⟩
      exact ih ⟨_, step_holds_lowered q a τ E hf ρ hρ⟩

theorem lowers_unsat_sound {Q Q' : Query n} (h : Lowers Q Q') (hu : ¬ Q'.Sat) : ¬ Q.Sat :=
  fun hs => hu (lowers_sat h hs)

/-- **A checked model of the inlined query gives a model of the original.** -/
theorem lowers_holds_orig {Q Q' : Query n} (h : Lowers Q Q') (ρ : Env n)
    (hρ : Q'.Holds ρ) (hc : h.Checked ρ) : Q.Holds (h.back ρ) := by
  induction h with
  | done => exact hρ
  | step q a τ E hf hd rest ih =>
      exact step_holds_orig q a τ E hd (rest.back ρ) (ih hρ hc.1) hc.2

/-- **Every spurious sat answer is caught**: if the original query is unsat, no
model of the inlined one passes `joinsExclusive`. -/
theorem check_fails_of_unsat {Q Q' : Query n} (h : Lowers Q Q') (hu : ¬ Q.Sat) (ρ : Env n)
    (hρ : Q'.Holds ρ) : ¬ h.Checked ρ :=
  fun hc => hu ⟨_, lowers_holds_orig h ρ hρ hc⟩

end SeaM.Boundary.ConstArrayDefs
