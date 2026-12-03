-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! # Named address sums (`--vc-defs`)

sea-mlir `include/sea/Expr/SumNames.hh` (`SumNamer`) and
`docs/design/SumNames.md`. Line numbers are at sea-mlir
cfe9cc3.
An encoding step of the solver-facing query:
shared n-ary `bvadd` sums get names `def.<k>`, each defined from its parent
sum, and every named sum is replaced by its name.

The model is one width `w`. A term (`Tm`) is a variable, a name, a numeral,
an n-ary sum, or any other operator applied to arguments (`app`,
uninterpreted, so a summand can be a read whose index holds another sum).
The step is a `Plan`: the name of each named sum node (by its arguments: the
C++ keys nodes by hash-consed identity, which the arguments determine), and
for each name `k` its unit `(M k, c k)`, its parent and the summands `R k`
it adds to the parent. `Plan.WF` lists the invariants the C++ construction
establishes; the theorems hold for every plan that satisfies them, whatever
sums are chosen and whatever parents.

Results:
* A1 `definition_exact`: with each name set to its sum (`sumVal`), each
  definition evaluates to its sum; `rewrite_eval`: the rewritten query
  evaluates to the original query.
* A2 `dep_wf`: the dependency of definitions (parent links, and names inside
  the summands a definition adds) is well-founded.
* A3 `equisat`, `defs_unique`: the named query with its definitions is
  satisfiable iff the query is, and the names are unique (`sumVal`).
  `equisat_hidden`: the same for the hidden form.
* A4 `hidden_iff`: `a ≤u b ∧ b ≤u a ↔ a = b`, for every width (also 0).
* A5 `nest_exact`: the nest form (names replaced by their definitions,
  repeatedly) evaluates to the query.

Differences from the C++:
* The C++ omits a zero numeral and writes a one-argument sum as its argument
  (`definition`, `SumNames.hh:364-367`); `definition` here always adds the
  numeral and keeps the sum. The values are the same.
* The C++ nest form (`form`, `:340-344`) builds each definition once and
  stops when no name is left; its recursion terminates by A2. `expand` here
  substitutes definitions `f` times, for any `f`; `nest_exact` holds for
  every `f`, and `nest_exact_closed` for a result without names.
* One width. Sums of different widths are different units in the C++
  (`Set::w`), and a parent has the width of its child (`largestSubset`,
  `:263`). -/
namespace SeaM.VCDefs.Sums

/-- Terms of the query at one width. `name k` is `def.<k>`. -/
inductive Tm (w : Nat) where
  | var (i : Nat)
  | name (k : Nat)
  | num (c : BitVec w)
  | add (args : List (Tm w))
  | app (f : Nat) (args : List (Tm w))

/-- Values of the variables and of the other operators. -/
structure Env (w : Nat) where
  vars : Nat → BitVec w
  fns : Nat → List (BitVec w) → BitVec w

variable {w : Nat}

mutual
/-- The value of a term; `δ` gives the values of the names. -/
def Tm.eval (ρ : Env w) (δ : Nat → BitVec w) : Tm w → BitVec w
  | .var i => ρ.vars i
  | .name k => δ k
  | .num c => c
  | .add args => Tm.evalSum ρ δ args
  | .app f args => ρ.fns f (Tm.evalList ρ δ args)
/-- The sum of a list of terms. -/
def Tm.evalSum (ρ : Env w) (δ : Nat → BitVec w) : List (Tm w) → BitVec w
  | [] => 0
  | t :: ts => t.eval ρ δ + Tm.evalSum ρ δ ts
def Tm.evalList (ρ : Env w) (δ : Nat → BitVec w) : List (Tm w) → List (BitVec w)
  | [] => []
  | t :: ts => t.eval ρ δ :: Tm.evalList ρ δ ts
end

mutual
/-- No name occurs (the original query: sea-vc checks that no VC constant
starts with `def.`). -/
def Tm.noNames : Tm w → Bool
  | .name _ => false
  | .add args => Tm.noNamesL args
  | .app _ args => Tm.noNamesL args
  | _ => true
def Tm.noNamesL : List (Tm w) → Bool
  | [] => true
  | t :: ts => t.noNames && Tm.noNamesL ts
end

mutual
/-- Name `j` occurs in the term. -/
def Tm.mentions (j : Nat) : Tm w → Bool
  | .name k => k == j
  | .add args => Tm.mentionsL j args
  | .app _ args => Tm.mentionsL j args
  | _ => false
def Tm.mentionsL (j : Nat) : List (Tm w) → Bool
  | [] => false
  | t :: ts => t.mentions j || Tm.mentionsL j ts
end

mutual
/-- Nesting depth of sums and applications. -/
def Tm.depth : Tm w → Nat
  | .add args => Tm.depthL args + 1
  | .app _ args => Tm.depthL args + 1
  | _ => 0
def Tm.depthL : List (Tm w) → Nat
  | [] => 0
  | t :: ts => max t.depth (Tm.depthL ts)
end

/-- A numeral argument. -/
def Tm.isNum : Tm w → Bool
  | .num _ => true
  | _ => false

/-- The numeral part of a sum's arguments (`addSum`, `SumNames.hh:178-184`). -/
def numSum : List (Tm w) → BitVec w
  | [] => 0
  | .num c :: ts => c + numSum ts
  | _ :: ts => numSum ts

/-- The non-numeral arguments: the multiset `M` of the unit. -/
def nonNum (args : List (Tm w)) : List (Tm w) := args.filter (fun t => !t.isNum)

/-- The step (`SumNamer`): names `0, …, n-1`; `nameOf args` is the name of a
named sum node with these arguments (`m_nodeUnit` and `Unit::named`); name
`k` has unit `(M k, c k)`, an optional parent, and the summands `R k` it adds
to its parent (`M k` minus the parent's multiset, `definition`,
`SumNames.hh:359-363`). -/
structure Plan (w : Nat) where
  n : Nat
  nameOf : List (Tm w) → Option Nat
  M : Nat → List (Tm w)
  c : Nat → BitVec w
  parent : Nat → Option Nat
  R : Nat → List (Tm w)

/-- The invariants of the C++ construction.
* `name_lt`, `parent_lt`: names are `0, …, n-1`.
* `unit`: a named node's arguments are its unit: the non-numeral arguments
  are `M k` as a multiset, the numerals add up to `c k` (`addSum`,
  `SumNames.hh:175-226`; one unit per `(w, M, c)` key).
* `rest`: the parent's multiset plus `R k` is `M k` (`largestSubset`
  requires a sub-multiset, `:258-275`; the same multiset for a non-first
  unit of one multiset, `findParents`, `:294-297`).
* `smaller`: a parent has a smaller multiset, or the same one and then its
  own parent has a smaller one (the parent of a non-first unit is the first
  unit of its multiset, whose parent is from `largestSubset`, strictly
  smaller: `findParents`, `:294-305`).
* `orig`: the summands of a unit are original terms, without names. -/
structure Plan.WF (P : Plan w) : Prop where
  name_lt : ∀ args k, P.nameOf args = some k → k < P.n
  unit : ∀ args k, P.nameOf args = some k →
    (nonNum args).Perm (P.M k) ∧ numSum args = P.c k
  parent_lt : ∀ k < P.n, ∀ p, P.parent k = some p → p < P.n
  rest : ∀ k < P.n, ∀ p, P.parent k = some p → (P.M k).Perm (P.M p ++ P.R k)
  smaller : ∀ k < P.n, ∀ p, P.parent k = some p →
    (P.M p).length < (P.M k).length ∨
    ((P.M p).length = (P.M k).length ∧ ∀ q, P.parent p = some q → (P.M q).length < (P.M p).length)
  orig : ∀ k < P.n, ∀ t ∈ P.M k, t.noNames = true

mutual
/-- `rewrite` (`SumNames.hh:371-407`): every named sum node becomes its name;
other nodes are rebuilt from their rewritten arguments. -/
def Plan.rw (P : Plan w) : Tm w → Tm w
  | .add args => match P.nameOf args with
      | some k => .name k
      | none => .add (P.rwL args)
  | .app f args => .app f (P.rwL args)
  | t => t
def Plan.rwL (P : Plan w) : List (Tm w) → List (Tm w)
  | [] => []
  | t :: ts => P.rw t :: P.rwL ts
end

/-- The summands a definition adds: `R k` below a parent, else `M k`. -/
def Plan.body (P : Plan w) (k : Nat) : List (Tm w) :=
  match P.parent k with
  | some _ => P.R k
  | none => P.M k

/-- `definition` (`SumNames.hh:346-368`): `def.P + (M - M_P) + (c - c_P)`
for a parent `P`, else the sum itself, the summands rewritten. -/
def Plan.definition (P : Plan w) (k : Nat) : Tm w :=
  match P.parent k with
  | some p => .add (.name p :: P.rwL (P.R k) ++ [.num (P.c k - P.c p)])
  | none => .add (P.rwL (P.M k) ++ [.num (P.c k)])

/-- The value of name `k`'s sum `Σ M k + c k` (no name occurs in `M k`). -/
def Plan.sumVal (P : Plan w) (ρ : Env w) (k : Nat) : BitVec w :=
  Tm.evalSum ρ (fun _ => 0) (P.M k) + P.c k

/-- The definitions hold (form `eq`). -/
def Plan.Defs (P : Plan w) (ρ : Env w) (δ : Nat → BitVec w) : Prop :=
  ∀ k < P.n, δ k = (P.definition k).eval ρ δ

/-- The definitions in the hidden form: `def.k ≤u t ∧ t ≤u def.k`. -/
def Plan.HiddenDefs (P : Plan w) (ρ : Env w) (δ : Nat → BitVec w) : Prop :=
  ∀ k < P.n, δ k ≤ (P.definition k).eval ρ δ ∧ (P.definition k).eval ρ δ ≤ δ k

/-! ## Sums -/

theorem evalSum_append (ρ : Env w) (δ : Nat → BitVec w) (l₁ l₂ : List (Tm w)) :
    Tm.evalSum ρ δ (l₁ ++ l₂) = Tm.evalSum ρ δ l₁ + Tm.evalSum ρ δ l₂ := by
  induction l₁ with
  | nil => simp [Tm.evalSum]
  | cons t ts ih => simp only [List.cons_append, Tm.evalSum, ih, BitVec.add_assoc]

theorem evalSum_perm (ρ : Env w) (δ : Nat → BitVec w) {l₁ l₂ : List (Tm w)}
    (h : l₁.Perm l₂) : Tm.evalSum ρ δ l₁ = Tm.evalSum ρ δ l₂ := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp only [Tm.evalSum, ih]
  | swap a b l =>
      simp only [Tm.evalSum]
      rw [← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm (b.eval ρ δ)]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- A sum is its non-numeral summands plus its numeral part. -/
theorem evalSum_split (ρ : Env w) (δ : Nat → BitVec w) (args : List (Tm w)) :
    Tm.evalSum ρ δ args = Tm.evalSum ρ δ (nonNum args) + numSum args := by
  induction args with
  | nil => simp [Tm.evalSum, nonNum, numSum]
  | cons t ts ih =>
      unfold nonNum at ih ⊢
      rw [List.filter_cons]
      generalize hF : List.filter (fun t => !t.isNum) ts = F at ih ⊢
      cases t <;> simp only [Tm.isNum, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false, Tm.evalSum, Tm.eval, numSum] <;> rw [ih] <;> grind

/-! ## Names do not matter where none occurs -/

mutual
theorem eval_congr (ρ : Env w) (δ δ' : Nat → BitVec w) :
    (t : Tm w) → (∀ j, t.mentions j = true → δ j = δ' j) → t.eval ρ δ = t.eval ρ δ'
  | .var _, _ => rfl
  | .name k, h => by simp only [Tm.eval]; exact h k (by simp [Tm.mentions])
  | .num _, _ => rfl
  | .add args, h => by
      simp only [Tm.eval]; exact evalSum_congr ρ δ δ' args (fun j hj => h j (by simpa [Tm.mentions]))
  | .app f args, h => by
      simp only [Tm.eval]
      rw [evalList_congr ρ δ δ' args (fun j hj => h j (by simpa [Tm.mentions]))]
theorem evalSum_congr (ρ : Env w) (δ δ' : Nat → BitVec w) :
    (ts : List (Tm w)) → (∀ j, Tm.mentionsL j ts = true → δ j = δ' j) →
      Tm.evalSum ρ δ ts = Tm.evalSum ρ δ' ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Tm.evalSum]
      rw [eval_congr ρ δ δ' t (fun j hj => h j (by simp [Tm.mentionsL, hj])),
        evalSum_congr ρ δ δ' ts (fun j hj => h j (by simp [Tm.mentionsL, hj]))]
theorem evalList_congr (ρ : Env w) (δ δ' : Nat → BitVec w) :
    (ts : List (Tm w)) → (∀ j, Tm.mentionsL j ts = true → δ j = δ' j) →
      Tm.evalList ρ δ ts = Tm.evalList ρ δ' ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Tm.evalList]
      rw [eval_congr ρ δ δ' t (fun j hj => h j (by simp [Tm.mentionsL, hj])),
        evalList_congr ρ δ δ' ts (fun j hj => h j (by simp [Tm.mentionsL, hj]))]
end

mutual
theorem mentions_of_noNames (j : Nat) : (t : Tm w) → t.noNames = true → t.mentions j = false
  | .var _, _ => rfl
  | .name _, h => by simp [Tm.noNames] at h
  | .num _, _ => rfl
  | .add args, h => by
      simp only [Tm.mentions]; exact mentionsL_of_noNames j args (by simpa [Tm.noNames] using h)
  | .app _ args, h => by
      simp only [Tm.mentions]; exact mentionsL_of_noNames j args (by simpa [Tm.noNames] using h)
theorem mentionsL_of_noNames (j : Nat) : (ts : List (Tm w)) → Tm.noNamesL ts = true →
    Tm.mentionsL j ts = false
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Tm.noNamesL, Bool.and_eq_true] at h
      simp [Tm.mentionsL, mentions_of_noNames j t h.1, mentionsL_of_noNames j ts h.2]
end

theorem eval_noNames (ρ : Env w) (δ δ' : Nat → BitVec w) (t : Tm w) (h : t.noNames = true) :
    t.eval ρ δ = t.eval ρ δ' :=
  eval_congr ρ δ δ' t (fun j hj => by simp [mentions_of_noNames j t h] at hj)

theorem evalSum_noNames (ρ : Env w) (δ δ' : Nat → BitVec w) (ts : List (Tm w))
    (h : Tm.noNamesL ts = true) : Tm.evalSum ρ δ ts = Tm.evalSum ρ δ' ts :=
  evalSum_congr ρ δ δ' ts (fun j hj => by simp [mentionsL_of_noNames j ts h] at hj)

theorem noNamesL_iff (ts : List (Tm w)) : Tm.noNamesL ts = true ↔ ∀ t ∈ ts, t.noNames = true := by
  induction ts with
  | nil => simp [Tm.noNamesL]
  | cons t ts ih => simp [Tm.noNamesL, ih]

/-! ## A1: exactness -/

section Exact
variable (P : Plan w) (hP : P.WF) (ρ : Env w)
include hP

set_option linter.unusedSectionVars false in
mutual
/-- The rewritten query, with each name set to its sum, is the query. -/
theorem rewrite_eval : (t : Tm w) → t.noNames = true →
    (P.rw t).eval ρ (P.sumVal ρ) = t.eval ρ (fun _ => 0)
  | .var _, _ => rfl
  | .name _, h => by simp [Tm.noNames] at h
  | .num _, _ => rfl
  | .add args, h => by
      have hl : Tm.noNamesL args = true := by simpa [Tm.noNames] using h
      simp only [Plan.rw]
      split
      · rename_i k hk
        obtain ⟨hperm, hc⟩ := hP.unit args k hk
        simp only [Tm.eval, Plan.sumVal]
        rw [← evalSum_perm ρ _ hperm, ← hc, ← evalSum_split]
      · simp only [Tm.eval]; exact rewriteSum_eval args hl
  | .app f args, h => by
      have hl : Tm.noNamesL args = true := by simpa [Tm.noNames] using h
      simp only [Plan.rw, Tm.eval]
      rw [rewriteList_eval args hl]
theorem rewriteSum_eval : (ts : List (Tm w)) → Tm.noNamesL ts = true →
    Tm.evalSum ρ (P.sumVal ρ) (P.rwL ts) = Tm.evalSum ρ (fun _ => 0) ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Tm.noNamesL, Bool.and_eq_true] at h
      simp only [Plan.rwL, Tm.evalSum, rewrite_eval t h.1, rewriteSum_eval ts h.2]
theorem rewriteList_eval : (ts : List (Tm w)) → Tm.noNamesL ts = true →
    Tm.evalList ρ (P.sumVal ρ) (P.rwL ts) = Tm.evalList ρ (fun _ => 0) ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Tm.noNamesL, Bool.and_eq_true] at h
      simp only [Plan.rwL, Tm.evalList, rewrite_eval t h.1, rewriteList_eval ts h.2]
end

theorem M_noNames {k : Nat} (hk : k < P.n) : Tm.noNamesL (P.M k) = true :=
  (noNamesL_iff _).mpr (hP.orig k hk)

theorem R_noNames {k p : Nat} (hk : k < P.n) (hp : P.parent k = some p) :
    Tm.noNamesL (P.R k) = true := by
  rw [noNamesL_iff]
  intro t ht
  exact hP.orig k hk t ((hP.rest k hk p hp).symm.subset (List.mem_append_right _ ht))

/-- **A1: exactness.** With every name set to its sum, the definition of
name `k` evaluates to its sum `Σ M k + c k`. -/
theorem definition_exact {k : Nat} (hk : k < P.n) :
    (P.definition k).eval ρ (P.sumVal ρ) = P.sumVal ρ k := by
  unfold Plan.definition
  split
  · rename_i p hp
    have hR := R_noNames P hP hk hp
    simp only [Tm.eval, Tm.evalSum, evalSum_append, rewriteSum_eval P hP ρ _ hR]
    simp only [Plan.sumVal]
    rw [evalSum_perm ρ _ (hP.rest k hk p hp), evalSum_append]
    grind
  · simp only [Tm.eval, evalSum_append, rewriteSum_eval P hP ρ _ (M_noNames P hP hk),
      Tm.evalSum, Plan.sumVal]
    grind

/-- `sumVal` satisfies the definitions. -/
theorem sumVal_defs : P.Defs ρ (P.sumVal ρ) :=
  fun _ hk => (definition_exact P hP ρ hk).symm

end Exact

/-! ## A2: well-foundedness -/

/-- Name `k`'s definition depends on name `j`: `j` is its parent, or occurs in
a summand it adds (after the rewrite). -/
def Plan.Dep (P : Plan w) (k j : Nat) : Prop :=
  k < P.n ∧ (P.parent k = some j ∨ ∃ t ∈ P.body k, (P.rw t).mentions j = true)

theorem depthL_mem {t : Tm w} {ts : List (Tm w)} (h : t ∈ ts) : t.depth ≤ Tm.depthL ts := by
  induction ts with
  | nil => cases h
  | cons s ss ih =>
      simp only [Tm.depthL]
      rcases List.mem_cons.mp h with h | h
      · subst h; omega
      · have := ih h; omega

theorem depthL_le {ts : List (Tm w)} {d : Nat} (h : ∀ t ∈ ts, t.depth ≤ d) : Tm.depthL ts ≤ d := by
  induction ts with
  | nil => simp [Tm.depthL]
  | cons s ss ih =>
      simp only [Tm.depthL]
      have h1 := h s (List.mem_cons_self ..)
      have h2 := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      omega

theorem depthL_subset {l₁ l₂ : List (Tm w)} (h : ∀ t ∈ l₁, t ∈ l₂) :
    Tm.depthL l₁ ≤ Tm.depthL l₂ :=
  depthL_le (fun t ht => depthL_mem (h t ht))

mutual
/-- A name in a rewritten original term comes from a named sum node inside
it, no deeper than the term. -/
theorem mentions_rw (P : Plan w) (j : Nat) : (t : Tm w) → t.noNames = true →
    (P.rw t).mentions j = true → ∃ args, P.nameOf args = some j ∧ Tm.depthL args < t.depth
  | .var _, _, h => by simp [Plan.rw, Tm.mentions] at h
  | .name _, hn, _ => by simp [Tm.noNames] at hn
  | .num _, _, h => by simp [Plan.rw, Tm.mentions] at h
  | .add args, hn, h => by
      have hl : Tm.noNamesL args = true := by simpa [Tm.noNames] using hn
      simp only [Plan.rw] at h
      split at h
      · rename_i k hk
        simp only [Tm.mentions, beq_iff_eq] at h
        subst h
        exact ⟨args, hk, by simp [Tm.depth]⟩
      · simp only [Tm.mentions] at h
        obtain ⟨a, ha, hd⟩ := mentionsL_rw P j args hl h
        exact ⟨a, ha, by simp only [Tm.depth]; omega⟩
  | .app _ args, hn, h => by
      have hl : Tm.noNamesL args = true := by simpa [Tm.noNames] using hn
      simp only [Plan.rw, Tm.mentions] at h
      obtain ⟨a, ha, hd⟩ := mentionsL_rw P j args hl h
      exact ⟨a, ha, by simp only [Tm.depth]; omega⟩
theorem mentionsL_rw (P : Plan w) (j : Nat) : (ts : List (Tm w)) → Tm.noNamesL ts = true →
    Tm.mentionsL j (P.rwL ts) = true → ∃ args, P.nameOf args = some j ∧ Tm.depthL args ≤ Tm.depthL ts
  | [], _, h => by simp [Plan.rwL, Tm.mentionsL] at h
  | t :: ts, hn, h => by
      simp only [Tm.noNamesL, Bool.and_eq_true] at hn
      simp only [Plan.rwL, Tm.mentionsL, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, ha, hd⟩ := mentions_rw P j t hn.1 h
        exact ⟨a, ha, by simp only [Tm.depthL]; omega⟩
      · obtain ⟨a, ha, hd⟩ := mentionsL_rw P j ts hn.2 h
        exact ⟨a, ha, by simp only [Tm.depthL]; omega⟩
end

/-- The rank of name `k`: the depth of its summands, then the size of its
multiset (doubled, plus one when its parent has a multiset of the same size). -/
def Plan.rank (P : Plan w) (k : Nat) : Nat × Nat :=
  (Tm.depthL (P.M k),
   2 * (P.M k).length +
     match P.parent k with
     | some p => if (P.M p).length = (P.M k).length then 1 else 0
     | none => 0)

/-- The lexicographic order on ranks. -/
abbrev rankRel : WellFoundedRelation (Nat × Nat) := Prod.lex Nat.lt_wfRel Nat.lt_wfRel

theorem depthL_nonNum (args : List (Tm w)) : Tm.depthL (nonNum args) ≤ Tm.depthL args :=
  depthL_subset (fun _ ht => (List.mem_filter.mp ht).1)

/-- Every dependency lowers the rank. -/
theorem dep_rank (P : Plan w) (hP : P.WF) {k j : Nat} (h : P.Dep k j) :
    rankRel.rel (P.rank j) (P.rank k) := by
  obtain ⟨hk, h⟩ := h
  rcases h with hp | ⟨t, ht, hm⟩
  · -- the parent: depth not larger; same depth, smaller second component
    have hperm := hP.rest k hk j hp
    have hd : Tm.depthL (P.M j) ≤ Tm.depthL (P.M k) :=
      depthL_subset (fun t ht => hperm.symm.subset (List.mem_append_left _ ht))
    have hlen := hperm.length_eq
    simp only [List.length_append] at hlen
    show Prod.Lex Nat.lt_wfRel.rel Nat.lt_wfRel.rel (P.rank j) (P.rank k)
    unfold Plan.rank
    rcases Nat.lt_or_eq_of_le hd with hd | hd
    · exact Prod.Lex.left _ _ hd
    · rw [hd]
      apply Prod.Lex.right
      show _ < _
      simp only [hp]
      rcases hP.smaller k hk j hp with hs | ⟨hs, hq⟩
      · have hne : ¬ (P.M j).length = (P.M k).length := by omega
        cases hpj : P.parent j with
        | none => simp only [hne, ite_false]; omega
        | some q => simp only [hne, ite_false]; split <;> omega
      · cases hpj : P.parent j with
        | none => simp only [hs, ite_true]; omega
        | some q =>
            have := hq q hpj
            simp only [hs, ite_true]; split <;> omega
  · -- a name in a summand: strictly smaller depth
    have hn : t.noNames = true := by
      unfold Plan.body at ht
      split at ht
      · rename_i p hp
        exact hP.orig k hk t ((hP.rest k hk p hp).symm.subset (List.mem_append_right _ ht))
      · exact hP.orig k hk t ht
    obtain ⟨args, ha, hd⟩ := mentions_rw P j t hn hm
    have hu := (hP.unit args j ha).1
    have h1 : Tm.depthL (P.M j) ≤ Tm.depthL args :=
      Nat.le_trans (depthL_subset (fun s hs => hu.symm.subset hs)) (depthL_nonNum args)
    have h2 : t.depth ≤ Tm.depthL (P.M k) := by
      unfold Plan.body at ht
      split at ht
      · rename_i p hp
        exact depthL_mem ((hP.rest k hk p hp).symm.subset (List.mem_append_right _ ht))
      · exact depthL_mem ht
    show Prod.Lex Nat.lt_wfRel.rel Nat.lt_wfRel.rel (P.rank j) (P.rank k)
    unfold Plan.rank
    exact Prod.Lex.left _ _ (by show _ < _; omega)

/-- **A2: well-foundedness.** The dependency of definitions (parent links and
names inside the added summands) has no infinite descending chain. -/
theorem dep_wf (P : Plan w) (hP : P.WF) : WellFounded (fun j k => P.Dep k j) :=
  Subrelation.wf (fun h => dep_rank P hP h) (invImage P.rank rankRel).wf

/-! ## A3: equisatisfiability with a unique witness -/

section Equisat
variable (P : Plan w) (hP : P.WF) (ρ : Env w)
include hP

omit hP in
theorem mentions_definition {k j : Nat} (hk : k < P.n)
    (h : (P.definition k).mentions j = true) : P.Dep k j := by
  refine ⟨hk, ?_⟩
  unfold Plan.definition at h
  have hrw : ∀ ts : List (Tm w), Tm.mentionsL j (P.rwL ts) = true →
      ∃ t ∈ ts, (P.rw t).mentions j = true := by
    intro ts
    induction ts with
    | nil => simp [Plan.rwL, Tm.mentionsL]
    | cons t ts ih =>
        simp only [Plan.rwL, Tm.mentionsL, Bool.or_eq_true]
        rintro (h | h)
        · exact ⟨t, List.mem_cons_self .., h⟩
        · obtain ⟨s, hs, hm⟩ := ih h; exact ⟨s, List.mem_cons_of_mem _ hs, hm⟩
  have happ : ∀ (l : List (Tm w)) (x : Tm w), x.mentions j = false →
      Tm.mentionsL j (l ++ [x]) = true → Tm.mentionsL j l = true := by
    intro l x hx
    induction l with
    | nil => simp [Tm.mentionsL, hx]
    | cons t ts ih =>
        simp only [List.cons_append, Tm.mentionsL, Bool.or_eq_true]
        rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih h)
  split at h
  · rename_i p hp
    simp only [Tm.mentions, List.cons_append, Tm.mentionsL, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · subst h; exact Or.inl hp
    · right
      obtain ⟨t, ht, hm⟩ := hrw _ (happ _ _ rfl h)
      exact ⟨t, by simp [Plan.body, hp, ht], hm⟩
  · rename_i hp
    simp only [Tm.mentions] at h
    right
    obtain ⟨t, ht, hm⟩ := hrw _ (happ _ _ rfl h)
    exact ⟨t, by simp [Plan.body, hp, ht], hm⟩

/-- **A3, the witness is unique**: any values of the names that satisfy the
definitions are the sums. -/
theorem defs_unique (δ : Nat → BitVec w) (hd : P.Defs ρ δ) : ∀ k < P.n, δ k = P.sumVal ρ k := by
  intro k
  induction k using (dep_wf P hP).induction with
  | _ k ih =>
      intro hk
      rw [hd k hk, ← definition_exact P hP ρ hk]
      apply eval_congr
      intro j hj
      have hdep := mentions_definition P hk hj
      have hj' : j < P.n := by
        rcases hdep.2 with hp | ⟨t, ht, hm⟩
        · exact hP.parent_lt k hk j hp
        · have hn : t.noNames = true := by
            unfold Plan.body at ht
            split at ht
            · rename_i p hp
              exact hP.orig k hk t ((hP.rest k hk p hp).symm.subset (List.mem_append_right _ ht))
            · exact hP.orig k hk t ht
          obtain ⟨args, ha, _⟩ := mentions_rw P j t hn hm
          exact hP.name_lt args j ha
      exact ih j hdep hj'

theorem rw_mentions_lt {t : Tm w} (hn : t.noNames = true) {j : Nat}
    (h : (P.rw t).mentions j = true) : j < P.n := by
  obtain ⟨args, ha, _⟩ := mentions_rw P j t hn h
  exact hP.name_lt args j ha

/-- **A3: equisatisfiability.** For any property `Φ` of the query's value, the
named query with the definitions is satisfiable (over the names) iff the
query satisfies `Φ`. -/
theorem equisat (q : Tm w) (hq : q.noNames = true) (Φ : BitVec w → Prop) :
    (∃ δ, Φ ((P.rw q).eval ρ δ) ∧ P.Defs ρ δ) ↔ Φ (q.eval ρ (fun _ => 0)) := by
  constructor
  · rintro ⟨δ, hΦ, hd⟩
    have : (P.rw q).eval ρ δ = (P.rw q).eval ρ (P.sumVal ρ) :=
      eval_congr ρ _ _ _ (fun j hj => defs_unique P hP ρ δ hd j (rw_mentions_lt P hP hq hj))
    rwa [this, rewrite_eval P hP ρ q hq] at hΦ
  · intro hΦ
    exact ⟨P.sumVal ρ, by rwa [rewrite_eval P hP ρ q hq], sumVal_defs P hP ρ⟩

end Equisat

/-! ## A4: the hidden form -/

/-- **A4.** `bvule` is antisymmetric: `a ≤u b ∧ b ≤u a ↔ a = b`, for every
width, `w = 0` included (one value). -/
theorem hidden_iff {w : Nat} (a b : BitVec w) : (a ≤ b ∧ b ≤ a) ↔ a = b := by
  constructor
  · rintro ⟨h₁, h₂⟩; exact BitVec.le_antisymm h₁ h₂
  · rintro rfl; exact ⟨BitVec.le_refl a, BitVec.le_refl a⟩

theorem hiddenDefs_iff (P : Plan w) (ρ : Env w) (δ : Nat → BitVec w) :
    P.HiddenDefs ρ δ ↔ P.Defs ρ δ := by
  simp only [Plan.HiddenDefs, Plan.Defs, hidden_iff]

/-- **A3 for the hidden form** (A3 with A4). -/
theorem equisat_hidden (P : Plan w) (hP : P.WF) (ρ : Env w) (q : Tm w) (hq : q.noNames = true)
    (Φ : BitVec w → Prop) :
    (∃ δ, Φ ((P.rw q).eval ρ δ) ∧ P.HiddenDefs ρ δ) ↔ Φ (q.eval ρ (fun _ => 0)) := by
  simp only [hiddenDefs_iff]; exact equisat P hP ρ q hq Φ

/-! ## A5: the nest form -/

mutual
/-- Replace names `k < n` by `σ k`. -/
def Tm.subst (n : Nat) (σ : Nat → Tm w) : Tm w → Tm w
  | .name k => if k < n then σ k else .name k
  | .add args => .add (Tm.substL n σ args)
  | .app f args => .app f (Tm.substL n σ args)
  | t => t
def Tm.substL (n : Nat) (σ : Nat → Tm w) : List (Tm w) → List (Tm w)
  | [] => []
  | t :: ts => t.subst n σ :: Tm.substL n σ ts
end

/-- The nest form with fuel `f`: names replaced by their definitions `f` times. -/
def Plan.expand (P : Plan w) : Nat → Tm w → Tm w
  | 0, t => t
  | f + 1, t => t.subst P.n (fun k => P.expand f (P.definition k))

mutual
theorem eval_subst (ρ : Env w) (δ : Nat → BitVec w) (n : Nat) (σ : Nat → Tm w)
    (hσ : ∀ k < n, (σ k).eval ρ δ = δ k) :
    (t : Tm w) → (t.subst n σ).eval ρ δ = t.eval ρ δ
  | .var _ => rfl
  | .name k => by
      simp only [Tm.subst]; split
      · rename_i hk; simp only [Tm.eval]; exact hσ k hk
      · rfl
  | .num _ => rfl
  | .add args => by simp only [Tm.subst, Tm.eval]; exact evalSum_subst ρ δ n σ hσ args
  | .app f args => by simp only [Tm.subst, Tm.eval]; rw [evalList_subst ρ δ n σ hσ args]
theorem evalSum_subst (ρ : Env w) (δ : Nat → BitVec w) (n : Nat) (σ : Nat → Tm w)
    (hσ : ∀ k < n, (σ k).eval ρ δ = δ k) :
    (ts : List (Tm w)) → Tm.evalSum ρ δ (Tm.substL n σ ts) = Tm.evalSum ρ δ ts
  | [] => rfl
  | t :: ts => by
      simp only [Tm.substL, Tm.evalSum, eval_subst ρ δ n σ hσ t, evalSum_subst ρ δ n σ hσ ts]
theorem evalList_subst (ρ : Env w) (δ : Nat → BitVec w) (n : Nat) (σ : Nat → Tm w)
    (hσ : ∀ k < n, (σ k).eval ρ δ = δ k) :
    (ts : List (Tm w)) → Tm.evalList ρ δ (Tm.substL n σ ts) = Tm.evalList ρ δ ts
  | [] => rfl
  | t :: ts => by
      simp only [Tm.substL, Tm.evalList, eval_subst ρ δ n σ hσ t, evalList_subst ρ δ n σ hσ ts]
end

theorem expand_eval (P : Plan w) (hP : P.WF) (ρ : Env w) :
    ∀ (f : Nat) (t : Tm w), (P.expand f t).eval ρ (P.sumVal ρ) = t.eval ρ (P.sumVal ρ) := by
  intro f
  induction f with
  | zero => intro t; rfl
  | succ f ih =>
      intro t
      simp only [Plan.expand]
      apply eval_subst
      intro k hk
      rw [ih]; exact definition_exact P hP ρ hk

/-- **A5: the nest form is exact.** For every fuel, the rewritten query with
names replaced by their definitions evaluates (names at their sums) to the
query. -/
theorem nest_exact (P : Plan w) (hP : P.WF) (ρ : Env w) (q : Tm w) (hq : q.noNames = true)
    (f : Nat) : (P.expand f (P.rw q)).eval ρ (P.sumVal ρ) = q.eval ρ (fun _ => 0) := by
  rw [expand_eval P hP ρ, rewrite_eval P hP ρ q hq]

/-- **A5, closed form.** A nest form without names (what the C++ emits) has
the query's value under any values of the names: `⟦nest(q)⟧ ρ = ⟦q⟧ ρ`. -/
theorem nest_exact_closed (P : Plan w) (hP : P.WF) (ρ : Env w) (q : Tm w) (hq : q.noNames = true)
    (f : Nat) (hc : (P.expand f (P.rw q)).noNames = true) (δ : Nat → BitVec w) :
    (P.expand f (P.rw q)).eval ρ δ = q.eval ρ (fun _ => 0) := by
  rw [eval_noNames ρ δ (P.sumVal ρ) _ hc, nest_exact P hP ρ q hq f]

end SeaM.VCDefs.Sums
