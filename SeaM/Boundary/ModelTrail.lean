-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Syntax

/-! # Top-level definitions of constants eliminated into a model trail

sea-mlir 15538fc (the code of v0.6.1, cfe9cc3; its line numbers moved),
`--vc-fold-top-eqs`, second step:
`TopConstEliminator::eliminate` (`lib/VC/FoldTopEqs.cpp:301-338`), run on the
query after the Ackermann lowering (`tools/sea-vc/sea-vc.cpp:8344-8349`,
counted in `vc.model-trail`). The query is a conjunction (`conjuncts`,
`FoldTopEqs.cpp:29-46`). A conjunct that defines constants as constant values
(`definitions`, `:280-298`) leaves the query: a Boolean constant `b`
(`b := true`), `not b` (`b := false`), or `t = c` with `c` a numeral and `t` a
constant, a numeral equal to `c`, or a concatenation of such parts
(`constParts`, `:249-278`). Each new definition goes to the trail; every kept
conjunct has every definition so far substituted (`substMap`, `:329-330`); the
rounds repeat until no conjunct is a definition. A definition of a constant that
the trail already holds with another value is not one: the conjunct is kept and
becomes false (`:309-321`). A model of the result is extended by the trail
(`TrailModel::eval` evaluates `image(e)`, the term with every definition
substituted, `include/sea/VC/FoldTopEqs.h:206-224`, `FoldTopEqs.cpp:340-342`;
used at `sea-vc.cpp:10205-10211`).

The model works on `Target`, the solver-side terms after the Ackermann
lowering, and a query is a list of Boolean conjuncts (`Conj`).

* `Target.substVars` substitutes a term for every variable; `eval_substVars`
  is the substitution lemma. `Trail.subst` substitutes the trail's values, and
  `Trail.eval_subst` says it is evaluating in the extended environment
  `Trail.extend` (the trail model).
* `defsOf` recognizes the definitions; `defsOf_sound`: the conjunct holds iff
  every definition it makes holds.
* `ElimInv Q₀ D Q`: every model of the original `Q₀` satisfies the trail `D`
  and `Q`, and every model of `Q` extended by `D` satisfies `Q₀`. It holds at
  the start (`ElimInv.init`) and after each round (`ElimInv.round`); it gives
  equisatisfiability and the model extension (`ElimInv.sat_iff`,
  `ElimInv.extend_models`, `ElimInv.image`).

The C++ rounds are an instance of `ElimInv.round` with these arguments: the
conjuncts of the round's query split into the kept and the dropped ones; each
dropped conjunct's definitions agree with the trail after the round (the C++
check at `:312-317` with the map `defs` and the order of `emplace`, `:322-326`);
each new trail entry comes from a dropped conjunct (`:322-326`); the next query
is the kept conjuncts with the whole trail substituted (`:329-331`). Not
modelled: the flattening and deduplication of `conjuncts`, `boolop::land`, the
hash-consed node identity, and the search itself (which conjuncts are taken is
the round's argument). The first step, `TopEqFolder::fold` with `keep()`
(`lib/VC/FoldTopEqs.cpp:438-508` at cfe9cc3, `:487-580` at a8ea692), is modelled in
`SeaM.Boundary.FoldTopEqs`; `eliminate` does not use it. -/
namespace SeaM.Boundary

open SeaM

variable {n : Nat}

/-! ## Substitution of every variable -/

/-- `t` with every variable `x` of sort `s` replaced by `f s x`. -/
def _root_.SeaM.Target.substVars (f : (s : Ty) → Nat → Target n s) :
    {s : Ty} → Target n s → Target n s
  | _, .var s x => f s x
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite (c.substVars f) (t.substVars f) (e.substVars f)
  | _, .eq a b => .eq (a.substVars f) (b.substVars f)
  | _, .ne a b => .ne (a.substVars f) (b.substVars f)
  | _, .boolNe a b => .boolNe (a.substVars f) (b.substVars f)
  | _, .boolNot a => .boolNot (a.substVars f)
  | _, .boolAnd a b => .boolAnd (a.substVars f) (b.substVars f)
  | _, .boolOr a b => .boolOr (a.substVars f) (b.substVars f)
  | _, .boolImpl a b => .boolImpl (a.substVars f) (b.substVars f)
  | _, .boolEq a b => .boolEq (a.substVars f) (b.substVars f)
  | _, .ult a b => .ult (a.substVars f) (b.substVars f)
  | _, .add a b => .add (a.substVars f) (b.substVars f)
  | _, .sub a b => .sub (a.substVars f) (b.substVars f)
  | _, .mul a b => .mul (a.substVars f) (b.substVars f)
  | _, .bvAnd a b => .bvAnd (a.substVars f) (b.substVars f)
  | _, .bvOr a b => .bvOr (a.substVars f) (b.substVars f)
  | _, .bvXor a b => .bvXor (a.substVars f) (b.substVars f)
  | _, .udiv a b => .udiv (a.substVars f) (b.substVars f)
  | _, .sdiv a b => .sdiv (a.substVars f) (b.substVars f)
  | _, .urem a b => .urem (a.substVars f) (b.substVars f)
  | _, .srem a b => .srem (a.substVars f) (b.substVars f)
  | _, .shl a b => .shl (a.substVars f) (b.substVars f)
  | _, .lshr a b => .lshr (a.substVars f) (b.substVars f)
  | _, .ashr a b => .ashr (a.substVars f) (b.substVars f)
  | _, .sext k v => .sext k (v.substVars f)
  | _, .zext k v => .zext k (v.substVars f)
  | _, .ule a b => .ule (a.substVars f) (b.substVars f)
  | _, .ugt a b => .ugt (a.substVars f) (b.substVars f)
  | _, .uge a b => .uge (a.substVars f) (b.substVars f)
  | _, .slt a b => .slt (a.substVars f) (b.substVars f)
  | _, .sle a b => .sle (a.substVars f) (b.substVars f)
  | _, .sgt a b => .sgt (a.substVars f) (b.substVars f)
  | _, .sge a b => .sge (a.substVars f) (b.substVars f)
  | _, .umulNoOverflow a b => .umulNoOverflow (a.substVars f) (b.substVars f)
  | _, .smulNoOverflow a b => .smulNoOverflow (a.substVars f) (b.substVars f)
  | _, .smulNoUnderflow a b => .smulNoUnderflow (a.substVars f) (b.substVars f)
  | _, .extract s l v => .extract s l (v.substVars f)
  | _, .concat a b => .concat (a.substVars f) (b.substVars f)
  | _, .cast h v => .cast h (v.substVars f)
  | _, .constMem v => .constMem (v.substVars f)
  | _, .select m a => .select (m.substVars f) (a.substVars f)
  | _, .store m a v => .store (m.substVars f) (a.substVars f) (v.substVars f)

/-- **Substitution lemma**: substituting `f` is evaluating with each variable
bound to the value of its replacement. -/
theorem _root_.SeaM.Target.eval_substVars (f : (s : Ty) → Nat → Target n s) (ρ : Env n)
    {s : Ty} (t : Target n s) :
    (t.substVars f).eval ρ = t.eval (fun s x => (f s x).eval ρ) := by
  induction t with
  | var s x => rfl
  | _ => simp_all [Target.substVars, Target.eval]

/-! ## The trail -/

/-- One trail entry (`TrailEntry`, `FoldTopEqs.h:174-178`): constant `name` of
the sort is the value. Only Boolean and bit-vector constants are defined. -/
inductive TrailDef where
  | bool (name : Nat) (value : Bool)
  | bv (bits name : Nat) (value : BitVec bits)
  deriving DecidableEq

/-- The trail in order of elimination; a lookup takes the first entry of a
constant (the C++ map `defs` holds one per constant). -/
abbrev Trail := List TrailDef

/-- The value of Boolean constant `x` in the trail. -/
def Trail.boolVal? : Trail → Nat → Option Bool
  | [], _ => none
  | .bool x b :: D, y => if y = x then some b else boolVal? D y
  | .bv _ _ _ :: D, y => boolVal? D y

/-- The value of bit-vector constant `x` of width `w` in the trail. -/
def Trail.bvVal? : Trail → (w : Nat) → Nat → Option (BitVec w)
  | [], _, _ => none
  | .bool _ _ :: D, w, y => bvVal? D w y
  | .bv w' x v :: D, w, y => if h : w' = w ∧ y = x then some (v.cast h.1) else bvVal? D w y

/-- The trail model: `ρ` with every trail constant bound to its value. -/
def Trail.extend (D : Trail) (ρ : Env n) : Env n
  | .bool, x => (D.boolVal? x).getD (ρ .bool x)
  | .bv w, x => (D.bvVal? w x).getD (ρ (.bv w) x)
  | .memory, x => ρ .memory x

/-- The replacement of a variable: its trail value as a literal, else itself. -/
def Trail.substVar (D : Trail) : (s : Ty) → Nat → Target n s
  | .bool, x => match D.boolVal? x with
    | some b => .bool b
    | none => .var .bool x
  | .bv w, x => match D.bvVal? w x with
    | some v => .bv v
    | none => .var (.bv w) x
  | .memory, x => .var .memory x

/-- `image(e)` (`FoldTopEqs.cpp:340-342`): every trail constant replaced by its
value. -/
def Trail.subst (D : Trail) {s : Ty} (t : Target n s) : Target n s :=
  t.substVars (Trail.substVar D)

theorem Trail.eval_substVar (D : Trail) (ρ : Env n) :
    (fun s x => (Trail.substVar (n := n) D s x).eval ρ) = D.extend ρ := by
  funext s x
  cases s with
  | bool => simp only [substVar, extend]; split <;> simp_all [Target.eval]
  | bv w => simp only [substVar, extend]; split <;> simp_all [Target.eval]
  | memory => rfl

/-- **The trail model** (`TrailModel::eval`): evaluating `image(e)` in a model
is evaluating `e` in the model extended by the trail. -/
theorem Trail.eval_subst (D : Trail) (ρ : Env n) {s : Ty} (t : Target n s) :
    (D.subst t).eval ρ = t.eval (D.extend ρ) := by
  rw [subst, Target.eval_substVars, Trail.eval_substVar]

/-- The entry holds in `ρ`. -/
def TrailDef.Holds (ρ : Env n) : TrailDef → Prop
  | .bool x b => ρ .bool x = b
  | .bv w x v => ρ (.bv w) x = v

/-- The trail's lookup gives the entry's value (the C++ check that a definition
agrees with the map `defs`). -/
def TrailDef.Agrees (D : Trail) : TrailDef → Prop
  | .bool x b => D.boolVal? x = some b
  | .bv w x v => D.bvVal? w x = some v

theorem TrailDef.Agrees.holds {D : Trail} {d : TrailDef} (h : d.Agrees D) (ρ : Env n) :
    d.Holds (D.extend ρ) := by
  cases d <;> simp_all [Agrees, Holds, Trail.extend]

theorem Trail.boolVal?_mem {D : Trail} {x : Nat} {b : Bool} (h : D.boolVal? x = some b) :
    TrailDef.bool x b ∈ D := by
  induction D with
  | nil => simp [boolVal?] at h
  | cons d D ih =>
    cases d with
    | bool y c =>
      simp only [boolVal?] at h
      split at h
      · cases h; subst_vars; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | bv => exact List.mem_cons_of_mem _ (ih h)

theorem Trail.bvVal?_mem {D : Trail} {w x : Nat} {v : BitVec w} (h : D.bvVal? w x = some v) :
    TrailDef.bv w x v ∈ D := by
  induction D with
  | nil => simp [bvVal?] at h
  | cons d D ih =>
    cases d with
    | bool => exact List.mem_cons_of_mem _ (ih h)
    | bv w' y c =>
      simp only [bvVal?] at h
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- A model that satisfies every trail entry is its own extension. -/
theorem Trail.extend_of_holds {D : Trail} {ρ : Env n} (h : ∀ d ∈ D, d.Holds ρ) :
    D.extend ρ = ρ := by
  funext s x
  cases s with
  | bool =>
    simp only [extend]
    cases hb : D.boolVal? x with
    | none => rfl
    | some b => exact (h _ (boolVal?_mem hb)).symm
  | bv w =>
    simp only [extend]
    cases hb : D.bvVal? w x with
    | none => rfl
    | some v => exact (h _ (bvVal?_mem hb)).symm
  | memory => rfl

theorem Trail.extend_extend (D : Trail) (ρ : Env n) : D.extend (D.extend ρ) = D.extend ρ := by
  funext s x
  cases s with
  | bool => simp only [extend]; cases D.boolVal? x <;> rfl
  | bv w => simp only [extend]; cases D.bvVal? w x <;> rfl
  | memory => rfl

theorem Trail.boolVal?_append (D E : Trail) (x : Nat) :
    (D ++ E).boolVal? x = (D.boolVal? x).or (E.boolVal? x) := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    cases d with
    | bool y b => simp only [List.cons_append, boolVal?]; split <;> simp_all
    | bv => simp only [List.cons_append, boolVal?, ih]

theorem Trail.bvVal?_append (D E : Trail) (w x : Nat) :
    (D ++ E).bvVal? w x = (D.bvVal? w x).or (E.bvVal? w x) := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    cases d with
    | bool => simp only [List.cons_append, bvVal?, ih]
    | bv w' y v => simp only [List.cons_append, bvVal?]; split <;> simp_all

/-- Extending by `D ++ E` is extending by `E`, then by `D`: the values are
constants, so the order of the trail does not matter for a lookup that finds
one entry. -/
theorem Trail.extend_append (D E : Trail) (ρ : Env n) :
    (D ++ E).extend ρ = D.extend (E.extend ρ) := by
  funext s x
  cases s with
  | bool => simp only [extend, boolVal?_append]; cases D.boolVal? x <;> rfl
  | bv w => simp only [extend, bvVal?_append]; cases D.bvVal? w x <;> rfl
  | memory => rfl

/-! ## Definitions -/

/-- The literal value of a numeral (`isNumeral`, `FoldTopEqs.cpp:48`). -/
def numeral? : {w : Nat} → Target n (.bv w) → Option (BitVec w)
  | _, .bv v => some v
  | _, _ => none

theorem eq_of_numeral? {w : Nat} {t : Target n (.bv w)} {c : BitVec w}
    (h : numeral? t = some c) (ρ : Env n) : t.eval ρ = c := by
  unfold numeral? at h
  split at h
  · cases h; rfl
  · cases h

/-- `constParts` (`FoldTopEqs.cpp:249-278`): `t = c` as definitions of
constants, `t` a constant, a numeral equal to `c`, or a concatenation of such
parts (the C++ concatenation is n-ary; here it is binary and nests). -/
def constParts : {w : Nat} → Target n (.bv w) → BitVec w → Option Trail
  | w, .var _ x, c => some [.bv w x c]
  | _, .bv v, c => if v = c then some [] else none
  | _, .concat (hi := hi) (lo := lo) a b, c =>
    match constParts a (c.extractLsb' lo hi), constParts b (c.extractLsb' 0 lo) with
    | some da, some db => some (da ++ db)
    | _, _ => none
  | _, _, _ => none

/-- `definitions` (`FoldTopEqs.cpp:280-298`): the trail entries a conjunct
makes, if it is a definition. -/
def defsOf : Target n .bool → Option Trail
  | .var _ x => some [.bool x true]
  | .boolNot (.var _ x) => some [.bool x false]
  | .eq t v =>
    match numeral? t, numeral? v with
    | none, some c => constParts t c
    | some c, none => constParts v c
    | _, _ => none
  | _ => none

theorem append_eq_iff {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) (c : BitVec (hi + lo)) :
    a ++ b = c ↔ a = c.extractLsb' lo hi ∧ b = c.extractLsb' 0 lo := by
  constructor
  · rintro rfl
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp [BitVec.getLsbD_append, hi']
    · apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp [BitVec.getLsbD_append, hi']
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp

theorem constParts_sound : ∀ {w : Nat} (t : Target n (.bv w)) (c : BitVec w) (ds : Trail),
    constParts t c = some ds → ∀ ρ : Env n, (t.eval ρ = c ↔ ∀ d ∈ ds, d.Holds ρ)
  | _, .var _ x, c, ds, h, ρ => by
    simp only [constParts, Option.some.injEq] at h
    subst h
    simp [TrailDef.Holds, Target.eval]
  | _, .bv v, c, ds, h, ρ => by
    simp only [constParts] at h
    split at h
    · cases h; simp_all [Target.eval]
    · cases h
  | _, .concat (hi := hi) (lo := lo) a b, c, ds, h, ρ => by
    simp only [constParts] at h
    split at h
    · rename_i da db ha hb
      cases h
      have iha := constParts_sound a _ da ha ρ
      have ihb := constParts_sound b _ db hb ρ
      simp only [Target.eval, append_eq_iff, iha, ihb, List.mem_append]
      constructor
      · rintro ⟨h1, h2⟩ d (hd | hd)
        · exact h1 d hd
        · exact h2 d hd
      · intro h; exact ⟨fun d hd => h d (Or.inl hd), fun d hd => h d (Or.inr hd)⟩
    · cases h
  | _, .ite _ _ _, _, _, h, _ => by simp [constParts] at h
  | _, .add _ _, _, _, h, _ => by simp [constParts] at h
  | _, .sub _ _, _, _, h, _ => by simp [constParts] at h
  | _, .mul _ _, _, _, h, _ => by simp [constParts] at h
  | _, .bvAnd _ _, _, _, h, _ => by simp [constParts] at h
  | _, .bvOr _ _, _, _, h, _ => by simp [constParts] at h
  | _, .bvXor _ _, _, _, h, _ => by simp [constParts] at h
  | _, .udiv _ _, _, _, h, _ => by simp [constParts] at h
  | _, .sdiv _ _, _, _, h, _ => by simp [constParts] at h
  | _, .urem _ _, _, _, h, _ => by simp [constParts] at h
  | _, .srem _ _, _, _, h, _ => by simp [constParts] at h
  | _, .shl _ _, _, _, h, _ => by simp [constParts] at h
  | _, .lshr _ _, _, _, h, _ => by simp [constParts] at h
  | _, .ashr _ _, _, _, h, _ => by simp [constParts] at h
  | _, .sext _ _, _, _, h, _ => by rw [constParts.eq_def] at h; simp at h
  | _, .zext _ _, _, _, h, _ => by rw [constParts.eq_def] at h; simp at h
  | _, .extract _ _ _, _, _, h, _ => by simp [constParts] at h
  | _, .cast _ _, _, _, h, _ => by simp [constParts] at h
  | _, .select _ _, _, _, h, _ => by rw [constParts.eq_def] at h; simp at h

/-- A definition conjunct holds exactly when every entry it makes holds. -/
theorem defsOf_sound (c : Target n .bool) (ds : Trail) (h : defsOf c = some ds) (ρ : Env n) :
    c.eval ρ = true ↔ ∀ d ∈ ds, d.Holds ρ := by
  unfold defsOf at h
  split at h
  · cases h
    show ρ .bool _ = true ↔ _
    simp [TrailDef.Holds]
  · cases h
    show (!ρ .bool _) = true ↔ _
    simp [TrailDef.Holds]
  · rename_i t v
    split at h
    · rename_i c' _ hv
      rw [← constParts_sound t c' ds h ρ]
      show (t.eval ρ == v.eval ρ) = true ↔ _
      rw [eq_of_numeral? hv ρ, beq_iff_eq]
    · rename_i c' ht _
      rw [← constParts_sound v c' ds h ρ]
      show (t.eval ρ == v.eval ρ) = true ↔ _
      rw [eq_of_numeral? ht ρ, beq_iff_eq, eq_comm]
    · cases h
  · cases h

/-! ## Eliminating definitions -/

/-- A conjunction of Boolean conjuncts holds (`conjuncts`, `boolop::land`). -/
def Conj.Holds (ρ : Env n) (Q : List (Target n .bool)) : Prop :=
  ∀ c ∈ Q, c.eval ρ = true

/-- The invariant of `eliminate` between the original query `Q₀`, the trail `D`
and the current query `Q`: every model of `Q₀` satisfies `D` and `Q`, and every
model of `Q` extended by `D` satisfies `Q₀`. -/
def ElimInv (Q₀ : List (Target n .bool)) (D : Trail) (Q : List (Target n .bool)) : Prop :=
  (∀ ρ, Conj.Holds ρ Q₀ → (∀ d ∈ D, d.Holds ρ) ∧ Conj.Holds ρ Q) ∧
  (∀ ρ, Conj.Holds ρ Q → Conj.Holds (D.extend ρ) Q₀)

theorem Trail.extend_nil (ρ : Env n) : Trail.extend [] ρ = ρ :=
  Trail.extend_of_holds (by simp)

/-- Before the first round: an empty trail. -/
theorem ElimInv.init (Q₀ : List (Target n .bool)) : ElimInv Q₀ [] Q₀ :=
  ⟨fun _ h => ⟨by simp, h⟩, fun ρ h => by rw [Trail.extend_nil]; exact h⟩

/-- **One round of `eliminate`** (`FoldTopEqs.cpp:303-335`). The conjuncts of
`Q` are kept or dropped; each dropped conjunct is a definition whose entries
agree with the trail after the round, `D ++ Δ`; each new entry `Δ` comes from a
dropped conjunct; the next query is the kept conjuncts with the whole trail
substituted. -/
theorem ElimInv.round {Q₀ Q kept dropped : List (Target n .bool)} {D Δ : Trail}
    (hinv : ElimInv Q₀ D Q)
    (hsplit : ∀ c ∈ Q, c ∈ kept ∨ c ∈ dropped)
    (hkept : ∀ c ∈ kept, c ∈ Q) (hdropped : ∀ c ∈ dropped, c ∈ Q)
    (hdef : ∀ c ∈ dropped, ∃ ds, defsOf c = some ds ∧ ∀ d ∈ ds, d.Agrees (D ++ Δ))
    (hnew : ∀ d ∈ Δ, ∃ c ∈ dropped, ∃ ds, defsOf c = some ds ∧ d ∈ ds) :
    ElimInv Q₀ (D ++ Δ) (kept.map (Trail.subst (D ++ Δ))) := by
  constructor
  · intro ρ h0
    obtain ⟨hD, hQ⟩ := hinv.1 ρ h0
    have hall : ∀ d ∈ D ++ Δ, d.Holds ρ := by
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hD d hd
      · obtain ⟨c, hc, ds, hds, hdin⟩ := hnew d hd
        exact (defsOf_sound c ds hds ρ).mp (hQ c (hdropped c hc)) d hdin
    refine ⟨hall, ?_⟩
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [Trail.eval_subst, Trail.extend_of_holds hall]
    exact hQ c (hkept c hc)
  · intro ρ h
    have hext : D.extend ((D ++ Δ).extend ρ) = (D ++ Δ).extend ρ := by
      rw [Trail.extend_append, Trail.extend_extend]
    rw [← hext]
    apply hinv.2
    intro c hc
    rcases hsplit c hc with hk | hd
    · have := h _ (List.mem_map.mpr ⟨c, hk, rfl⟩)
      rwa [Trail.eval_subst] at this
    · obtain ⟨ds, hds, hag⟩ := hdef c hd
      exact (defsOf_sound c ds hds _).mpr fun d hd' => (hag d hd').holds ρ

/-- **Equisatisfiable**: the query after the eliminations is satisfiable exactly
when the original is. -/
theorem ElimInv.sat_iff {Q₀ Q : List (Target n .bool)} {D : Trail} (h : ElimInv Q₀ D Q) :
    (∃ ρ : Env n, Conj.Holds ρ Q₀) ↔ (∃ ρ : Env n, Conj.Holds ρ Q) :=
  ⟨fun ⟨ρ, hρ⟩ => ⟨ρ, (h.1 ρ hρ).2⟩, fun ⟨ρ, hρ⟩ => ⟨D.extend ρ, h.2 ρ hρ⟩⟩

/-- **Models extend through the trail**: a model of the result, extended by the
trail, is a model of the original query. -/
theorem ElimInv.extend_models {Q₀ Q : List (Target n .bool)} {D : Trail} (h : ElimInv Q₀ D Q)
    (ρ : Env n) (hρ : Conj.Holds ρ Q) : Conj.Holds (D.extend ρ) Q₀ :=
  h.2 ρ hρ

/-- The trail model evaluates every term of the original query as `image`
does: a model of the result, read through `TrailModel`, satisfies the original
query. -/
theorem ElimInv.image {Q₀ Q : List (Target n .bool)} {D : Trail} (h : ElimInv Q₀ D Q)
    (ρ : Env n) (hρ : Conj.Holds ρ Q) : ∀ c ∈ Q₀, (D.subst c).eval ρ = true := by
  intro c hc
  rw [Trail.eval_subst]
  exact h.2 ρ hρ c hc

end SeaM.Boundary
