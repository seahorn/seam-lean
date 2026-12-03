-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Canon
import SeaM.Pointer.Decide.CancelSum
import SeaM.Pointer.Decide.Congruent
import SeaM.Target.ScalarFold

/-! # The bit-vector normalizers as folds of the AC rules

The matchers and certificates of `SeaM.Pointer.Decide` take two normalizers as
parameters, each with a value obligation:

* `ac`, the C++ `bvnorm::Rules::ac` (sea-mlir cfe9cc3,
  `include/sea/Expr/BvRules.hh:311-414`) that `indexSummand`
  (`SeaMRules.hh:616-622`) runs on each `x * s`. Obligation: `ValuePreserving`.
* `norm`, the normalization of the erased forms that `sameAddr` compares
  (`SeaMRules.hh:676-702`; the erased form of a node is its `flat` sum,
  `:638-650`: `sortedSummands` then `sumOf`). Obligation: `NormSound`.

This file models both as executable folds and proves the obligations. One
generic fold (`AcOp.fold`) does what `ac` does for every operator: it folds the
numerals into one, returns the absorber when the numerals reach it, drops the
unit, sorts the other arguments by a key, and rebuilds the term. Its value is
the fold of the argument values (`AcOp.eval_fold`), by the laws of
`SeaM.ScalarFold` (`perm`, `append`, `hom`) that also prove the `Target`
list rules (`mulList_perm`, `mulList_fold_literals`, `mulList_zero`,
`addList_drop_zero`, ...). Two instances:

* `Term.acMul`: `ac` on a product (absorber 0, unit 1). `Term.acMul_valuePreserving`.
* `MapExpr.normSum`: the sum normalizer (no absorber, unit 0). It flattens the
  sum, runs the product fold on every product summand (the `indexSummand` of a
  node), folds the numerals and sorts. `MapExpr.normSum_sound`.

The sort key models the C++ order (`idLess` by node id; `sortSum` puts the
registered bases first). Soundness holds for every key.

Differences from the C++, none of which affects values:

* `Term` and `MapExpr` have a binary `mul` and `add`; the C++ operators are
  n-ary. The fold flattens a whole product or sum tree and rebuilds it as a
  left-nested chain. The C++ flattens one level, which is the whole tree
  because its kids are already normal (flat).
* The C++ returns the input unchanged for width 0 (`!w`) and when the result
  is the input node; the model rebuilds.
* `normSum` runs at the root of the erased form only. The C++ expander also
  rewrites the nodes nested under other operators; the model compares those
  subterms as they are, so it may answer "different" where the C++ answers
  "same". That is a loss of completeness, not of soundness.

The proofs need no assumption on the C++ beyond the rule shape. What remains is
that the C++ `ac` and `sumOf` apply only these steps (flatten, fold numerals,
absorb, drop the unit, sort, dedup only for `and` / `or`, cancel pairs only
for `xor`): the code at `BvRules.hh:311-414` for `ac`. `indexSummand` runs `ac`
on a product only, so the `and` / `or` / `xor` branches never reach the
models here.

With the two models the main theorems lose their normalizer hypotheses; the
corollaries at the end of this file are the instances. -/
namespace SeaM.Pointer

/-! ## The generic AC fold -/

/-- An associative-commutative operator over a syntax `α` with `w`-bit values:
the value operator with its unit and optional absorber, the syntax builders,
and the numeral recognizer. -/
structure AcOp (α : Type) (w : Nat) where
  op : BitVec w → BitVec w → BitVec w
  unit : BitVec w
  absorber : Option (BitVec w)
  node : α → α → α
  num : BitVec w → α
  numOf : α → Option (BitVec w)

/-- The laws of an `AcOp` under an evaluation `ev` of the syntax. -/
structure AcOp.Lawful {α : Type} {w : Nat} (o : AcOp α w) (ev : α → BitVec w) : Prop where
  assoc : ∀ a b c, o.op (o.op a b) c = o.op a (o.op b c)
  comm : ∀ a b, o.op a b = o.op b a
  unit_left : ∀ a, o.op o.unit a = a
  absorbs : ∀ z, o.absorber = some z → ∀ a, o.op a z = z
  ev_node : ∀ a b, ev (o.node a b) = o.op (ev a) (ev b)
  ev_num : ∀ v, ev (o.num v) = v
  ev_numOf : ∀ a v, o.numOf a = some v → ev a = v

/-- C++ `ac` on the flattened arguments `xs`: fold the numerals into `acc`;
the absorber if `acc` is it; else the other arguments sorted by `key`, then
`acc` unless it is the unit, rebuilt left-nested; the numeral `acc` if
nothing is left. -/
def AcOp.fold {α : Type} {w : Nat} (o : AcOp α w) (key : α → Nat) (xs : List α) : α :=
  let nums := xs.filterMap o.numOf
  let terms := xs.filter fun t => (o.numOf t).isNone
  let acc := nums.foldr o.op o.unit
  if nums ≠ [] ∧ o.absorber = some acc then o.num acc
  else
    let sorted := terms.mergeSort fun a b => key a ≤ key b
    let out := if nums ≠ [] ∧ acc ≠ o.unit then sorted ++ [o.num acc] else sorted
    match out with
    | [] => o.num acc
    | t :: ts => ts.foldl o.node t

namespace AcOp
variable {α : Type} {w : Nat} {o : AcOp α w} {ev : α → BitVec w}

/-- The value of a list: the operator folded over the argument values. -/
def val (o : AcOp α w) (ev : α → BitVec w) (xs : List α) : BitVec w :=
  (xs.map ev).foldr o.op o.unit

theorem val_perm (h : o.Lawful ev) {xs ys : List α} (hp : xs.Perm ys) :
    o.val ev xs = o.val ev ys :=
  ScalarFold.perm o.op o.unit h.assoc h.comm (hp.map ev)

theorem val_append (h : o.Lawful ev) (xs ys : List α) :
    o.val ev (xs ++ ys) = o.op (o.val ev xs) (o.val ev ys) := by
  simp only [val, List.map_append]
  exact ScalarFold.append o.op o.unit h.assoc h.unit_left _ _

theorem unit_right (h : o.Lawful ev) (a : BitVec w) : o.op a o.unit = a := by
  rw [h.comm]; exact h.unit_left a

/-- A left-nested chain has the value of its arguments. -/
theorem eval_foldl (h : o.Lawful ev) : ∀ (ts : List α) (t : α),
    ev (ts.foldl o.node t) = o.val ev (t :: ts)
  | [], t => by simp [val, unit_right h]
  | s :: ts, t => by
      rw [List.foldl_cons, eval_foldl h ts, val, val, List.map_cons, List.map_cons,
        List.foldr_cons, List.foldr_cons, h.ev_node, List.map_cons, List.foldr_cons, h.assoc]

/-- The numerals and the other arguments split the value. -/
theorem val_split (h : o.Lawful ev) : ∀ xs : List α,
    o.val ev xs = o.op (o.val ev (xs.filter fun t => (o.numOf t).isNone))
      ((xs.filterMap o.numOf).foldr o.op o.unit)
  | [] => by simp [val, h.unit_left]
  | x :: xs => by
      have ih := val_split h xs
      cases hx : o.numOf x with
      | none =>
          simp only [val, List.map_cons, List.foldr_cons, List.filter_cons, hx,
            Option.isNone_none, ite_true, List.filterMap_cons] at ih ⊢
          rw [ih, h.assoc]
      | some v =>
          simp only [val, List.map_cons, List.foldr_cons, List.filter_cons, hx,
            Option.isNone_some, Bool.false_eq_true, ite_false, List.filterMap_cons] at ih ⊢
          rw [ih, h.ev_numOf x v hx, ← h.assoc, h.comm v, h.assoc]

/-- **The fold preserves the value.** -/
theorem eval_fold (h : o.Lawful ev) (key : α → Nat) (xs : List α) :
    ev (o.fold key xs) = o.val ev xs := by
  rw [val_split h xs]
  unfold fold
  dsimp only
  generalize hN : xs.filterMap o.numOf = nums
  generalize hT : xs.filter (fun t => (o.numOf t).isNone) = terms
  generalize hA : nums.foldr o.op o.unit = acc
  have hs : o.val ev (terms.mergeSort fun a b => decide (key a ≤ key b)) = o.val ev terms :=
    val_perm h (List.mergeSort_perm _ _)
  split
  · rename_i hz
    rw [h.ev_num, h.absorbs acc hz.2]
  · generalize hS : terms.mergeSort (fun a b => decide (key a ≤ key b)) = sorted at hs
    have hu : ¬(nums ≠ [] ∧ acc ≠ o.unit) → acc = o.unit := by
      intro hc
      by_cases hn : nums = []
      · subst hn; simp at hA; exact hA.symm
      · exact Classical.byContradiction fun hne => hc ⟨hn, hne⟩
    have hout : o.val ev (if nums ≠ [] ∧ acc ≠ o.unit then sorted ++ [o.num acc] else sorted) =
        o.op (o.val ev terms) acc := by
      split
      · rw [val_append h, hs]
        simp [val, h.ev_num, unit_right h]
      · rename_i hc
        rw [hs, hu hc, unit_right h]
    have hnil : (if nums ≠ [] ∧ acc ≠ o.unit then sorted ++ [o.num acc] else sorted) = [] →
        acc = o.unit := by
      split
      · simp
      · rename_i hc; intro _; exact hu hc
    revert hout hnil
    generalize (if nums ≠ [] ∧ acc ≠ o.unit then sorted ++ [o.num acc] else sorted) = out
    intro hout hnil
    cases out with
    | nil =>
        rw [h.ev_num, hnil rfl]
        rw [hnil rfl] at hout
        rw [← hout]
        rfl
    | cons t ts => rw [eval_foldl h, hout]

end AcOp

/-! ## `ac` on a product of `Term` -/

/-- The factors of a product tree (the C++ n-ary `bvmul`, flattened). -/
def Term.mulFactors {n w : Nat} : Term n (.bv w) → List (Term n (.bv w))
  | .mul a b => a.mulFactors ++ b.mulFactors
  | t => [t]

/-- A numeral of `Term`. -/
def Term.numOf {n w : Nat} : Term n (.bv w) → Option (BitVec w)
  | .bv v => some v
  | _ => none

theorem Term.numOf_eval {n w : Nat} (ρ : Environment n) {t : Term n (.bv w)} {v : BitVec w}
    (h : t.numOf = some v) : t.eval ρ = v := by
  unfold Term.numOf at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

/-- `bvmul` as an `AcOp` over `Term`: absorber 0, unit 1. -/
def Term.mulOp (n w : Nat) : AcOp (Term n (.bv w)) w where
  op := (· * ·)
  unit := 1
  absorber := some 0
  node := .mul
  num := .bv
  numOf := Term.numOf

theorem Term.mulOp_lawful {n w : Nat} (ρ : Environment n) :
    (Term.mulOp n w).Lawful (fun t => t.eval ρ) where
  assoc := BitVec.mul_assoc
  comm := BitVec.mul_comm
  unit_left := BitVec.one_mul
  absorbs z hz a := by
    simp only [Term.mulOp, Option.some.injEq] at hz; subst hz; exact BitVec.mul_zero
  ev_node _ _ := rfl
  ev_num _ := rfl
  ev_numOf _ _ h := Term.numOf_eval ρ h

theorem Term.val_mulFactors {n w : Nat} (ρ : Environment n) (t : Term n (.bv w)) :
    (Term.mulOp n w).val (fun t => t.eval ρ) t.mulFactors = t.eval ρ := by
  unfold Term.mulFactors
  split
  · rename_i a b
    rw [AcOp.val_append (Term.mulOp_lawful ρ), Term.val_mulFactors ρ a, Term.val_mulFactors ρ b]
    rfl
  · simp [AcOp.val, Term.mulOp, BitVec.mul_one]

/-- **C++ `bv.ac` on a product** (`BvRules.hh:311-414`, the `Mul` kind):
flatten, fold the numerals mod `2^w`, 0 absorbs, drop 1, sort by `key`. -/
def Term.acMul {n w : Nat} (key : Term n (.bv w) → Nat) (t : Term n (.bv w)) : Term n (.bv w) :=
  (Term.mulOp n w).fold key t.mulFactors

/-- **`ValuePreserving` is discharged** for the modelled `ac`. -/
theorem Term.acMul_valuePreserving {n : Nat} (key : Term n (.bv n) → Nat) :
    ValuePreserving (Term.acMul key) := by
  intro t ρ
  rw [Term.acMul, AcOp.eval_fold (Term.mulOp_lawful ρ), Term.val_mulFactors]

/-! ## The sum normalizer of the erased forms -/

/-- The factors of a product tree of `MapExpr`. -/
def _root_.SeaM.MapExpr.mulFactors {n w : Nat} : MapExpr n (.bv w) → List (MapExpr n (.bv w))
  | .mul a b => a.mulFactors ++ b.mulFactors
  | t => [t]

/-- A numeral of `MapExpr`. -/
def _root_.SeaM.MapExpr.numOf {n w : Nat} : MapExpr n (.bv w) → Option (BitVec w)
  | .core (.bv v) => some v
  | _ => none

theorem _root_.SeaM.MapExpr.numOf_eval {n w : Nat} (σ : Env n) {t : MapExpr n (.bv w)} {v : BitVec w}
    (h : t.numOf = some v) : t.eval σ = v := by
  unfold MapExpr.numOf at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

/-- `bvmul` as an `AcOp` over `MapExpr`: absorber 0, unit 1. -/
def _root_.SeaM.MapExpr.mulOp (n w : Nat) : AcOp (MapExpr n (.bv w)) w where
  op := (· * ·)
  unit := 1
  absorber := some 0
  node := .mul
  num v := .core (.bv v)
  numOf := MapExpr.numOf

/-- `bvadd` as an `AcOp` over `MapExpr`: no absorber, unit 0. -/
def _root_.SeaM.MapExpr.addOp (n w : Nat) : AcOp (MapExpr n (.bv w)) w where
  op := (· + ·)
  unit := 0
  absorber := none
  node := .add
  num v := .core (.bv v)
  numOf := MapExpr.numOf

theorem _root_.SeaM.MapExpr.mulOp_lawful {n w : Nat} (σ : Env n) :
    (MapExpr.mulOp n w).Lawful (fun t => t.eval σ) where
  assoc := BitVec.mul_assoc
  comm := BitVec.mul_comm
  unit_left := BitVec.one_mul
  absorbs z hz a := by
    simp only [MapExpr.mulOp, Option.some.injEq] at hz; subst hz; exact BitVec.mul_zero
  ev_node _ _ := rfl
  ev_num _ := rfl
  ev_numOf _ _ h := MapExpr.numOf_eval σ h

theorem _root_.SeaM.MapExpr.addOp_lawful {n w : Nat} (σ : Env n) :
    (MapExpr.addOp n w).Lawful (fun t => t.eval σ) where
  assoc := BitVec.add_assoc
  comm := BitVec.add_comm
  unit_left := BitVec.zero_add
  absorbs z hz := by simp [MapExpr.addOp] at hz
  ev_node _ _ := rfl
  ev_num _ := rfl
  ev_numOf _ _ h := MapExpr.numOf_eval σ h

theorem _root_.SeaM.MapExpr.val_mulFactors {n w : Nat} (σ : Env n) (t : MapExpr n (.bv w)) :
    (MapExpr.mulOp n w).val (fun t => t.eval σ) t.mulFactors = t.eval σ := by
  unfold MapExpr.mulFactors
  split
  · rename_i a b
    rw [AcOp.val_append (MapExpr.mulOp_lawful σ), MapExpr.val_mulFactors σ a,
      MapExpr.val_mulFactors σ b]
    rfl
  · simp [AcOp.val, MapExpr.mulOp, BitVec.mul_one]

/-- The summands of a sum tree, each product summand normalized by the product
fold (`indexSummand`: `ac(x * num(s, n))`). -/
def _root_.SeaM.MapExpr.addends {n w : Nat} (key : MapExpr n (.bv w) → Nat) :
    MapExpr n (.bv w) → List (MapExpr n (.bv w))
  | .add a b => a.addends key ++ b.addends key
  | .mul a b => [(MapExpr.mulOp n w).fold key (a.mulFactors ++ b.mulFactors)]
  | t => [t]

theorem _root_.SeaM.MapExpr.val_addends {n w : Nat} (key : MapExpr n (.bv w) → Nat) (σ : Env n)
    (t : MapExpr n (.bv w)) :
    (MapExpr.addOp n w).val (fun t => t.eval σ) (t.addends key) = t.eval σ := by
  unfold MapExpr.addends
  split
  · rename_i a b
    rw [AcOp.val_append (MapExpr.addOp_lawful σ), MapExpr.val_addends key σ a,
      MapExpr.val_addends key σ b]
    rfl
  · rename_i a b
    simp only [AcOp.val, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [AcOp.eval_fold (MapExpr.mulOp_lawful σ), AcOp.val_append (MapExpr.mulOp_lawful σ),
      MapExpr.val_mulFactors, MapExpr.val_mulFactors]
    simp [MapExpr.addOp, MapExpr.mulOp, MapExpr.eval]
  · simp [AcOp.val, MapExpr.addOp]

/-- **The erased-form normalizer** (`flat`: `sortedSummands` then `sumOf`,
`SeaMRules.hh:624-650`): flatten the sum, normalize each product summand,
fold the numerals mod `2^w`, drop 0, sort by `key`. -/
def _root_.SeaM.MapExpr.normSum {n w : Nat} (key : MapExpr n (.bv w) → Nat) (t : MapExpr n (.bv w)) :
    MapExpr n (.bv w) :=
  (MapExpr.addOp n w).fold key (t.addends key)

/-- **`NormSound` is discharged** for the modelled normalizer. -/
theorem _root_.SeaM.MapExpr.normSum_sound {n : Nat} (key : MapExpr n (.bv n) → Nat) :
    NormSound (MapExpr.normSum key) := by
  intro t σ
  rw [MapExpr.normSum, AcOp.eval_fold (MapExpr.addOp_lawful σ), MapExpr.val_addends]


/-! ## The main theorems with the modelled normalizers

Each corollary is a main theorem with `ac := Term.acMul key` and, where
`sameAddr` occurs, `norm := MapExpr.normSum nkey`. The normalizer hypotheses
are gone; the hash-consing hypotheses (`AtomEq`, `Names.Sound`) remain. -/

/-- `cmp.cancel` (`cancelDiff_sound`) with the modelled `ac`. -/
theorem cancelDiff_sound_acMul {n : Nat} {beq : Atom n → Atom n → Bool}
    (key : Term n (.bv n) → Nat) (hb : AtomEq beq) {fuel : Nat} {a b : Term n .ptr} {d : Int}
    (h : cancelDiff beq (Term.acMul key) fuel a b = some d) (ρ : Environment n) :
    (a.eval ρ).addr - (b.eval ρ).addr = BitVec.ofInt n d :=
  cancelDiff_sound hb (Term.acMul_valuePreserving key) h ρ

/-- `cmp.cancel` on any two address terms (`cancelDiffAny_sound`) with the modelled `ac`. -/
theorem cancelDiffAny_sound_acMul {n : Nat} {beq : Atom n → Atom n → Bool}
    (key : Term n (.bv n) → Nat) (hb : AtomEq beq) {fuel : Nat} {s t : PTy} {a : Term n s}
    {b : Term n t} {d : Int} (h : cancelDiffAny beq (Term.acMul key) fuel a b = some d)
    (ρ : Environment n) :
    addrOf s (a.eval ρ) - addrOf t (b.eval ρ) = BitVec.ofInt n d :=
  cancelDiffAny_sound hb (Term.acMul_valuePreserving key) h ρ

/-- `cmp.cancel` on a compare (`cancelDiffAny_eq_iff`) with the modelled `ac`. -/
theorem cancelDiffAny_eq_iff_acMul {n : Nat} {beq : Atom n → Atom n → Bool}
    (key : Term n (.bv n) → Nat) (hb : AtomEq beq) {fuel : Nat} {s t : PTy} {a : Term n s}
    {b : Term n t} {d : Int} (h : cancelDiffAny beq (Term.acMul key) fuel a b = some d)
    (ρ : Environment n) :
    addrOf s (a.eval ρ) = addrOf t (b.eval ρ) ↔ d = 0 :=
  cancelDiffAny_eq_iff hb (Term.acMul_valuePreserving key) h ρ

/-- The linear form of a term (`linOf_eval`) with the modelled `ac`. -/
theorem linOf_eval_acMul {n : Nat} {nm : Names n} (key : Term n (.bv n) → Nat)
    (hn : nm.Sound) (f : Nat) {s : PTy} (t : Term n s) (ρ : Environment n) :
    (linOf nm (Term.acMul key) f t).eval (nm.env ρ) = addrOf s (t.eval ρ) :=
  linOf_eval hn (Term.acMul_valuePreserving key) f t ρ

/-- `congruentStarts_sound` with the modelled `ac`. -/
theorem congruentStarts_sound_acMul {n : Nat} {nm : Names n} (key : Term n (.bv n) → Nat)
    (hn : nm.Sound) {f : Nat} {s s' : PTy} {i : Term n s} {j : Term n s'} {w : Nat}
    (h : congruentStarts nm (Term.acMul key) f i j w = true) (ρ : Environment n) :
    w ∣ (addrOf s (i.eval ρ) - addrOf s' (j.eval ρ)).toNat :=
  congruentStarts_sound hn (Term.acMul_valuePreserving key) h ρ

/-- W-ROW-CONGRUENT (`Term.wide_row_congruentStarts`) with the modelled `ac`. -/
theorem Term.wide_row_congruentStarts_acMul {n : Nat} {nm : Names n}
    (key : Term n (.bv n) → Nat) (hn : nm.Sound) {f : Nat} (w : Width n) (m : Term n .memory)
    (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes))) (wal ral : Nat)
    (h : congruentStarts nm (Term.acMul key) f p q w.bytes = true) :
    Term.ObsEquiv (fun _ => True)
      (.wselect w (.wstore w m p v wal) q ral)
      (.ite (.unitOverlap p q) v (.wselect w m q ral)) :=
  Term.wide_row_congruentStarts hn (Term.acMul_valuePreserving key) w m p q v wal ral h

/-- `cmp.congruence` (`incongruent_sound`) with the modelled `ac`. -/
theorem incongruent_sound_acMul {n : Nat} {nm : Names n} (key : Term n (.bv n) → Nat)
    (hn : nm.Sound) {f : Nat} {s s' : PTy} {a : Term n s} {b : Term n s'}
    (h : incongruent nm (Term.acMul key) f a b = true) (ρ : Environment n) :
    addrOf s (a.eval ρ) ≠ addrOf s' (b.eval ρ) :=
  incongruent_sound hn (Term.acMul_valuePreserving key) h ρ

/-- `cmp.congruence` on a program compare with the modelled `ac`. -/
theorem Term.ptrEq_incongruent_acMul {n : Nat} {nm : Names n} (key : Term n (.bv n) → Nat)
    (hn : nm.Sound) {f : Nat} {p q : Term n .ptr}
    (h : incongruent nm (Term.acMul key) f p q = true) :
    Term.ObsEquiv (fun _ => True) (.ptrEq p q) (.bool false) :=
  Term.ptrEq_incongruent hn (Term.acMul_valuePreserving key) h

/-- `cmp.congruence` on a ROW compare with the modelled `ac`. -/
theorem Term.unitOverlap_incongruent_acMul {n : Nat} {nm : Names n}
    (key : Term n (.bv n) → Nat) (hn : nm.Sound) {f : Nat} {p q : Term n .ptr}
    (h : incongruent nm (Term.acMul key) f p q = true) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap p q) (.bool false) :=
  Term.unitOverlap_incongruent hn (Term.acMul_valuePreserving key) h

/-- `cmp.refl` / `cmp.refl-erase` (`sameAddr_sound`) with the modelled normalizer:
no hypothesis. -/
theorem sameAddr_sound_normSum {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] (key : Term n (.bv n) → Nat)
    (nkey : MapExpr n (.bv n) → Nat) : SameSound (sameAddr key (MapExpr.normSum nkey)) :=
  sameAddr_sound key (MapExpr.normSum_sound nkey)

/-- `cmp.refl` / `cmp.refl-erase` on a compare (`Term.ptrEq_sameAddr`) with the
modelled normalizer: no hypothesis. -/
theorem Term.ptrEq_sameAddr_normSum {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] (key : Term n (.bv n) → Nat)
    (nkey : MapExpr n (.bv n) → Nat) {a b : Term n .ptr}
    (h : sameAddr key (MapExpr.normSum nkey) a b = true) :
    Term.ObsEquiv (fun _ => True) (.ptrEq a b) (.bool true) :=
  Term.ptrEq_sameAddr key (MapExpr.normSum_sound nkey) h

/-- `mem.in-exact` (`offsetDiffExact_sameAddr_sound`) with both modelled normalizers. -/
theorem offsetDiffExact_sound_models {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] (key akey : Term n (.bv n) → Nat)
    (nkey : MapExpr n (.bv n) → Nat) {beq : Atom n → Atom n → Bool} (hb : AtomEq beq)
    {fuel : Nat} {j d : Term n .ptr} {k : Int}
    (h : offsetDiffExact (sameAddr key (MapExpr.normSum nkey)) beq (Term.acMul akey) fuel j d =
      some k) (ρ : Environment n) :
    (j.eval ρ).addr - (d.eval ρ).addr = BitVec.ofInt n k :=
  offsetDiffExact_sameAddr_sound (MapExpr.normSum_sound nkey) hb
    (Term.acMul_valuePreserving akey) h ρ

/-- `mem.in-exact`, In (`decideIn_exact_in_sameAddr`) with both modelled normalizers. -/
theorem decideIn_exact_in_models {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] (key akey : Term n (.bv n) → Nat)
    (nkey : MapExpr n (.bv n) → Nat) {beq : Atom n → Atom n → Bool} (hb : AtomEq beq)
    {fuel : Nat} {j d : Term n .ptr} {len : Term n (.bv n)} {k nlo nhi : Int} {span : Nat}
    (h : offsetDiffExact (sameAddr key (MapExpr.normSum nkey)) beq (Term.acMul akey) fuel j d =
      some k)
    (hc : circular k (k + (span - 1 : Nat)) nlo nhi n = 1) (ρ : Environment n)
    (hlen : nlo ≤ ((len.eval ρ).toNat : Int) ∧ ((len.eval ρ).toNat : Int) ≤ nhi)
    (t : Nat) (ht : t < span) :
    inRange (d.eval ρ).addr (len.eval ρ) ((j.eval ρ).addr + BitVec.ofNat n t) :=
  decideIn_exact_in_sameAddr (MapExpr.normSum_sound nkey) hb
    (Term.acMul_valuePreserving akey) h hc ρ hlen t ht

/-- `mem.in-exact`, Out (`decideIn_exact_out_sameAddr`) with both modelled normalizers. -/
theorem decideIn_exact_out_models {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] (key akey : Term n (.bv n) → Nat)
    (nkey : MapExpr n (.bv n) → Nat) {beq : Atom n → Atom n → Bool} (hb : AtomEq beq)
    {fuel : Nat} {j d : Term n .ptr} {len : Term n (.bv n)} {k nlo nhi : Int} {span : Nat}
    (h : offsetDiffExact (sameAddr key (MapExpr.normSum nkey)) beq (Term.acMul akey) fuel j d =
      some k)
    (hc : circular k (k + (span - 1 : Nat)) nlo nhi n = 2) (ρ : Environment n)
    (hlen : nlo ≤ ((len.eval ρ).toNat : Int) ∧ ((len.eval ρ).toNat : Int) ≤ nhi)
    (t : Nat) (ht : t < span) :
    ¬ inRange (d.eval ρ).addr (len.eval ρ) ((j.eval ρ).addr + BitVec.ofNat n t) :=
  decideIn_exact_out_sameAddr (MapExpr.normSum_sound nkey) hb
    (Term.acMul_valuePreserving akey) h hc ρ hlen t ht

end SeaM.Pointer
