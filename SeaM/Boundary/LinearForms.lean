-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Memory

/-! # The linear forms of Ackermann's index tests

sea-mlir cfe9cc3: `ackermann_detail::LinearForms` (`include/sea/Expr/LinearForms.hh:35-196`),
and in `include/sea/Expr/Ackermann.hh` `LeafDecider` (`:166-272`), the pair tests
of `Ackermannizer::lower` (`:670-712` at sea-mlir 0997b89) and `diffTrailingZeros`
(`:1200-1221`).

An index term is read as `S + c` over `w`-bit arithmetic: `bvadd`, `bvsub`,
`bvneg`, a `bvmul` with a numeral factor, numerals, and
`ite(b, S₁ + c, S₂ + c) = ite(b, S₁, S₂) + c` (the ite of the two symbolic
parts becomes a new atom); every other term is an atom. A constant with a
known value (the layout `obj.k = <numeral>`) is that numeral in the leaf test.

`Idx` also has the operators that `BvRanges::repr` bounds by their shape
(`zext`, `sext`, `concat`, `extract`, `bvand`, `bvor`, `bvurem`, `bvudiv`,
`bvlshr`, `bvshl`). For the linear forms each such term is one atom, keyed by
the whole term, as in the C++. `zext`, `sext`, `concat` and `extract` have
operands of other widths: `Idx` is a family indexed by the width, and the
environment gives atoms at every width (`IEnv.at`).

* `eval_lin`: the form is equal to the term (under the layout values when
  they are used). This is what makes **read sharing** exact (two reads with
  equal forms are one read: `shared_eq`). Sharing is the only step of the
  lowering that strengthens the query, so it is the one that must be exact.
* `offset_apart`: equal symbolic parts, different numerals: never equal
  (`offset-pairs`, `numeral-pairs`).
* `apart_sound`: the residue test. If every coefficient of `S_x - S_y` is a
  multiple of `2^t` and `c_y - c_x` is not, the terms are never equal
  (`residue-pairs`). The C++ takes `t` as the least trailing-zero count of
  the coefficients and tests `tz(c_y - c_x) < t`; `apart` searches every
  `t ≤ w`, which accepts exactly the same pairs (divisibility by `2^t` is
  monotone in `t`).
* `neverEqual_sound`: the leaf test through ites and sums of ites, with the
  leaf cap (`leaf-pairs`), sound when the layout values hold in the model.

The coefficient lists are merged by atom (`normalize`), like the C++ maps,
but their order is the insertion order, not the node-address order: the
model may share fewer reads than the C++, never more.

**Differences from the C++.** `LinearForms::compute` looks up the layout
values on any node (`LinearForms.hh:122-129`); `lin` only on an atom.
`Idx.add` is binary where `bvadd` is n-ary. `Idx.and`, `Idx.or` and
`Idx.concat` are binary where the C++ nodes are n-ary; an n-ary node is a
nested binary term, which is one atom of the form, as the C++ node is. -/
namespace SeaM.Boundary.Linear

/-- The index terms the linear forms read. `atom` is any other term (a
constant, a read, a term of another operator), `cond` names an ite
condition. `mul` is any `bvmul`; it is linear only with a numeral factor.

The remaining constructors are the other operators that `BvRanges::repr`
bounds by their shape (`BvRange.hh:195-298`). For the linear forms each is an
atom, keyed by the whole term, as in `LinearForms::compute` (`LinearForms.hh:188`).
`zext`, `sext`, `concat` and `extract` take operands of their own widths: the
family is indexed by the width, and a term of width `n` has the value of an
`n`-bit vector. The width arguments of these four are data, so a malformed
term (`zext v a : Idx n` with `v > n`, a `concat` whose parts do not add up
to `n`) still has a value: `setWidth n` of the operation. `and`, `or`,
`urem`, `udiv`, `lshr` and `shl` are binary; the C++ `bvand` and `bvor` are
n-ary, and the walk gives a nested binary term the same interval. -/
inductive Idx : Nat → Type where
  | atom {n : Nat} (a : Nat) : Idx n
  | num {n : Nat} (c : BitVec n) : Idx n
  | add {n : Nat} (a b : Idx n) : Idx n
  | sub {n : Nat} (a b : Idx n) : Idx n
  | neg {n : Nat} (a : Idx n) : Idx n
  | mul {n : Nat} (a b : Idx n) : Idx n
  | ite {n : Nat} (cond : Nat) (t e : Idx n) : Idx n
  /-- `zero_extend` of a `v`-bit term. -/
  | zext {n : Nat} (v : Nat) (a : Idx v) : Idx n
  /-- `sign_extend` of a `v`-bit term. -/
  | sext {n : Nat} (v : Nat) (a : Idx v) : Idx n
  /-- `concat` of an `m`-bit high part and a `k`-bit low part. -/
  | concat {n : Nat} (m k : Nat) (a : Idx m) (b : Idx k) : Idx n
  /-- `extract` of bits `[l, h]` of a `w`-bit term. -/
  | extract {n : Nat} (w h l : Nat) (a : Idx w) : Idx n
  | and {n : Nat} (a b : Idx n) : Idx n
  | or {n : Nat} (a b : Idx n) : Idx n
  | urem {n : Nat} (a b : Idx n) : Idx n
  | udiv {n : Nat} (a b : Idx n) : Idx n
  | lshr {n : Nat} (a b : Idx n) : Idx n
  | shl {n : Nat} (a b : Idx n) : Idx n
  deriving DecidableEq

/-- The values of atoms and conditions. `atoms` are the atoms of width `n`;
`wide v` gives the atoms of an operand of another width `v` (inside `zext`,
`sext`, `concat` and `extract`). -/
structure IEnv (n : Nat) where
  atoms : Nat → BitVec n
  conds : Nat → Bool
  wide : (v : Nat) → Nat → BitVec v

/-- The value of atom `a` at width `v`: `atoms` at the width `n`, else `wide v`. -/
def IEnv.val {n : Nat} (ρ : IEnv n) (v : Nat) (a : Nat) : BitVec v :=
  if h : n = v then h ▸ ρ.atoms a else ρ.wide v a

/-- The environment of an operand of width `v`: the same atom values at every
width, the same conditions. -/
def IEnv.at {n : Nat} (ρ : IEnv n) (v : Nat) : IEnv v :=
  ⟨ρ.val v, ρ.conds, fun u => ρ.val u⟩

/-- At its own width the environment gives the atoms of `atoms`. -/
theorem IEnv.val_self {n : Nat} (ρ : IEnv n) : ρ.val n = ρ.atoms := by
  funext a; simp [IEnv.val]

/-- An atom has one value per width, at every depth of operands. -/
theorem IEnv.val_at {n : Nat} (ρ : IEnv n) (v u : Nat) : (ρ.at v).val u = ρ.val u := by
  funext a
  simp only [IEnv.val, IEnv.at]
  split
  · rename_i h; subst h; rfl
  · rfl

/-- The value of a term, with the SMT-LIB total semantics: `bvurem x 0 = x`
(Lean's `%`), `bvudiv x 0 = ~0` (`smtUDiv`; Lean's `/` gives `0`), and a
shift by at least the width gives `0` (Lean's shifts). -/
def Idx.eval {n : Nat} (ρ : IEnv n) : Idx n → BitVec n
  | .atom a => ρ.atoms a
  | .num c => c
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .neg a => -a.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .ite c t e => if ρ.conds c then t.eval ρ else e.eval ρ
  | .zext v a => (a.eval (ρ.at v)).setWidth n
  | .sext v a => (a.eval (ρ.at v)).signExtend n
  | .concat m k a b => (a.eval (ρ.at m) ++ b.eval (ρ.at k)).setWidth n
  | .extract w h l a => ((a.eval (ρ.at w)).extractLsb h l).setWidth n
  | .and a b => a.eval ρ &&& b.eval ρ
  | .or a b => a.eval ρ ||| b.eval ρ
  | .urem a b => a.eval ρ % b.eval ρ
  | .udiv a b => (a.eval ρ).smtUDiv (b.eval ρ)
  | .lshr a b => a.eval ρ >>> b.eval ρ
  | .shl a b => a.eval ρ <<< b.eval ρ

/-- `Σ k · a` over a coefficient list. -/
def sumEval {n : Nat} (ρ : IEnv n) : List (Idx n × BitVec n) → BitVec n
  | [] => 0
  | (a, k) :: r => k * a.eval ρ + sumEval ρ r

/-- A linear form `Σ k · a + c`. -/
structure Lin (n : Nat) where
  coef : List (Idx n × BitVec n)
  c : BitVec n
  deriving DecidableEq

def Lin.eval {n : Nat} (ρ : IEnv n) (l : Lin n) : BitVec n := sumEval ρ l.coef + l.c

/-- `addScaled`'s merge of one coefficient into a list (zero coefficients removed). -/
def insertCoef {n : Nat} (p : Idx n × BitVec n) : List (Idx n × BitVec n) → List (Idx n × BitVec n)
  | [] => if p.2 = 0 then [] else [p]
  | (b, j) :: r =>
      if p.1 = b then (if p.2 + j = 0 then r else (b, p.2 + j) :: r)
      else (b, j) :: insertCoef p r

def normalize {n : Nat} (l : List (Idx n × BitVec n)) : List (Idx n × BitVec n) :=
  l.foldr insertCoef []

theorem sumEval_insertCoef {n : Nat} (ρ : IEnv n) (p : Idx n × BitVec n)
    (l : List (Idx n × BitVec n)) :
    sumEval ρ (insertCoef p l) = p.2 * p.1.eval ρ + sumEval ρ l := by
  induction l with
  | nil =>
      obtain ⟨a, k⟩ := p
      simp only [insertCoef]; split
      · rename_i h; subst h; simp [sumEval]
      · simp [sumEval]
  | cons q r ih =>
      obtain ⟨a, k⟩ := p; obtain ⟨b, j⟩ := q
      simp only [insertCoef]; split
      · rename_i hab; subst hab; split
        · rename_i h0
          have : (k + j) * a.eval ρ = 0 := by rw [h0]; simp
          simp only [sumEval]; grind
        · simp only [sumEval]; grind
      · simp only [sumEval, ih]; grind

theorem sumEval_normalize {n : Nat} (ρ : IEnv n) (l : List (Idx n × BitVec n)) :
    sumEval ρ (normalize l) = sumEval ρ l := by
  induction l with
  | nil => rfl
  | cons p r ih =>
      simp only [normalize, List.foldr_cons] at ih ⊢
      rw [sumEval_insertCoef, ih]; rfl

theorem sumEval_append {n : Nat} (ρ : IEnv n) (l₁ l₂ : List (Idx n × BitVec n)) :
    sumEval ρ (l₁ ++ l₂) = sumEval ρ l₁ + sumEval ρ l₂ := by
  induction l₁ with
  | nil => simp [sumEval]
  | cons p r ih => obtain ⟨a, k⟩ := p; simp only [List.cons_append, sumEval, ih]; grind

def scaleCoef {n : Nat} (k : BitVec n) (l : List (Idx n × BitVec n)) : List (Idx n × BitVec n) :=
  l.map (fun p => (p.1, k * p.2))

theorem sumEval_scale {n : Nat} (ρ : IEnv n) (k : BitVec n) (l : List (Idx n × BitVec n)) :
    sumEval ρ (scaleCoef k l) = k * sumEval ρ l := by
  induction l with
  | nil => simp [scaleCoef, sumEval]
  | cons p r ih =>
      obtain ⟨a, j⟩ := p
      simp only [scaleCoef, List.map_cons] at ih ⊢
      simp only [sumEval, ih]; grind

def Lin.add {n : Nat} (x y : Lin n) : Lin n := ⟨normalize (x.coef ++ y.coef), x.c + y.c⟩
def Lin.scale {n : Nat} (k : BitVec n) (x : Lin n) : Lin n :=
  ⟨normalize (scaleCoef k x.coef), k * x.c⟩
def Lin.atom {n : Nat} (a : Idx n) : Lin n := ⟨[(a, 1)], 0⟩

@[simp] theorem Lin.eval_add {n : Nat} (ρ : IEnv n) (x y : Lin n) :
    (x.add y).eval ρ = x.eval ρ + y.eval ρ := by
  simp only [Lin.add, Lin.eval, sumEval_normalize, sumEval_append]; grind

@[simp] theorem Lin.eval_scale {n : Nat} (ρ : IEnv n) (k : BitVec n) (x : Lin n) :
    (x.scale k).eval ρ = k * x.eval ρ := by
  simp only [Lin.scale, Lin.eval, sumEval_normalize, sumEval_scale]; grind

@[simp] theorem Lin.eval_atom {n : Nat} (ρ : IEnv n) (a : Idx n) :
    (Lin.atom a).eval ρ = a.eval ρ := by
  simp [Lin.atom, Lin.eval, sumEval]

/-- `LinearForms::rebuild`: the symbolic part as a term. -/
def rebuild {n : Nat} : List (Idx n × BitVec n) → Idx n
  | [] => .num 0
  | (a, k) :: r => .add (.mul (.num k) a) (rebuild r)

theorem eval_rebuild {n : Nat} (ρ : IEnv n) (l : List (Idx n × BitVec n)) :
    (rebuild l).eval ρ = sumEval ρ l := by
  induction l with
  | nil => rfl
  | cons p r ih => obtain ⟨a, k⟩ := p; simp [rebuild, Idx.eval, sumEval, ih]

/-- Known values of atoms (`setValues`: the layout). -/
abbrev Values (n : Nat) := Nat → Option (BitVec n)

def ValuesHold {n : Nat} (vals : Values n) (ρ : IEnv n) : Prop :=
  ∀ a v, vals a = some v → ρ.atoms a = v

/-- `LinearForms::compute` (`LinearForms.hh:120-189`). -/
def lin {n : Nat} (vals : Values n) : Idx n → Lin n
  | .atom a => match vals a with
      | some v => ⟨[], v⟩
      | none => Lin.atom (.atom a)
  | .num c => ⟨[], c⟩
  | .add a b => (lin vals a).add (lin vals b)
  | .sub a b => (lin vals a).add ((lin vals b).scale (-1))
  | .neg a => (lin vals a).scale (-1)
  | .mul (.num c) (.num d) => ⟨[], c * d⟩
  | .mul (.num c) b => (lin vals b).scale c
  | .mul a (.num c) => (lin vals a).scale c
  | .mul a b => Lin.atom (.mul a b)
  | .ite cd t e =>
      let lt := lin vals t
      let le := lin vals e
      if lt.c = le.c then
        (if lt.coef = le.coef then lt
         else ⟨[(.ite cd (rebuild lt.coef) (rebuild le.coef), 1)], lt.c⟩)
      else Lin.atom (.ite cd t e)
  | .zext v a => Lin.atom (.zext v a)
  | .sext v a => Lin.atom (.sext v a)
  | .concat m k a b => Lin.atom (.concat m k a b)
  | .extract w h l a => Lin.atom (.extract w h l a)
  | .and a b => Lin.atom (.and a b)
  | .or a b => Lin.atom (.or a b)
  | .urem a b => Lin.atom (.urem a b)
  | .udiv a b => Lin.atom (.udiv a b)
  | .lshr a b => Lin.atom (.lshr a b)
  | .shl a b => Lin.atom (.shl a b)

/-- **The linear form equals the term** (under the layout values it uses). -/
theorem eval_lin {n : Nat} (vals : Values n) (ρ : IEnv n) (hv : ValuesHold vals ρ)
    (t : Idx n) : (lin vals t).eval ρ = t.eval ρ := by
  revert ρ
  induction vals, t using lin.induct with
  | case1 _ vals a v h => intro ρ hv; simp [lin, h, Lin.eval, sumEval, Idx.eval, hv a v h]
  | case2 _ vals a h => intro ρ _; simp [lin, h, Idx.eval]
  | case3 _ vals c => intro ρ _; simp [lin, Lin.eval, sumEval, Idx.eval]
  | case4 _ vals a b iha ihb => intro ρ hv; simp [lin, Idx.eval, iha ρ hv, ihb ρ hv]
  | case5 _ vals a b iha ihb =>
      intro ρ hv
      simp only [lin, Lin.eval_add, Lin.eval_scale, Idx.eval, iha ρ hv, ihb ρ hv]; grind
  | case6 _ vals a iha => intro ρ hv; simp only [lin, Lin.eval_scale, Idx.eval, iha ρ hv]; grind
  | case7 _ vals c d => intro ρ _; simp [lin, Lin.eval, sumEval, Idx.eval]
  | case8 _ vals c b hb ihb => intro ρ hv; simp only [lin, Lin.eval_scale, Idx.eval, ihb ρ hv]
  | case9 _ vals a c ha iha =>
      intro ρ hv
      rw [lin.eq_8 vals a c ha]; simp only [Lin.eval_scale, Idx.eval, iha ρ hv]; grind
  | case10 _ vals a b h1 h2 h3 => intro ρ _; rw [lin.eq_9 vals a b h1 h2 h3]; simp
  | case11 _ vals cd t e lt le hc hco iht ihe =>
      intro ρ hv
      have hc' : (lin vals t).c = (lin vals e).c := hc
      have hco' : (lin vals t).coef = (lin vals e).coef := hco
      rw [lin.eq_10]; simp only [hc', hco', ite_true, Idx.eval]
      split
      · exact iht ρ hv
      · rw [← ihe ρ hv]; simp only [Lin.eval, hco', hc']
  | case12 _ vals cd t e lt le hc hco iht ihe =>
      intro ρ hv
      have hc' : (lin vals t).c = (lin vals e).c := hc
      have hco' : ¬(lin vals t).coef = (lin vals e).coef := hco
      rw [lin.eq_10]; simp only [hc', hco', ite_true, ite_false, Lin.eval, sumEval, Idx.eval,
        eval_rebuild]
      have iht := iht ρ hv; have ihe := ihe ρ hv
      simp only [Lin.eval] at iht ihe
      split <;> grind
  | case13 _ vals cd t e lt le hc iht ihe =>
      intro ρ _
      have hc' : ¬(lin vals t).c = (lin vals e).c := hc
      rw [lin.eq_10]; simp only [hc', ite_false]; simp
  | _ => intro ρ _; simp [lin]

/-! ## Read sharing and the exact pair tests -/

/-- **Read sharing is exact**: two indices with the same form (no layout
values: `lower` shares with a plain `LinearForms`) are equal in every model. -/
theorem shared_eq {n : Nat} (i j : Idx n) (h : lin (fun _ => none) i = lin (fun _ => none) j)
    (ρ : IEnv n) : i.eval ρ = j.eval ρ := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  rw [← eval_lin _ ρ hv i, ← eval_lin _ ρ hv j, h]

/-- Same symbolic part, different numerals: never equal. -/
theorem offset_apart {n : Nat} (ρ : IEnv n) (x y : Lin n) (hs : x.coef = y.coef)
    (hc : x.c ≠ y.c) : x.eval ρ ≠ y.eval ρ := by
  simp only [Lin.eval, hs]
  intro h; exact hc (by grind)

def negCoef {n : Nat} (l : List (Idx n × BitVec n)) : List (Idx n × BitVec n) := scaleCoef (-1) l

/-- The coefficients of `S_x - S_y`, merged by atom. -/
def diffCoef {n : Nat} (x y : Lin n) : List (Idx n × BitVec n) :=
  normalize (x.coef ++ negCoef y.coef)

theorem sumEval_diff {n : Nat} (ρ : IEnv n) (x y : Lin n) :
    sumEval ρ (diffCoef x y) = sumEval ρ x.coef - sumEval ρ y.coef := by
  simp only [diffCoef, negCoef, sumEval_normalize, sumEval_append, sumEval_scale]; grind

/-- The residue test (`diffTrailingZeros`, `LeafDecider::apart`). -/
def apart {n : Nat} (x y : Lin n) : Bool :=
  (List.range (n + 1)).any fun t =>
    (diffCoef x y).all (fun p => p.2.toNat % 2 ^ t == 0) && (y.c - x.c).toNat % 2 ^ t != 0

theorem toNat_mod_add {n t : Nat} (ht : t ≤ n) (a b : BitVec n)
    (ha : a.toNat % 2 ^ t = 0) (hb : b.toNat % 2 ^ t = 0) : (a + b).toNat % 2 ^ t = 0 := by
  have hd : 2 ^ t ∣ 2 ^ n := Nat.pow_dvd_pow 2 ht
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, ha, hb]; rfl

theorem toNat_mod_mul {n t : Nat} (ht : t ≤ n) (k a : BitVec n)
    (hk : k.toNat % 2 ^ t = 0) : (k * a).toNat % 2 ^ t = 0 := by
  have hd : 2 ^ t ∣ 2 ^ n := Nat.pow_dvd_pow 2 ht
  rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod, hk, Nat.zero_mul, Nat.zero_mod]

theorem sumEval_mod {n t : Nat} (ht : t ≤ n) (ρ : IEnv n) (l : List (Idx n × BitVec n))
    (h : ∀ p ∈ l, p.2.toNat % 2 ^ t = 0) : (sumEval ρ l).toNat % 2 ^ t = 0 := by
  induction l with
  | nil => simp [sumEval]
  | cons p r ih =>
      obtain ⟨a, k⟩ := p
      simp only [sumEval]
      apply toNat_mod_add ht
      · exact toNat_mod_mul ht _ _ (h _ (List.mem_cons_self ..))
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **The residue test is sound**: the two forms are never equal. -/
theorem apart_sound {n : Nat} (x y : Lin n) (h : apart x y = true) (ρ : IEnv n) :
    x.eval ρ ≠ y.eval ρ := by
  simp only [apart, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨t, ht, hall, hc⟩ := h
  have ht' : t ≤ n := by omega
  intro heq
  have hs := sumEval_mod ht' ρ _ hall
  rw [sumEval_diff] at hs
  have : sumEval ρ x.coef - sumEval ρ y.coef = y.c - x.c := by
    simp only [Lin.eval] at heq; grind
  rw [this] at hs
  exact hc hs

/-! ## The leaf test (`LeafDecider`) -/

/-- `combine`: every sum (or difference) of a leaf of each side; empty over the cap. -/
def combine {n : Nat} (cap : Nat) (xs ys : List (Lin n)) (k : BitVec n) : List (Lin n) :=
  if xs.length * ys.length ≤ cap then
    xs.flatMap (fun x => ys.map (fun y => x.add (y.scale k)))
  else []

/-- `LeafDecider::leaves` (`Ackermann.hh:234-268`), with the leaf cap
(`kMaxLeaves`) and the layout values. -/
def leaves {n : Nat} (cap : Nat) (vals : Values n) : Idx n → List (Lin n)
  | .ite cd t e =>
      let r := leaves cap vals t ++ leaves cap vals e
      if r.length ≤ cap ∧ r ≠ [] then r else [lin vals (.ite cd t e)]
  | .add a b =>
      let r := combine cap (leaves cap vals a) (leaves cap vals b) 1
      if r = [] then [lin vals (.add a b)] else r
  | .sub a b =>
      let r := combine cap (leaves cap vals a) (leaves cap vals b) (-1)
      if r = [] then [lin vals (.sub a b)] else r
  | t => [lin vals t]

/-- Some leaf form has the term's value. -/
theorem leaves_cover {n : Nat} (cap : Nat) (vals : Values n) (ρ : IEnv n)
    (hv : ValuesHold vals ρ) (t : Idx n) :
    ∃ l ∈ leaves cap vals t, l.eval ρ = t.eval ρ := by
  induction t with
  | ite cd t e iht ihe =>
      simp only [leaves]; split
      · obtain ⟨lt, hlt, et⟩ := iht vals ρ hv; obtain ⟨le, hle, ee⟩ := ihe vals ρ hv
        simp only [Idx.eval]
        split
        · exact ⟨lt, List.mem_append_left _ hlt, et⟩
        · exact ⟨le, List.mem_append_right _ hle, ee⟩
      · exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
  | add a b iha ihb =>
      simp only [leaves]; split
      · exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
      · rename_i hne
        obtain ⟨la, hla, ea⟩ := iha vals ρ hv; obtain ⟨lb, hlb, eb⟩ := ihb vals ρ hv
        unfold combine at hne ⊢
        split
        · refine ⟨la.add (lb.scale 1), ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨la, hla, List.mem_map.mpr ⟨lb, hlb, rfl⟩⟩
          · simp only [Lin.eval_add, Lin.eval_scale, ea, eb, Idx.eval]; grind
        · simp_all
  | sub a b iha ihb =>
      simp only [leaves]; split
      · exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
      · rename_i hne
        obtain ⟨la, hla, ea⟩ := iha vals ρ hv; obtain ⟨lb, hlb, eb⟩ := ihb vals ρ hv
        unfold combine at hne ⊢
        split
        · refine ⟨la.add (lb.scale (-1)), ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨la, hla, List.mem_map.mpr ⟨lb, hlb, rfl⟩⟩
          · simp only [Lin.eval_add, Lin.eval_scale, ea, eb, Idx.eval]; grind
        · simp_all
  | atom a => exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
  | num c => exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
  | neg a _ => exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
  | mul a b _ _ => exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩
  | _ => exact ⟨_, List.mem_singleton_self _, eval_lin vals ρ hv _⟩

/-- `LeafDecider::neverEqual`: no leaf of one can equal a leaf of the other. -/
def neverEqual {n : Nat} (cap : Nat) (vals : Values n) (a b : Idx n) : Bool :=
  (leaves cap vals a).all fun x => (leaves cap vals b).all fun y => apart x y

/-- **The leaf test is sound** in every model where the layout values hold. -/
theorem neverEqual_sound {n : Nat} (cap : Nat) (vals : Values n) (a b : Idx n)
    (h : neverEqual cap vals a b = true) (ρ : IEnv n) (hv : ValuesHold vals ρ) :
    a.eval ρ ≠ b.eval ρ := by
  obtain ⟨x, hx, ex⟩ := leaves_cover cap vals ρ hv a
  obtain ⟨y, hy, ey⟩ := leaves_cover cap vals ρ hv b
  simp only [neverEqual, List.all_eq_true] at h
  rw [← ex, ← ey]
  exact apart_sound x y (h x hx y hy) ρ

end SeaM.Boundary.Linear
