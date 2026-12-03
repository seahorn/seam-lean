-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.RangeIn

/-! # ARM: the address range map, as the C++ computes it

A model of `AddrRangeAnalysis` (sea-mlir cfe9cc3,
`include/sea/Expr/AddrRangeMap.hh`) and the proof of its per-entry claim
(`AddrRangeMap.hh:24-27`): for every environment, the value of a term `t`
whose map is not top is `b + o (mod 2^w)` for an integer `o` in the
interval of the entry of the provenance `b` of `t` (the base of the bvadd
under the ites that select the leaf, `AddrRangeMap.hh:37-46`; the key
`none` is the absolute entry `kAbs`, with base `0`).

The model follows the C++ operation by operation:

* `Rng` is `AddrRange` (`:86-245`) at one width `w`: `mk` is `range`
  (the whole signed range is top), `join`, `meet`, `add` (a bound that leaves
  the signed range gives top: `sadd_ov`).
* `AMap` is `AddrRangeMap` (`:247-578`): `insertE` is `insert`, `join` the
  merge, `add` the pairwise sum (base + base gives top), `disjoint` the
  Theorem-4 test with the size-0 drop and the A-SEP flag.
* `alpha` is `AddrRangeAnalysis::leaf` / `node` (`:582-689`) over `ATerm`,
  the term forms the C++ distinguishes: numerals, registered bases, leaves
  (selects, constants: some number), `bvadd`, `ite`, observation markers
  (ADDR / to_int / to_bits), `from_int` / `from_bits`, `ptr.index` nodes, and
  any other operator.

Modelling choices (all conservative directions of the C++):
* one width `w` for every interval. The C++ gives top (join, add) or a
  non-bottom meet on a width mismatch, which only loses precision.
* an n-ary `bvadd` is the left fold of the binary `add` (the C++ loop
  `acc = acc.add(arg_i)`; its early exit on top is the same value, since
  top absorbs `add`). Any other operator is binary `op i a b` (an operator of
  other arity nests: its value is unconstrained and only `mentionsBase` of
  the arguments is read).
* the order of the entries of a map (sorted by key in the C++) is not
  modelled: every statement is about `find`.
* `ptr.index`'s `c` is the C++ `constant + byteOffset`. -/
namespace SeaM.Pointer.Arm

/-- The signed bounds of `w`-bit offsets. -/
def smin (w : Nat) : Int := -(2 : Int) ^ (w - 1)
def smax (w : Nat) : Int := (2 : Int) ^ (w - 1) - 1

/-- `AddrRange`: bottom, `[lo, hi]`, top. -/
inductive Rng where
  | bot
  | rng (lo hi : Int)
  | top
  deriving DecidableEq, Repr

namespace Rng

/-- `AddrRange::range` (`:102-113`): the whole signed range is top. -/
def mk (w : Nat) (lo hi : Int) : Rng :=
  if lo = smin w ∧ hi = smax w then .top else .rng lo hi

/-- `AddrRange::point`. -/
def point (w : Nat) (v : Int) : Rng := mk w v v

/-- `AddrRange::join` (`:143-162`, `mutant = 0`). -/
def join (w : Nat) : Rng → Rng → Rng
  | .bot, o => o
  | r, .bot => r
  | .top, _ => .top
  | _, .top => .top
  | .rng l₁ h₁, .rng l₂ h₂ => mk w (min l₁ l₂) (max h₁ h₂)

/-- `AddrRange::meet` (`:166-180`). -/
def meet (w : Nat) : Rng → Rng → Rng
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, o => o
  | r, .top => r
  | .rng l₁ h₁, .rng l₂ h₂ =>
    if min h₁ h₂ < max l₁ l₂ then .bot else mk w (max l₁ l₂) (min h₁ h₂)

/-- In the signed `w`-bit range (no `sadd_ov` overflow). -/
def fits (w : Nat) (v : Int) : Bool := decide (smin w ≤ v ∧ v ≤ smax w)

/-- `AddrRange::add` (`:185-202`): `[a + a', b + b']`, top when a bound
overflows. -/
def add (w : Nat) : Rng → Rng → Rng
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, _ => .top
  | _, .top => .top
  | .rng l₁ h₁, .rng l₂ h₂ =>
    if fits w (l₁ + l₂) && fits w (h₁ + h₂) then mk w (l₁ + l₂) (h₁ + h₂) else .top

/-- The claim of an interval for an offset `x` (`:24-27`): `x = o mod 2^w`
for an integer `o` in it. Top says nothing; bottom holds of no offset. -/
def Holds (w : Nat) : Rng → BitVec w → Prop
  | .bot, _ => False
  | .top, _ => True
  | .rng lo hi, x => ∃ o, lo ≤ o ∧ o ≤ hi ∧ x = BitVec.ofInt w o

/-- The invariant of a `Rng` value of the C++ (`:24-25`): bounds in the
signed range, `lo ≤ hi`. -/
def WF (w : Nat) : Rng → Prop
  | .rng lo hi => smin w ≤ lo ∧ lo ≤ hi ∧ hi ≤ smax w
  | _ => True

end Rng

/-- A key: `some k` the registered object of order `k`, `none` the absolute
entry `kAbs`. -/
abbrev Key := Option Nat

abbrev Ent := Key × Rng

/-- `AddrRangeMap`: top, or a list of entries (one per key). -/
inductive AMap where
  | top
  | ents (es : List Ent)
  deriving Repr

/-- The interval of a key (`find`). -/
def findE (k : Key) : List Ent → Option Rng
  | [] => none
  | e :: es => if e.1 = k then some e.2 else findE k es

/-- `AddrRangeMap::insert` (`:564-575`): join `r` into the entry of `k`;
bottom is skipped. -/
def insertE (w : Nat) (k : Key) (r : Rng) (es : List Ent) : List Ent :=
  if r = .bot then es else go es
where
  go : List Ent → List Ent
    | [] => [(k, r)]
    | e :: es => if e.1 = k then (e.1, e.2.join w r) :: es else e :: go es

namespace AMap

def absolute (r : Rng) : AMap := .ents [(none, r)]
def absTop : AMap := absolute .top

/-- `AddrRangeMap::join` (`:293-317`): the union of the keys, the join of the
intervals of a common key. -/
def join (w : Nat) : AMap → AMap → AMap
  | .top, _ => .top
  | _, .top => .top
  | .ents as, .ents bs => .ents (bs.foldl (fun acc e => insertE w e.1 e.2 acc) as)

/-- The key of the sum of two entries (`:329-334`): absolute + k = k; base +
base: none (the whole sum is top). -/
def combine : Key → Key → Option Key
  | none, k => some k
  | k, none => some k
  | some _, some _ => none

/-- The pairs `a + b` of `add`, into `acc` (`none`: top). -/
def addPairs (w : Nat) (acc : Option (List Ent)) (a : Ent) (bs : List Ent) :
    Option (List Ent) :=
  bs.foldl (fun acc b => acc.bind fun l =>
    (combine a.1 b.1).map fun k => insertE w k (a.2.add w b.2) l) acc

/-- `AddrRangeMap::add` (`:325-339`). -/
def add (w : Nat) : AMap → AMap → AMap
  | .top, _ => .top
  | _, .top => .top
  | .ents as, .ents bs =>
    match as.foldl (fun acc a => addPairs w acc a bs) (some []) with
    | none => .top
    | some l => .ents l

def isTop : AMap → Bool
  | .top => true
  | _ => false

/-- Some entry has a range (the C++ `n != 0` of a `ptr.index`, `:643-648`). -/
def hasRange : AMap → Bool
  | .top => false
  | .ents es => es.any fun e => match e.2 with | .rng _ _ => true | _ => false

/-- Every interval is well formed. -/
def WF (w : Nat) : AMap → Prop
  | .top => True
  | .ents es => ∀ e ∈ es, Rng.WF w e.2 ∧ e.2 ≠ .bot

end AMap

/-! ## The terms ARM reads -/

mutual
inductive ATerm where
  /-- a numeral (its value is the residue of `v`) -/
  | num (v : Int)
  /-- a registered base `obj.k` (or its erased twin) -/
  | base (k : Nat)
  /-- a select, a symbolic constant, a store: not looked into -/
  | leaf (i : Nat)
  /-- `bvadd` -/
  | add (a b : ATerm)
  /-- `ite`; the condition is not looked at -/
  | ite (c : Nat) (t e : ATerm)
  /-- ADDR, `ptr.to_int`, `ptr.to_bits`: the address of the argument -/
  | obs (a : ATerm)
  /-- `ptr.from_int`, `ptr.from_bits` -/
  | fromInt (a : ATerm)
  /-- `ptr.index b [x_k s_k] c` with `c` the constant plus the byte offset -/
  | index (b : ATerm) (ix : AIdx) (c : Int)
  /-- any other operator (its value is not constrained here) -/
  | op (i : Nat) (a b : ATerm)
inductive AIdx where
  | nil
  | cons (x : ATerm) (s : Int) (rest : AIdx)
end

/-- An environment: base addresses, leaf values, conditions, and the values
of the other operators. -/
structure Env (w : Nat) where
  base : Nat → BitVec w
  leaf : Nat → BitVec w
  cond : Nat → Bool
  op : Nat → BitVec w

mutual
/-- The value (the C++ semantics: wrapped `w`-bit arithmetic; a `ptr.index`
is `b + Σ x_k s_k + c`, `ExprOpPtr.hh:719-742`). -/
def ATerm.eval {w : Nat} (ρ : Env w) : ATerm → BitVec w
  | .num v => BitVec.ofInt w v
  | .base k => ρ.base k
  | .leaf i => ρ.leaf i
  | .add a b => a.eval ρ + b.eval ρ
  | .ite c t e => if ρ.cond c then t.eval ρ else e.eval ρ
  | .obs a => a.eval ρ
  | .fromInt a => a.eval ρ
  | .index b ix c => b.eval ρ + ix.eval ρ + BitVec.ofInt w c
  | .op i _ _ => ρ.op i
def AIdx.eval {w : Nat} (ρ : Env w) : AIdx → BitVec w
  | .nil => 0
  | .cons x s r => x.eval ρ * BitVec.ofInt w s + r.eval ρ
end

/-- `AddrRangeAnalysis::Info`. -/
structure Info where
  map : AMap
  mb : Bool

/-- The stride the C++ tests (`:653-659`): reduced mod `2^w` when the base's
map has a range (`n != 0`), as stored otherwise. -/
def redStride (w : Nat) (n : Bool) (s : Int) : Int := if n then s % 2 ^ w else s

mutual
/-- `AddrRangeAnalysis::alpha` (`leaf`, `node`, `:582-689`). -/
def alpha (w : Nat) : ATerm → Info
  | .num v => ⟨.absolute (.point w (BitVec.ofInt w v).toInt), false⟩
  | .base k => ⟨.ents [(some k, .point w 0)], true⟩
  | .leaf _ => ⟨.absTop, false⟩
  | .add a b => ⟨(alpha w a).map.add w (alpha w b).map, (alpha w a).mb || (alpha w b).mb⟩
  | .ite _ t e => ⟨(alpha w t).map.join w (alpha w e).map, (alpha w t).mb || (alpha w e).mb⟩
  | .obs a => alpha w a
  | .fromInt a => match a with
    | .num v => ⟨.absolute (.point w (BitVec.ofInt w v).toInt), false⟩
    | _ => ⟨.absTop, false⟩
  | .index b ix c =>
    let ib := alpha w b
    let mb := ib.mb || alphaIdxMb w ix
    if ib.map.isTop then ⟨.top, mb⟩ else
    let n := ib.map.hasRange
    let acc := alphaIdx w n ix ib.map
    if acc.isTop || !n then ⟨acc, mb⟩ else
    let r := c % 2 ^ w
    if r ≠ 0 then ⟨acc.add w (.absolute (.point w (BitVec.ofInt w r).toInt)), mb⟩
    else ⟨acc, mb⟩
  | .op _ a b =>
    let mb := (alpha w a).mb || (alpha w b).mb
    ⟨if mb then .top else .absTop, mb⟩
/-- The index loop of a `ptr.index` (`:642-657`). -/
def alphaIdx (w : Nat) (n : Bool) : AIdx → AMap → AMap
  | .nil, acc => acc
  | .cons x s r, acc =>
    let s' := redStride w n s
    let acc' :=
      if s' = 0 then acc
      else if s' = 1 then acc.add w (alpha w x).map
      else acc.add w (if (alpha w x).mb then .top else .absTop)
    alphaIdx w n r acc'
def alphaIdxMb (w : Nat) : AIdx → Bool
  | .nil => false
  | .cons x _ r => (alpha w x).mb || alphaIdxMb w r
end

/-! ## Provenance

The leaf provenance of a term in an environment (`AddrRangeMap.hh:37-46`): the
base of the bvadd under the ites that the environment selects; `none`
(absolute) for a number. It is only meaningful when the map is not top. -/

/-- The provenance of a sum: the base side (`combine` when one is absolute). -/
def provAdd : Key → Key → Key
  | none, k => k
  | k, _ => k

mutual
def prov {w : Nat} (ρ : Env w) : ATerm → Key
  | .num _ => none
  | .base k => some k
  | .leaf _ => none
  | .add a b => provAdd (prov ρ a) (prov ρ b)
  | .ite c t e => if ρ.cond c then prov ρ t else prov ρ e
  | .obs a => prov ρ a
  | .fromInt _ => none
  | .index b ix _ => provIdx ρ (alpha w b).map.hasRange ix (prov ρ b)
  | .op _ _ _ => none
def provIdx {w : Nat} (ρ : Env w) (n : Bool) : AIdx → Key → Key
  | .nil, k => k
  | .cons x s r, k =>
    let s' := redStride w n s
    provIdx ρ n r (if s' = 1 then provAdd k (prov ρ x) else k)
end

@[simp] theorem provAdd_none (k : Key) : provAdd k none = k := by cases k <;> rfl

/-- The base value of a key (`0` for the absolute entry). -/
def keyBase {w : Nat} (ρ : Env w) : Key → BitVec w
  | none => 0
  | some k => ρ.base k

/-- The per-entry claim of a map for a value `v` with provenance `k`: top, or
the entry of `k` holds of `v - base(k)`. -/
def Claim {w : Nat} (ρ : Env w) (m : AMap) (k : Key) (v : BitVec w) : Prop :=
  match m with
  | .top => True
  | .ents es => ∃ r, findE k es = some r ∧ Rng.Holds w r (v - keyBase ρ k)

/-! ## Interval lemmas -/
namespace Rng

theorem holds_mk {w : Nat} {lo hi o : Int} {x : BitVec w} (h1 : lo ≤ o) (h2 : o ≤ hi)
    (hx : x = BitVec.ofInt w o) : Holds w (mk w lo hi) x := by
  unfold mk; split
  · trivial
  · exact ⟨o, h1, h2, hx⟩

theorem ne_bot_of_holds {w : Nat} {r : Rng} {x : BitVec w} (h : Holds w r x) : r ≠ .bot := by
  rintro rfl; exact h

theorem holds_join_left {w : Nat} {r : Rng} (r' : Rng) {x : BitVec w} (h : Holds w r x) :
    Holds w (join w r r') x := by
  cases r with
  | bot => exact h.elim
  | top => cases r' <;> trivial
  | rng l h' =>
    obtain ⟨o, h1, h2, hx⟩ := h
    cases r' with
    | bot => exact ⟨o, h1, h2, hx⟩
    | top => trivial
    | rng l₂ h₂ => exact holds_mk (by omega) (by omega) hx

theorem holds_join_right {w : Nat} (r : Rng) {r' : Rng} {x : BitVec w} (h : Holds w r' x) :
    Holds w (join w r r') x := by
  cases r' with
  | bot => exact h.elim
  | top => cases r <;> trivial
  | rng l h' =>
    obtain ⟨o, h1, h2, hx⟩ := h
    cases r with
    | bot => exact ⟨o, h1, h2, hx⟩
    | top => trivial
    | rng l₂ h₂ => exact holds_mk (by omega) (by omega) hx

theorem holds_add {w : Nat} {r₁ r₂ : Rng} {x₁ x₂ : BitVec w} (h₁ : Holds w r₁ x₁)
    (h₂ : Holds w r₂ x₂) : Holds w (add w r₁ r₂) (x₁ + x₂) := by
  cases r₁ with
  | bot => exact h₁.elim
  | top => cases r₂ with
    | bot => exact h₂.elim
    | _ => trivial
  | rng l₁ u₁ =>
    cases r₂ with
    | bot => exact h₂.elim
    | top => trivial
    | rng l₂ u₂ =>
      obtain ⟨o₁, a₁, b₁, e₁⟩ := h₁
      obtain ⟨o₂, a₂, b₂, e₂⟩ := h₂
      simp only [add]
      split
      · exact holds_mk (o := o₁ + o₂) (by omega) (by omega) (by rw [e₁, e₂, BitVec.ofInt_add])
      · trivial

/-- A top interval stays top under a join. -/
theorem join_top_left (w : Nat) (r : Rng) : join w .top r = .top := by cases r <;> rfl
theorem join_top_right (w : Nat) (r : Rng) : join w r .top = .top := by cases r <;> rfl
theorem add_top_left (w : Nat) {r : Rng} (h : r ≠ .bot) : add w .top r = .top := by
  cases r <;> simp_all [add]

end Rng

/-! ## Map lemmas -/

/-- The entry of `k` in `es` holds of `x`. -/
def Cov (w : Nat) (es : List Ent) (k : Key) (x : BitVec w) : Prop :=
  ∃ r, findE k es = some r ∧ Rng.Holds w r x

theorem findE_mem {k : Key} {es : List Ent} {r : Rng} (h : findE k es = some r) :
    (k, r) ∈ es := by
  induction es with
  | nil => simp [findE] at h
  | cons e es ih =>
    by_cases he : e.1 = k
    · simp only [findE, he, ↓reduceIte, Option.some.injEq] at h
      subst h; subst he; simp
    · simp only [findE, he, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem findE_cons {k : Key} {e : Ent} {es : List Ent} :
    findE k (e :: es) = if e.1 = k then some e.2 else findE k es := rfl

theorem cov_insert_go_other {w : Nat} {es : List Ent} {k k' : Key} {r' : Rng} {x : BitVec w}
    (h : Cov w es k x) : Cov w (insertE.go w k' r' es) k x := by
  induction es with
  | nil => obtain ⟨r, hr, _⟩ := h; simp [findE] at hr
  | cons e es ih =>
    obtain ⟨r, hr, hx⟩ := h
    rw [findE_cons] at hr
    by_cases he : e.1 = k'
    · simp only [insertE.go, he, ↓reduceIte]
      by_cases hk : e.1 = k
      · simp only [hk, ↓reduceIte, Option.some.injEq] at hr; subst hr
        refine ⟨Rng.join w e.2 r', ?_, Rng.holds_join_left r' hx⟩
        rw [findE_cons]; simp [← hk, he]
      · simp only [hk, ↓reduceIte] at hr
        refine ⟨r, ?_, hx⟩
        rw [findE_cons]; simp only [← he]; simp [hk, hr]
    · simp only [insertE.go, he, ↓reduceIte]
      by_cases hk : e.1 = k
      · simp only [hk, ↓reduceIte, Option.some.injEq] at hr; subst hr
        exact ⟨_, by rw [findE_cons]; simp [hk], hx⟩
      · simp only [hk, ↓reduceIte] at hr
        obtain ⟨r₂, h₂, hx₂⟩ := ih ⟨r, hr, hx⟩
        exact ⟨r₂, by rw [findE_cons]; simp [hk, h₂], hx₂⟩

theorem cov_insert_other {w : Nat} {es : List Ent} {k k' : Key} {r' : Rng} {x : BitVec w}
    (h : Cov w es k x) : Cov w (insertE w k' r' es) k x := by
  unfold insertE; split
  · exact h
  · exact cov_insert_go_other h

theorem cov_insert_self {w : Nat} (es : List Ent) (k : Key) {r : Rng} {x : BitVec w}
    (h : Rng.Holds w r x) : Cov w (insertE w k r es) k x := by
  unfold insertE
  rw [ite_eq_right (Rng.ne_bot_of_holds h)]
  induction es with
  | nil => exact ⟨r, by simp [insertE.go, findE], h⟩
  | cons e es ih =>
    by_cases he : e.1 = k
    · simp only [insertE.go, he, ↓reduceIte]
      exact ⟨Rng.join w e.2 r, by rw [findE_cons]; simp, Rng.holds_join_right _ h⟩
    · simp only [insertE.go, he, ↓reduceIte]
      obtain ⟨r', hr', hx⟩ := ih
      exact ⟨r', by rw [findE_cons]; simp [he, hr'], hx⟩

theorem cov_fold_insert {w : Nat} (bs : List Ent) {acc : List Ent} {k : Key} {x : BitVec w}
    (h : Cov w acc k x) :
    Cov w (bs.foldl (fun acc e => insertE w e.1 e.2 acc) acc) k x := by
  induction bs generalizing acc with
  | nil => exact h
  | cons b bs ih => exact ih (cov_insert_other h)

theorem cov_fold_insert_src {w : Nat} (bs : List Ent) (acc : List Ent) {k : Key} {x : BitVec w}
    (h : Cov w bs k x) :
    Cov w (bs.foldl (fun acc e => insertE w e.1 e.2 acc) acc) k x := by
  induction bs generalizing acc with
  | nil => obtain ⟨r, hr, _⟩ := h; simp [findE] at hr
  | cons b bs ih =>
    obtain ⟨r, hr, hx⟩ := h
    simp only [List.foldl_cons]
    simp only [findE] at hr
    split at hr
    · cases hr; rename_i hk
      apply cov_fold_insert
      rw [← hk]; exact cov_insert_self _ _ hx
    · exact ih _ ⟨r, hr, hx⟩

theorem keyBase_sub {w : Nat} (ρ : Env w) (k : Key) (v : BitVec w) :
    keyBase ρ k + (v - keyBase ρ k) = v := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

namespace AMap

theorem claim_join_left {w : Nat} {ρ : Env w} {m₁ : AMap} (m₂ : AMap) {k : Key} {v : BitVec w}
    (h : Claim ρ m₁ k v) : Claim ρ (m₁.join w m₂) k v := by
  cases m₁ with
  | top => trivial
  | ents as => cases m₂ with
    | top => trivial
    | ents bs => exact cov_fold_insert bs h

theorem claim_join_right {w : Nat} {ρ : Env w} (m₁ : AMap) {m₂ : AMap} {k : Key} {v : BitVec w}
    (h : Claim ρ m₂ k v) : Claim ρ (m₁.join w m₂) k v := by
  cases m₂ with
  | top => cases m₁ <;> trivial
  | ents bs => cases m₁ with
    | top => trivial
    | ents as => exact cov_fold_insert_src bs as h

/-- The step of `addPairs`. -/
abbrev pairStep (w : Nat) (a : Ent) : Option (List Ent) → Ent → Option (List Ent) :=
  fun acc b => acc.bind fun l => (combine a.1 b.1).map fun k => insertE w k (a.2.add w b.2) l

theorem pair_fold_none (w : Nat) (a : Ent) (bs : List Ent) :
    bs.foldl (pairStep w a) none = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [List.foldl_cons, pairStep] using ih

/-- What a successful `addPairs` keeps and adds. -/
theorem pair_fold_some {w : Nat} (a : Ent) (bs : List Ent) {l₀ l : List Ent}
    (h : bs.foldl (pairStep w a) (some l₀) = some l) :
    (∀ k (x : BitVec w), Cov w l₀ k x → Cov w l k x) ∧
    ∀ b ∈ bs, ∃ k, combine a.1 b.1 = some k ∧
      ∀ x : BitVec w, Rng.Holds w (a.2.add w b.2) x → Cov w l k x := by
  induction bs generalizing l₀ with
  | nil => cases h; exact ⟨fun _ _ h => h, by simp⟩
  | cons b bs ih =>
    simp only [List.foldl_cons, pairStep, Option.bind_some] at h
    cases hc : combine a.1 b.1 with
    | none =>
      rw [hc] at h; simp only [Option.map_none] at h
      rw [pair_fold_none] at h; cases h
    | some k =>
      rw [hc] at h; simp only [Option.map_some] at h
      obtain ⟨hm, hb⟩ := ih h
      refine ⟨fun k' x hx => hm _ _ (cov_insert_other hx), ?_⟩
      intro b' hb'
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact ⟨k, hc, fun x hx => hm _ _ (cov_insert_self _ _ hx)⟩
      · exact hb b' hb'

abbrev outerStep (w : Nat) (bs : List Ent) : Option (List Ent) → Ent → Option (List Ent) :=
  fun acc a => addPairs w acc a bs

theorem outer_fold_none (w : Nat) (as bs : List Ent) :
    as.foldl (outerStep w bs) none = none := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, outerStep, addPairs]
    rw [show bs.foldl _ none = bs.foldl (pairStep w a) none from rfl, pair_fold_none]; exact ih

theorem outer_fold_some {w : Nat} (as bs : List Ent) {l₀ l : List Ent}
    (h : as.foldl (outerStep w bs) (some l₀) = some l) :
    ∀ a ∈ as, ∀ b ∈ bs, ∃ k, combine a.1 b.1 = some k ∧
      ∀ x : BitVec w, Rng.Holds w (a.2.add w b.2) x → Cov w l k x := by
  induction as generalizing l₀ with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, outerStep] at h
    cases hp : addPairs w (some l₀) a bs with
    | none => rw [hp, outer_fold_none] at h; cases h
    | some l₁ =>
      rw [hp] at h
      have hm : ∀ k (x : BitVec w), Cov w l₁ k x → Cov w l k x := by
        -- the rest of the outer fold keeps every entry
        clear ih hp
        induction as generalizing l₁ with
        | nil => cases h; exact fun _ _ h => h
        | cons a' as ih' =>
          simp only [List.foldl_cons, outerStep] at h
          cases hp' : addPairs w (some l₁) a' bs with
          | none => rw [hp', outer_fold_none] at h; cases h
          | some l₂ =>
            rw [hp'] at h
            have := (pair_fold_some a' bs hp').1
            exact fun k x hx => ih' l₂ h k x (this k x hx)
      intro a' ha' b hb
      rcases List.mem_cons.mp ha' with rfl | ha'
      · obtain ⟨k, hk, hx⟩ := (pair_fold_some a' bs hp).2 b hb
        exact ⟨k, hk, fun x h' => hm _ _ (hx x h')⟩
      · exact ih h a' ha' b hb

theorem keyBase_combine {w : Nat} (ρ : Env w) {k₁ k₂ k : Key} (h : combine k₁ k₂ = some k) :
    k = provAdd k₁ k₂ ∧ keyBase ρ k = keyBase ρ k₁ + keyBase ρ k₂ := by
  cases k₁ <;> cases k₂ <;> simp [combine, provAdd, keyBase] at h ⊢ <;> subst h <;> simp

theorem claim_add {w : Nat} {ρ : Env w} {m₁ m₂ : AMap} {k₁ k₂ : Key} {v₁ v₂ : BitVec w}
    (h₁ : Claim ρ m₁ k₁ v₁) (h₂ : Claim ρ m₂ k₂ v₂) :
    Claim ρ (m₁.add w m₂) (provAdd k₁ k₂) (v₁ + v₂) := by
  cases m₁ with
  | top => trivial
  | ents as => cases m₂ with
    | top => trivial
    | ents bs =>
      obtain ⟨r₁, hr₁, hx₁⟩ := h₁
      obtain ⟨r₂, hr₂, hx₂⟩ := h₂
      simp only [add]
      split
      · trivial
      · rename_i l hl
        obtain ⟨k, hk, hc⟩ := outer_fold_some (w := w) as bs hl (k₁, r₁) (findE_mem hr₁)
          (k₂, r₂) (findE_mem hr₂)
        obtain ⟨rfl, hb⟩ := keyBase_combine ρ hk
        have hx := hc _ (Rng.holds_add hx₁ hx₂)
        have he : v₁ + v₂ - keyBase ρ (provAdd k₁ k₂) =
            (v₁ - keyBase ρ k₁) + (v₂ - keyBase ρ k₂) := by
          rw [hb]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        show Cov w l _ _
        rw [he]; exact hx

end AMap

/-! ## Top-only maps (a `ptr.index` whose base map has no range) -/

/-- Every interval is top or bottom (`hasRange = false`). -/
def AllTB (es : List Ent) : Prop := ∀ e ∈ es, e.2 = .top ∨ e.2 = .bot

theorem allTB_of_hasRange {es : List Ent} (h : (AMap.ents es).hasRange = false) : AllTB es := by
  intro e he
  simp only [AMap.hasRange, List.any_eq_false] at h
  have := h e he
  cases hr : e.2 <;> simp_all

theorem join_tb {w : Nat} {r r' : Rng} (h : r = .top ∨ r = .bot) (h' : r' = .top ∨ r' = .bot) :
    Rng.join w r r' = .top ∨ Rng.join w r r' = .bot := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Rng.join]

theorem allTB_insert {w : Nat} {es : List Ent} {k : Key} {r : Rng} (h : AllTB es)
    (hr : r = .top ∨ r = .bot) : AllTB (insertE w k r es) := by
  unfold insertE; split
  · exact h
  · induction es with
    | nil => intro e he; simp [insertE.go] at he; subst he; exact hr
    | cons e es ih =>
      have h0 := h e (List.mem_cons_self ..)
      have hs : AllTB es := fun e' he' => h e' (List.mem_cons_of_mem _ he')
      simp only [insertE.go]; split
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact join_tb h0 hr
        · exact hs e' he'
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact h0
        · exact ih hs e' he'

theorem add_tb {w : Nat} {r : Rng} (h : r = .top ∨ r = .bot) (r' : Rng) :
    Rng.add w r r' = .top ∨ Rng.add w r r' = .bot := by
  rcases h with rfl | rfl <;> cases r' <;> simp [Rng.add]

theorem allTB_pairs {w : Nat} {a : Ent} (hat : a.2 = .top ∨ a.2 = .bot) :
    ∀ (bs l₀ l : List Ent), AllTB l₀ → bs.foldl (AMap.pairStep w a) (some l₀) = some l →
      AllTB l
  | [], l₀, l, h0, h => by cases h; exact h0
  | b :: bs, l₀, l, h0, h => by
    simp only [List.foldl_cons, AMap.pairStep, Option.bind_some] at h
    cases hc : AMap.combine a.1 b.1 with
    | none =>
      rw [hc] at h; simp only [Option.map_none] at h
      rw [AMap.pair_fold_none] at h; cases h
    | some k =>
      rw [hc] at h; simp only [Option.map_some] at h
      exact allTB_pairs hat bs _ l (allTB_insert h0 (add_tb hat _)) h

theorem allTB_outer {w : Nat} (bs : List Ent) :
    ∀ (as l₀ l : List Ent), AllTB as → AllTB l₀ →
      as.foldl (AMap.outerStep w bs) (some l₀) = some l → AllTB l
  | [], l₀, l, _, h0, h => by cases h; exact h0
  | a :: as, l₀, l, ha, h0, h => by
    simp only [List.foldl_cons, AMap.outerStep] at h
    have hat := ha a (List.mem_cons_self ..)
    have has : AllTB as := fun e he => ha e (List.mem_cons_of_mem _ he)
    cases hp : AMap.addPairs w (some l₀) a bs with
    | none => rw [hp, AMap.outer_fold_none] at h; cases h
    | some l₁ =>
      rw [hp] at h
      exact allTB_outer bs as l₁ l has (allTB_pairs hat bs l₀ l₁ h0 hp) h

theorem allTB_add {w : Nat} {as bs l : List Ent} (ha : AllTB as)
    (h : (AMap.ents as).add w (.ents bs) = .ents l) : AllTB l := by
  simp only [AMap.add] at h
  cases hf : as.foldl (fun acc a => AMap.addPairs w acc a bs) (some []) with
  | none => rw [hf] at h; cases h
  | some l' =>
    rw [hf] at h; simp only [AMap.ents.injEq] at h; subst h
    exact allTB_outer bs as [] _ ha (by simp [AllTB]) hf

theorem claim_any_of_allTB {w : Nat} {ρ : Env w} {es : List Ent} {k : Key} {v : BitVec w}
    (ha : AllTB es) (h : Claim ρ (.ents es) k v) (v' : BitVec w) : Claim ρ (.ents es) k v' := by
  obtain ⟨r, hr, hx⟩ := h
  rcases ha _ (findE_mem hr) with h' | h'
  · exact ⟨r, hr, by simp only at h'; rw [h']; trivial⟩
  · simp only at h'; rw [h'] at hx; exact hx.elim

theorem AMap.top_add (w : Nat) (m : AMap) : AMap.top.add w m = .top := rfl

theorem alphaIdx_top {w : Nat} (n : Bool) : ∀ ix : AIdx, alphaIdx w n ix .top = .top
  | .nil => rfl
  | .cons x s r => by
    simp only [alphaIdx, AMap.top_add]; split
    · exact alphaIdx_top n r
    · split <;> exact alphaIdx_top n r

theorem alphaIdx_allTB {w : Nat} (n : Bool) :
    ∀ (ix : AIdx) (es : List Ent), AllTB es →
      alphaIdx w n ix (.ents es) = .top ∨
        ∃ es', alphaIdx w n ix (.ents es) = .ents es' ∧ AllTB es'
  | .nil, es, h => .inr ⟨es, rfl, h⟩
  | .cons x s r, es, h => by
    simp only [alphaIdx]
    have step : ∀ m : AMap, alphaIdx w n r ((AMap.ents es).add w m) = .top ∨
        ∃ es', alphaIdx w n r ((AMap.ents es).add w m) = .ents es' ∧ AllTB es' := by
      intro m
      cases m with
      | top => exact .inl (alphaIdx_top n r)
      | ents bs =>
        cases hm : (AMap.ents es).add w (.ents bs) with
        | top => exact .inl (alphaIdx_top n r)
        | ents l => exact alphaIdx_allTB n r l (allTB_add h hm)
    split
    · exact alphaIdx_allTB n r es h
    · split
      · exact step _
      · exact step _

/-! ## The per-entry claim -/

theorem add_zero' {w : Nat} (y : BitVec w) : y + 0 = y := by simp

theorem claim_point {w : Nat} (ρ : Env w) (v : Int) :
    Claim ρ (.absolute (.point w (BitVec.ofInt w v).toInt)) none (BitVec.ofInt w v) :=
  ⟨_, rfl, Rng.holds_mk (o := (BitVec.ofInt w v).toInt)
    (Int.le_refl _) (Int.le_refl _) (by simp only [keyBase, BitVec.ofInt_toInt]; simp)⟩

theorem claim_absTop {w : Nat} (ρ : Env w) (v : BitVec w) : Claim ρ .absTop none v :=
  ⟨.top, rfl, trivial⟩

theorem claim_top_or_absTop {w : Nat} (ρ : Env w) (b : Bool) (v : BitVec w) :
    Claim ρ (if b then .top else .absTop) none v := by
  split
  · trivial
  · exact claim_absTop ρ v

theorem ofInt_emod_pow (w : Nat) (s : Int) :
    BitVec.ofInt w (s % 2 ^ w) = BitVec.ofInt w s := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  congr 1
  have : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  rw [this, Int.emod_emod]

theorem ofInt_redStride {w : Nat} (n : Bool) (s : Int) :
    BitVec.ofInt w (redStride w n s) = BitVec.ofInt w s := by
  unfold redStride; split
  · exact ofInt_emod_pow w s
  · rfl

mutual
/-- **The ARM claim** (`AddrRangeMap.hh:24-27`, with the provenance of
`:37-46`): for every environment, the map of a term is top, or the entry of
the term's provenance holds of its value minus the provenance's base. -/
theorem alpha_claim {w : Nat} (ρ : Env w) :
    ∀ t : ATerm, Claim ρ (alpha w t).map (prov ρ t) (t.eval ρ)
  | .num v => claim_point ρ v
  | .base k => ⟨Rng.point w 0, by simp [findE, prov], Rng.holds_mk (o := 0)
      (Int.le_refl _) (Int.le_refl _) (by simp [keyBase, prov, ATerm.eval])⟩
  | .leaf _ => claim_absTop ρ _
  | .add a b => AMap.claim_add (alpha_claim ρ a) (alpha_claim ρ b)
  | .ite c t e => by
    simp only [alpha, prov, ATerm.eval]
    split
    · exact AMap.claim_join_left _ (alpha_claim ρ t)
    · exact AMap.claim_join_right _ (alpha_claim ρ e)
  | .obs a => alpha_claim ρ a
  | .fromInt a => by
    cases a <;> first
      | exact claim_point ρ _
      | exact claim_absTop ρ _
  | .index b ix c => by
    have hb := alpha_claim ρ b
    simp only [alpha, prov, ATerm.eval]
    split
    · trivial
    · rename_i hnt
      have hi := alphaIdx_claim ρ (alpha w b).map.hasRange ix _ _ _ hb
      split
      · rename_i hcase
        -- top, or no range in the base's map: every entry is top
        rcases Bool.or_eq_true_iff.mp hcase with ht | hn
        · cases hm : alphaIdx w (alpha w b).map.hasRange ix (alpha w b).map with
          | top => trivial
          | ents _ => rw [hm] at ht; cases ht
        · cases hbm : (alpha w b).map with
          | top => rw [hbm] at hnt; exact absurd rfl hnt
          | ents es0 =>
            have hn' : (AMap.ents es0).hasRange = false := by
              rw [← hbm]; simpa using hn
            simp only [hbm, hn'] at hi ⊢
            rcases alphaIdx_allTB false ix es0 (allTB_of_hasRange hn') with h' | ⟨es', h', ha⟩
            · rw [h']; trivial
            · rw [h'] at hi ⊢; exact claim_any_of_allTB ha hi _
      · split
        · have := AMap.claim_add hi (claim_point ρ (c % 2 ^ w))
          simp only [provAdd_none] at this
          have hc : BitVec.ofInt w (c % 2 ^ w) = BitVec.ofInt w c := ofInt_emod_pow w c
          rw [hc] at this ⊢; exact this
        · rename_i hr
          have hc : BitVec.ofInt w c = 0 := by
            simp only [ne_eq, Decidable.not_not] at hr
            rw [← ofInt_emod_pow, hr]; rfl
          rw [hc, add_zero']; exact hi
  | .op _ a b => claim_top_or_absTop ρ _ _
/-- The index loop keeps the claim, adding `x_k * s_k` to the value. -/
theorem alphaIdx_claim {w : Nat} (ρ : Env w) (n : Bool) :
    ∀ (ix : AIdx) (acc : AMap) (k : Key) (v : BitVec w), Claim ρ acc k v →
      Claim ρ (alphaIdx w n ix acc) (provIdx ρ n ix k) (v + ix.eval ρ)
  | .nil, acc, k, v, h => by simpa [alphaIdx, provIdx, AIdx.eval] using h
  | .cons x s r, acc, k, v, h => by
    simp only [alphaIdx, provIdx, AIdx.eval]
    have hx := alpha_claim ρ x
    have e : v + (x.eval ρ * BitVec.ofInt w s + r.eval ρ) =
        (v + x.eval ρ * BitVec.ofInt w (redStride w n s)) + r.eval ρ := by
      rw [ofInt_redStride]; ac_rfl
    rw [e]
    split
    · rename_i h0
      have hs : x.eval ρ * BitVec.ofInt w (redStride w n s) = 0 := by rw [h0]; simp
      rw [hs, add_zero']
      have h1 : redStride w n s ≠ 1 := by omega
      try simp only [h1, ↓reduceIte]
      exact alphaIdx_claim ρ n r acc k v h
    · split
      · rename_i h1
        have h1' : x.eval ρ * BitVec.ofInt w (redStride w n s) = x.eval ρ := by rw [h1]; simp
        rw [h1']
        exact alphaIdx_claim ρ n r _ _ _ (AMap.claim_add h hx)
      · rename_i h1
        have := AMap.claim_add h (claim_top_or_absTop ρ (alpha w x).mb
          (x.eval ρ * BitVec.ofInt w (redStride w n s)))
        simp only [provAdd_none] at this
        exact alphaIdx_claim ρ n r _ _ _ this
end

/-! ## The interval invariant (`AddrRangeMap.hh:24-25`) -/

/-- An interval value of the C++: well formed, not bottom (no entry is bottom). -/
def Good (w : Nat) (r : Rng) : Prop := Rng.WF w r ∧ r ≠ .bot

theorem good_mk {w : Nat} {lo hi : Int} (h1 : smin w ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ smax w) :
    Good w (Rng.mk w lo hi) := by
  unfold Rng.mk; split
  · exact ⟨trivial, by simp⟩
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩

theorem pow2_pos' (k : Nat) : (0 : Int) < 2 ^ k := by
  have := Nat.two_pow_pos k
  have h : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
  omega

theorem good_top (w : Nat) : Good w .top := ⟨trivial, by simp⟩

theorem good_join {w : Nat} {r r' : Rng} (h : Good w r) (h' : Good w r') :
    Good w (Rng.join w r r') := by
  obtain ⟨hw, hb⟩ := h; obtain ⟨hw', hb'⟩ := h'
  cases r with
  | bot => exact absurd rfl hb
  | top => cases r' <;> exact good_top w
  | rng l u => cases r' with
    | bot => exact absurd rfl hb'
    | top => exact good_top w
    | rng l' u' =>
      simp only [Rng.WF] at hw hw'
      exact good_mk (by omega) (by omega) (by omega)

theorem good_add {w : Nat} {r r' : Rng} (h : Good w r) (h' : Good w r') :
    Good w (Rng.add w r r') := by
  obtain ⟨hw, hb⟩ := h; obtain ⟨hw', hb'⟩ := h'
  cases r with
  | bot => exact absurd rfl hb
  | top => cases r' with
    | bot => exact absurd rfl hb'
    | _ => exact good_top w
  | rng l u => cases r' with
    | bot => exact absurd rfl hb'
    | top => exact good_top w
    | rng l' u' =>
      simp only [Rng.WF] at hw hw'
      simp only [Rng.add]
      split
      · rename_i hf
        simp only [Bool.and_eq_true, Rng.fits, decide_eq_true_eq] at hf
        exact good_mk (by omega) (by omega) (by omega)
      · exact good_top w

/-- Every entry is `Good`. -/
def GoodL (w : Nat) (es : List Ent) : Prop := ∀ e ∈ es, Good w e.2

def AMap.Good (w : Nat) : AMap → Prop
  | .top => True
  | .ents es => GoodL w es

theorem goodL_insert {w : Nat} {es : List Ent} {k : Key} {r : Rng} (h : GoodL w es)
    (hr : r ≠ .bot → Good w r) : GoodL w (insertE w k r es) := by
  unfold insertE; split
  · exact h
  · rename_i hb
    have hr := hr hb
    induction es with
    | nil => intro e he; simp [insertE.go] at he; subst he; exact hr
    | cons e es ih =>
      have h0 := h e (List.mem_cons_self ..)
      have hs : GoodL w es := fun e' he' => h e' (List.mem_cons_of_mem _ he')
      simp only [insertE.go]; split
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact good_join h0 hr
        · exact hs e' he'
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact h0
        · exact ih hs e' he'

theorem good_join_map {w : Nat} {m m' : AMap} (h : m.Good w) (h' : m'.Good w) :
    (m.join w m').Good w := by
  cases m with
  | top => trivial
  | ents as => cases m' with
    | top => trivial
    | ents bs =>
      have h₁ : GoodL w as := h
      have h₂ : GoodL w bs := h'
      show GoodL w (bs.foldl _ as)
      clear h h'
      induction bs generalizing as with
      | nil => exact h₁
      | cons b bs ih =>
        exact ih _ (goodL_insert h₁ (fun _ => h₂ b (List.mem_cons_self ..)))
          (fun e he => h₂ e (List.mem_cons_of_mem _ he))

theorem goodL_pairs {w : Nat} {a : Ent} (ha : Good w a.2) :
    ∀ (bs l₀ l : List Ent), GoodL w bs → GoodL w l₀ →
      bs.foldl (AMap.pairStep w a) (some l₀) = some l → GoodL w l
  | [], l₀, l, _, h0, h => by cases h; exact h0
  | b :: bs, l₀, l, hb, h0, h => by
    simp only [List.foldl_cons, AMap.pairStep, Option.bind_some] at h
    cases hc : AMap.combine a.1 b.1 with
    | none =>
      rw [hc] at h; simp only [Option.map_none] at h
      rw [AMap.pair_fold_none] at h; cases h
    | some k =>
      rw [hc] at h; simp only [Option.map_some] at h
      exact goodL_pairs ha bs _ l (fun e he => hb e (List.mem_cons_of_mem _ he))
        (goodL_insert h0 (fun _ => good_add ha (hb b (List.mem_cons_self ..)))) h

theorem goodL_outer {w : Nat} (bs : List Ent) (hbs : GoodL w bs) :
    ∀ (as l₀ l : List Ent), GoodL w as → GoodL w l₀ →
      as.foldl (AMap.outerStep w bs) (some l₀) = some l → GoodL w l
  | [], l₀, l, _, h0, h => by cases h; exact h0
  | a :: as, l₀, l, ha, h0, h => by
    simp only [List.foldl_cons, AMap.outerStep] at h
    cases hp : AMap.addPairs w (some l₀) a bs with
    | none => rw [hp, AMap.outer_fold_none] at h; cases h
    | some l₁ =>
      rw [hp] at h
      exact goodL_outer bs hbs as l₁ l (fun e he => ha e (List.mem_cons_of_mem _ he))
        (goodL_pairs (ha a (List.mem_cons_self ..)) bs l₀ l₁ hbs h0 hp) h

theorem good_add_map {w : Nat} {m m' : AMap} (h : m.Good w) (h' : m'.Good w) :
    (m.add w m').Good w := by
  cases m with
  | top => trivial
  | ents as => cases m' with
    | top => trivial
    | ents bs =>
      simp only [AMap.add]
      cases hf : as.foldl (fun acc a => AMap.addPairs w acc a bs) (some []) with
      | none => trivial
      | some l => exact goodL_outer bs h' as [] l h (by simp [GoodL]) hf

theorem good_point {w : Nat} (v : BitVec w) : Good w (Rng.point w v.toInt) :=
  good_mk (by have := BitVec.le_toInt v; simp only [smin]; omega) (Int.le_refl _)
    (by have := BitVec.toInt_lt (x := v); simp only [smax]; omega)

theorem good_absTop (w : Nat) : AMap.absTop.Good w := by
  intro e he; simp at he; subst he; exact good_top w

theorem good_absPoint {w : Nat} (v : BitVec w) :
    (AMap.absolute (Rng.point w v.toInt)).Good w := by
  intro e he; simp at he; subst he; exact good_point v

theorem good_ite_top {w : Nat} (b : Bool) : (if b then AMap.top else .absTop).Good w := by
  split
  · trivial
  · exact good_absTop w

mutual
/-- Every map ARM computes is well formed, with no bottom entry. -/
theorem alpha_good (w : Nat) : ∀ t : ATerm, (alpha w t).map.Good w
  | .num v => good_absPoint _
  | .base k => by
    intro e he; simp at he; subst he
    have := pow2_pos' (w - 1)
    exact good_mk (by simp only [smin]; omega) (Int.le_refl _) (by simp only [smax]; omega)
  | .leaf _ => good_absTop w
  | .add a b => good_add_map (alpha_good w a) (alpha_good w b)
  | .ite _ t e => good_join_map (alpha_good w t) (alpha_good w e)
  | .obs a => alpha_good w a
  | .fromInt a => by cases a <;> first | exact good_absPoint _ | exact good_absTop w
  | .index b ix c => by
    simp only [alpha]
    split
    · trivial
    · have hi := alphaIdx_good w (alpha w b).map.hasRange ix _ (alpha_good w b)
      split
      · exact hi
      · split
        · exact good_add_map hi (good_absPoint _)
        · exact hi
  | .op _ a b => good_ite_top _
theorem alphaIdx_good (w : Nat) (n : Bool) :
    ∀ (ix : AIdx) (acc : AMap), acc.Good w → (alphaIdx w n ix acc).Good w
  | .nil, acc, h => h
  | .cons x s r, acc, h => by
    simp only [alphaIdx]
    split
    · exact alphaIdx_good w n r acc h
    · split
      · exact alphaIdx_good w n r _ (good_add_map h (alpha_good w x))
      · exact alphaIdx_good w n r _ (good_add_map h (good_ite_top _))
end

/-! ## Theorem 4: `AddrRangeMap::disjoint` (`AddrRangeMap.hh:396-454`) -/

namespace AMap

/-- `hasAbs` on an entry list. -/
def absL (es : List Ent) : Bool := es.any fun e => e.1 == none
/-- `hasBases` on an entry list. -/
def basesL (es : List Ent) : Bool := es.any fun e => e.1.isSome

/-- `AddrRangeMap::meet` (`:347-371`) on entry lists: the common keys, the
met intervals, bottom dropped. -/
def meetL (w : Nat) (as bs : List Ent) : List Ent :=
  as.filterMap fun a => (findE a.1 bs).bind fun r =>
    if a.2.meet w r = .bot then none else some (a.1, a.2.meet w r)

/-- A base key of an object of size 0 (`!nonZero(key)`). -/
def zeroKey (nz : Nat → Bool) (e : Ent) : Bool :=
  match e.1 with
  | none => false
  | some k => !nz k

/-- The test after the top / bottom checks and the drop (`:432-453`):
`(answer, usedCrossBase)`. -/
def core (w : Nat) (cross : Bool) (nz : Nat → Bool) (ps qs : List Ent) : Bool × Bool :=
  if (absL ps && basesL qs) || (absL qs && basesL ps) then (false, false)
  else if !(meetL w ps qs).isEmpty then (false, false)
  else if !basesL ps || !basesL qs then (true, false)
  else if ps.length = 1 ∧ qs.length = 1 ∧ ps.head?.map (·.1) = qs.head?.map (·.1) then
    (true, false)
  else if !cross then (false, false)
  else if ps.any (zeroKey nz) || qs.any (zeroKey nz) then (false, false)
  else (true, true)

/-- `AddrRangeMap::disjoint`: `(answer, usedCrossBase, usedSize0)`. -/
def disjoint (w : Nat) (cross : Bool) (nz : Nat → Bool) : AMap → AMap → Bool × Bool × Bool
  | .top, _ => (false, false, false)
  | _, .top => (false, false, false)
  | .ents ps, .ents qs =>
    if ps.isEmpty || qs.isEmpty then (true, false, false)
    else
      let p0 := ps.filter fun e => !zeroKey nz e
      let q0 := qs.filter fun e => !zeroKey nz e
      if cross && (ps.any (zeroKey nz) || qs.any (zeroKey nz)) then
        if p0.isEmpty || q0.isEmpty then (true, false, true)
        else
          let r := core w cross nz p0 q0
          (r.1, r.2, r.1)
      else
        let r := core w cross nz ps qs
        (r.1, r.2, false)

end AMap

theorem holds_toInt {w : Nat} (hw : 0 < w) {l h : Int} {x : BitVec w}
    (hg : Rng.WF w (.rng l h)) (hx : Rng.Holds w (.rng l h) x) : l ≤ x.toInt ∧ x.toInt ≤ h := by
  obtain ⟨o, h1, h2, rfl⟩ := hx
  simp only [Rng.WF, smin, smax] at hg
  rw [BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  exact ⟨h1, h2⟩

theorem mk_ne_bot (w : Nat) (lo hi : Int) : Rng.mk w lo hi ≠ .bot := by
  unfold Rng.mk; split <;> simp

/-- Two intervals that hold of one offset meet (needs the invariant: distinct
integers of the signed range are distinct residues). -/
theorem meet_ne_bot {w : Nat} (hw : 0 < w) {r r' : Rng} {x : BitVec w} (hg : Good w r)
    (hg' : Good w r') (h : Rng.Holds w r x) (h' : Rng.Holds w r' x) : Rng.meet w r r' ≠ .bot := by
  cases r with
  | bot => exact h.elim
  | top => cases r' with
    | bot => exact h'.elim
    | _ => simp [Rng.meet]
  | rng l u => cases r' with
    | bot => exact h'.elim
    | top => simp [Rng.meet]
    | rng l' u' =>
      have a := holds_toInt hw hg.1 h
      have b := holds_toInt hw hg'.1 h'
      simp only [Rng.meet]
      rw [ite_eq_right (by omega)]
      exact mk_ne_bot _ _ _

theorem meetL_empty {w : Nat} {as bs : List Ent} (h : (AMap.meetL w as bs).isEmpty = true)
    {k : Key} {r r' : Rng} (ha : findE k as = some r) (hb : findE k bs = some r') :
    Rng.meet w r r' = .bot := by
  have hm := findE_mem ha
  simp only [AMap.meetL, List.isEmpty_iff, List.filterMap_eq_nil_iff] at h
  have := h _ hm
  simp only [hb, Option.bind_some] at this
  by_cases hne : Rng.meet w r r' = .bot
  · exact hne
  · rw [ite_eq_right hne] at this; cases this

theorem findE_filter {k : Key} {f : Ent → Bool} (hf : ∀ e : Ent, e.1 = k → f e = true) :
    ∀ es : List Ent, findE k (es.filter f) = findE k es
  | [] => rfl
  | e :: es => by
    by_cases he : e.1 = k
    · simp [hf e he, findE_cons, he]
    · rw [findE_cons, ite_eq_right he]
      by_cases hfe : f e = true
      · simp only [List.filter_cons, hfe, ↓reduceIte, findE_cons, he]
        exact findE_filter hf es
      · simp only [List.filter_cons, hfe]; exact findE_filter hf es

/-- The facts the core test reads from the two provenance entries. -/
structure Side (w : Nat) (es : List Ent) (k : Key) (x : BitVec w) : Prop where
  found : ∃ r, findE k es = some r ∧ Rng.Holds w r x ∧ Good w r

theorem core_sound {w : Nat} (hw : 0 < w) {cross : Bool} {nz : Nat → Bool}
    {ps qs : List Ent} {ks kt : Key} {x y : BitVec w} (hs : Side w ps ks x) (ht : Side w qs kt y)
    (hxy : ks = kt → x = y) {u : Bool} (h : AMap.core w cross nz ps qs = (true, u)) :
    u = true ∧ ∃ a b, ks = some a ∧ kt = some b ∧ a ≠ b := by
  obtain ⟨rs, hfs, hhs, hgs⟩ := hs.found
  obtain ⟨rt, hft, hht, hgt⟩ := ht.found
  have hms := findE_mem hfs
  have hmt := findE_mem hft
  unfold AMap.core at h
  split at h
  · cases h
  rename_i habs
  split at h
  · cases h
  rename_i hmeet
  simp only [Bool.not_eq_true'] at hmeet
  have hne : ks ≠ kt := by
    intro he; subst he
    exact meet_ne_bot hw hgs hgt hhs (hxy rfl ▸ hht)
      (meetL_empty (by simpa using hmeet) hfs hft)
  -- membership facts
  have hsAbs : ks = none → AMap.absL ps = true := fun h0 =>
    List.any_eq_true.mpr ⟨_, hms, by simp [h0]⟩
  have htAbs : kt = none → AMap.absL qs = true := fun h0 =>
    List.any_eq_true.mpr ⟨_, hmt, by simp [h0]⟩
  have hsB : ks.isSome → AMap.basesL ps = true := fun h0 =>
    List.any_eq_true.mpr ⟨_, hms, h0⟩
  have htB : kt.isSome → AMap.basesL qs = true := fun h0 =>
    List.any_eq_true.mpr ⟨_, hmt, h0⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and] at habs
  -- the two provenances are bases
  have hks : ks.isSome := by
    cases hk : ks with
    | some _ => rfl
    | none =>
      have := habs.1 (hsAbs hk)
      cases kt with
      | none => simp_all
      | some _ => exact absurd (htB rfl) (by simpa using this)
  have hkt : kt.isSome := by
    cases hk : kt with
    | some _ => rfl
    | none =>
      have := habs.2 (htAbs hk)
      exact absurd (hsB hks) (by simpa using this)
  split at h
  · rename_i hb; simp [hsB hks, htB hkt] at hb
  split at h
  · rename_i hsingle
    obtain ⟨h1, h2, h3⟩ := hsingle
    match ps, qs, hms, hmt, h1, h2 with
    | [a], [b], hms, hmt, _, _ =>
      simp at hms hmt h3; subst hms; subst hmt; exact absurd h3 hne
  split at h
  · cases h
  split at h
  · cases h
  cases h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hks
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hkt
  exact ⟨rfl, a, b, ha, hb, fun e => hne (by rw [ha, hb, e])⟩

theorem side_of_claim {w : Nat} {ρ : Env w} {es : List Ent} {k : Key} {v : BitVec w}
    (hc : Claim ρ (.ents es) k v) (hg : GoodL w es) : Side w es k (v - keyBase ρ k) := by
  obtain ⟨r, hr, hx⟩ := hc
  exact ⟨r, hr, hx, hg _ (findE_mem hr)⟩

theorem side_filter {w : Nat} {es : List Ent} {k : Key} {x : BitVec w} {f : Ent → Bool}
    (h : Side w es k x) (hf : ∀ e : Ent, e.1 = k → f e = true) : Side w (es.filter f) k x := by
  obtain ⟨r, hr, hx, hg⟩ := h.found
  exact ⟨r, by rw [findE_filter hf]; exact hr, hx, hg⟩

theorem keep_of_nz {nz : Nat → Bool} {k : Key} (hk : ∀ a, k = some a → nz a = false → False) :
    ∀ e : Ent, e.1 = k → (!AMap.zeroKey nz e) = true := by
  intro e he
  rcases e with ⟨k', r⟩
  simp only at he; subst he
  cases k' with
  | none => rfl
  | some a =>
    simp only [AMap.zeroKey]
    cases hz : nz a
    · exact (hk a rfl hz).elim
    · rfl

/-- **Theorem 4 as the C++ uses it** (`AddrRangeMap::disjoint`, `:389-447`).
When the test says the maps of `s` and `t` are disjoint, then in every
environment the two values differ, or a provenance is an object of size 0
(only when `usedSize0` is set: the drop of `:405-421`), or the provenances are
two different bases (only when `usedCrossBase` is set: A-SEP). -/
theorem disjoint_sound {w : Nat} (hw : 0 < w) {cross : Bool} {nz : Nat → Bool}
    (ρ : Env w) (s t : ATerm) {u z : Bool}
    (h : AMap.disjoint w cross nz (alpha w s).map (alpha w t).map = (true, u, z)) :
    s.eval ρ ≠ t.eval ρ ∨
    (z = true ∧ ((∃ a, prov ρ s = some a ∧ nz a = false) ∨
                 (∃ b, prov ρ t = some b ∧ nz b = false))) ∨
    (u = true ∧ ∃ a b, prov ρ s = some a ∧ prov ρ t = some b ∧ a ≠ b) := by
  have cs := alpha_claim ρ s
  have ct := alpha_claim ρ t
  have gs := alpha_good w s
  have gt := alpha_good w t
  by_cases hne : s.eval ρ ≠ t.eval ρ
  · exact .inl hne
  have heq : s.eval ρ = t.eval ρ := by simpa using hne
  right
  generalize hps : (alpha w s).map = P at h cs gs
  generalize hqt : (alpha w t).map = Q at h ct gt
  cases P with
  | top => simp [AMap.disjoint] at h
  | ents ps => cases Q with
    | top => simp [AMap.disjoint] at h
    | ents qs =>
      have ss := side_of_claim cs gs
      have st := side_of_claim ct gt
      have hxy : prov ρ s = prov ρ t →
          s.eval ρ - keyBase ρ (prov ρ s) = t.eval ρ - keyBase ρ (prov ρ t) := by
        intro e; rw [e, heq]
      simp only [AMap.disjoint] at h
      split at h
      · -- a bottom map: impossible, the provenance entry is in it
        rename_i hb
        obtain ⟨r, hr, _⟩ := ss.found
        obtain ⟨r', hr', _⟩ := st.found
        have := findE_mem hr; have := findE_mem hr'
        cases ps <;> cases qs <;> simp_all
      split at h
      · rename_i hd
        split at h
        · -- the drop leaves a side empty: its provenance was dropped
          rename_i he
          cases h
          refine .inl ⟨rfl, ?_⟩
          refine Classical.byContradiction fun hn => ?_
          simp only [not_or, not_exists, not_and] at hn
          have s0 := side_filter ss (keep_of_nz hn.1)
          have t0 := side_filter st (keep_of_nz hn.2)
          obtain ⟨r, hr, _⟩ := s0.found
          obtain ⟨r', hr', _⟩ := t0.found
          have := findE_mem hr; have := findE_mem hr'
          simp only [Bool.or_eq_true, List.isEmpty_iff] at he
          rcases he with he | he
          · rw [he] at hr; simp [findE] at hr
          · rw [he] at hr'; simp [findE] at hr'
        · rename_i hne0
          by_cases hz0 : (∃ a, prov ρ s = some a ∧ nz a = false) ∨
              (∃ b, prov ρ t = some b ∧ nz b = false)
          · cases hc : AMap.core w cross nz _ _ with
            | mk r1 r2 =>
              rw [hc] at h; simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .inl ⟨rfl, hz0⟩
          · simp only [not_or, not_exists, not_and] at hz0
            have s0 := side_filter ss (keep_of_nz hz0.1)
            have t0 := side_filter st (keep_of_nz hz0.2)
            cases hc : AMap.core w cross nz _ _ with
            | mk r1 r2 =>
              rw [hc] at h; simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .inr (core_sound hw s0 t0 hxy hc)
      · cases hc : AMap.core w cross nz ps qs with
        | mk r1 r2 =>
          rw [hc] at h; simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .inr (core_sound hw ss st hxy hc)

/-- No flag set: the values differ, with no premise (`arm.skip` with
`PremNone`, `SeaMRules.hh:3633-3641`). -/
theorem disjoint_ne {w : Nat} (hw : 0 < w) {cross : Bool} {nz : Nat → Bool}
    (ρ : Env w) (s t : ATerm)
    (h : AMap.disjoint w cross nz (alpha w s).map (alpha w t).map = (true, false, false)) :
    s.eval ρ ≠ t.eval ρ := by
  rcases disjoint_sound hw ρ s t h with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · cases h
  · cases h

end SeaM.Pointer.Arm
