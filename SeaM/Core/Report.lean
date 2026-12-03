-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremisesFacts

/-! # The static out-of-object report (model)

sea-vc keeps the premises (A-SEP, A-NULL, A-NOWRAP) and reports the accesses
that statically leave their object, classified by where they land. This file
models that report over an abstract list of accesses, as sea-mlir cfe9cc3
computes it:

* `leafFalse` / `violated`: `Rules::inBoundsLeaf` and `Rules::rangeInBounds`
  per ite leaf, and the whole-access verdict of `Rules::inBounds` (the
  condition is the syntactic `false`, so every leaf is `false`)
  (`include/sea/Expr/SeaMRules.hh:1594-1601, 1937-1952, 3363-3419`);
* `spans`: `Rules::outOfObjectSpans` (`SeaMRules.hh:1686-1747`), with the
  A-NOWRAP flag `wrap` (the start `base + off`, `off` signed, outside
  `[0, 2^n)`);
* `definiteGaps`: `Rules::definiteGapSpans` (`SeaMRules.hh:1749-1790`), the
  leaves of an access that was not flagged that are definitely outside
  their object;
* `landingAt` / `report`: `SeaOpSem::classifyOutOfObject` (the pairwise
  step, `lib/VC/OpSem.cpp:229-301`), which also pairs a flagged access with
  such a leaf of an access that was not flagged and whose address is an ite
  (`noteMixedAccess`, `OpSem.cpp:203-206`).

`reportNames` is what the warning `vc.seam-out-of-object` says each access
may break (`tools/sea-vc/sea-vc.cpp:8359-8397`): A-SEP for the object, shared
and unknown classes; A-NULL for an access with a leaf through an object of
size 0 and A-NOWRAP for one whose start wraps, whatever the class. The `gap`
text claims no premise ("best effort: it does not show that A-SEP holds").

At sea-mlir 5d4c546 the report was narrower: A-NULL was named only for the
`null` class, A-NOWRAP never, the gap class claimed that its accesses keep
A-SEP and A-NULL, accesses that were not flagged were not paired, and every
access kind but `load` counted as a write (a memmove source too). The
controls in `SeaMTest.Core.Report` record what that missed.

The executions are the `Access` values of `SeaM.Core.Premises`: one leaf of a
static access, selected, with its integer offset (`exec`).

Positive results are here (`ASep_of_report`, `ANull_of_report`).
The counterexamples (definite premise violations that the report misses or
names wrongly) are in `SeaMTest.Core.Report`. -/
namespace SeaM.Report

open SeaM.Premises

/-- One ite leaf of an access address, as the C++ pointer view sees it: the
provenance (registry index of the view base) and the offset, a numeral
(`numVal`, the unsigned `n`-bit value) or symbolic (`none`). -/
structure Leaf where
  prov : Nat
  off : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- One access as the encoding sees it: its ite leaves, its width (a load or
store: its units; a range: its length, `none` when symbolic, `some 0` for an
empty range) and whether it writes: a store, or a written range (memset,
memhavoc, a memmove's destination; not a memmove's source), `OpSem.cpp:194`.
At sea-mlir 5d4c546 every kind but `load` counted as a write. -/
structure SAccess where
  leaves : List Leaf
  width : Option Nat
  write : Bool
  deriving Repr, Inhabited

/-- A placed object: base and size as naturals. -/
structure SObj where
  base : Nat
  size : Nat
  deriving Repr, Inhabited

/-- The placement: the object of each provenance and the registered
provenances (`BaseRegistry::objects()`). -/
structure Placement where
  obj : Nat → SObj
  provs : List Nat

section
variable (n : Nat) (P : Placement)

/-- The leaf condition is the syntactic `false`: a known positive width
that does not fit the object, or a numeral offset with the span past its end
(`inBoundsLeaf`: `size < units`, `numVal(off) <= size - units`;
`rangeInBounds`: `n > size`, `off + n <= size`). A symbolic offset gives a
satisfiable condition; an empty or symbolic-length range is never `false`. -/
def leafFalse (w : Option Nat) (l : Leaf) : Bool :=
  match w with
  | none => false
  | some u =>
    u != 0 &&
      (decide ((P.obj l.prov).size < u) ||
        match l.off with
        | some o => decide ((P.obj l.prov).size < o + u)
        | none => false)

/-- `Rules::inBounds` sets `violated`: the whole condition is `false`, i.e.
every leaf is. -/
def violated (a : SAccess) : Bool :=
  !a.leaves.isEmpty && a.leaves.all (leafFalse P a.width)

/-- A gap span: `[lo, hi)` as integers, `lo` in `[0, 2^n)`. -/
structure GapSpan where
  prov : Nat
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- `OutOfObjectSpans::overlap`: do two spans share a cell modulo `2^n`
(each compared also one space down)? -/
def spanOverlap (a b : GapSpan) : Bool :=
  (decide (a.lo < b.hi) && decide (b.lo < a.hi)) ||
    (decide (a.lo - 2 ^ n < b.hi) && decide (b.lo < a.hi - 2 ^ n)) ||
    (decide (b.lo - 2 ^ n < a.hi) && decide (a.lo < b.hi - 2 ^ n))

/-- `OutOfObjectSpans`. -/
structure Spans where
  object : Bool
  unknown : Bool
  null : Bool
  wrap : Bool
  gaps : List GapSpan
  deriving Repr

/-- The A-NOWRAP test of `outOfObjectSpans` for a numeral leaf: the placed
base plus the offset read as a signed `n`-bit value is outside `[0, 2^n)`. Only
the start is tested (the header's reading of A-NOWRAP). -/
def wrapAt (base off : Nat) : Bool :=
  let s : Int := if 2 ^ (n - 1) ≤ off then (off : Int) - 2 ^ n else off
  decide ((base : Int) + s < 0) || decide (2 ^ n ≤ (base : Int) + s)

/-- Does `[lo, hi)` meet another registered object of nonzero size (at both
images)? -/
def meets (p : Nat) (lo hi : Int) : Bool :=
  P.provs.any fun q =>
    q != p && (P.obj q).size != 0 &&
      ((decide (lo < ((P.obj q).base + (P.obj q).size : Nat)) &&
          decide (((P.obj q).base : Int) < hi)) ||
        (decide (lo - 2 ^ n < ((P.obj q).base + (P.obj q).size : Nat)) &&
          decide (((P.obj q).base : Int) < hi - 2 ^ n)))

/-- The span of a width: the units, or the numeral length; `0` = unknown. -/
def spanLen (w : Option Nat) : Nat := w.getD 0

/-- One leaf of `outOfObjectSpans`. -/
def leafSpans (w : Option Nat) (l : Leaf) : Spans :=
  let o := P.obj l.prov
  let null := o.size == 0
  match l.off with
  | none => ⟨false, true, null, false, []⟩
  | some off =>
    if spanLen w = 0 then ⟨false, true, null, false, []⟩
    else
      let lo : Int := ((o.base + off) % 2 ^ n : Nat)
      let hi : Int := lo + spanLen w
      let wrap := wrapAt n o.base off
      if meets n P l.prov lo hi then ⟨true, false, null, wrap, []⟩
      else ⟨false, false, null, wrap, [⟨l.prov, lo, hi⟩]⟩

def Spans.join (s t : Spans) : Spans :=
  ⟨s.object || t.object, s.unknown || t.unknown, s.null || t.null, s.wrap || t.wrap,
    s.gaps ++ t.gaps⟩

/-- `outOfObjectSpans` of an access: the join over its leaves. -/
def spans (a : SAccess) : Spans :=
  a.leaves.foldr (fun l s => (leafSpans n P a.width l).join s) ⟨false, false, false, false, []⟩

/-- `definiteGapSpans` of an access: the gap spans of its leaves with a
numeral offset, an object of nonzero size and a known span that does not fit
in the object. -/
def definiteGaps (a : SAccess) : List GapSpan :=
  a.leaves.flatMap fun l =>
    match l.off with
    | some o =>
      if spanLen a.width ≠ 0 ∧ (P.obj l.prov).size ≠ 0 ∧
          (P.obj l.prov).size < o + spanLen a.width then
        (leafSpans n P a.width l).gaps
      else []
    | none => []

/-- `seam::Landing`. -/
inductive Landing where
  | object
  | shared
  | unknown
  | null
  | gap
  deriving DecidableEq, Repr

/-- The pairwise test of `classifyOutOfObject` for two flagged accesses: one
writes, and a gap span of one meets a gap span of the other through another
provenance. -/
def pairShared (a b : SAccess) : Bool :=
  (a.write || b.write) &&
    (spans n P a).gaps.any fun sa =>
      (spans n P b).gaps.any fun sb => sa.prov != sb.prov && spanOverlap n sa sb

/-- `a` and the `j`-th flagged access are a shared pair. -/
def pairAt (O : List SAccess) (a : SAccess) (j : Nat) : Bool :=
  match O[j]? with
  | some b => pairShared n P a b
  | none => false

/-- The `i`-th flagged access `a` is in a shared pair with another one (the
C++ loop over `j != i`). -/
def sharedAt (O : List SAccess) (i : Nat) (a : SAccess) : Bool :=
  (List.range O.length).any fun j => j != i && pairAt n P O a j

/-- `a` meets a definite gap leaf of an access `M` that was not flagged,
through another provenance, one of the two a write. -/
def mixedShared (M : List SAccess) (a : SAccess) : Bool :=
  M.any fun m => (a.write || m.write) &&
    (spans n P a).gaps.any fun sa =>
      (definiteGaps n P m).any fun sb => sa.prov != sb.prov && spanOverlap n sa sb

/-- The landing of the `i`-th flagged access `a` of the flagged list `O`;
`M` the accesses that were not flagged and whose address is an ite. -/
def landingAt (O M : List SAccess) (i : Nat) (a : SAccess) : Landing :=
  let s := spans n P a
  let anyUnknown := O.any fun b => (spans n P b).unknown
  if s.object then .object
  else if sharedAt n P O i a || mixedShared n P M a then .shared
  else if s.unknown || (anyUnknown && !s.gaps.isEmpty) then .unknown
  else if s.null then .null
  else .gap

/-- The flagged accesses (`oob`, in encoding order). -/
def flagged (L : List SAccess) : List SAccess := L.filter (violated P)

/-- The accesses that were not flagged and whose address is an ite
(`mixed`). An ite address is modelled as one with more than one leaf. -/
def mixedOf (L : List SAccess) : List SAccess :=
  L.filter fun a => !violated P a && decide (1 < a.leaves.length)

/-- The report: the landing of each flagged access, in order. -/
def report (L : List SAccess) : List Landing :=
  let O := flagged P L
  (List.range O.length).filterMap fun i => (O[i]?).map (landingAt n P O (mixedOf P L) i)

/-- What the warning text says an access may break if it executes
(`sea-vc.cpp:8359-8397`): A-SEP for the object / shared / unknown classes;
A-NULL for a leaf through an object of size 0 and A-NOWRAP for a start that
wraps, whatever the class; the gap class alone names nothing. -/
def reportNames (l : Landing) (s : Spans) : List String :=
  (match l with
    | .object | .shared | .unknown => ["A-SEP"]
    | .null | .gap => []) ++
  (if s.null then ["A-NULL"] else []) ++ (if s.wrap then ["A-NOWRAP"] else [])

/-- The premises the warning names, access by access. -/
def named (L : List SAccess) : List String :=
  let O := flagged P L
  (List.range O.length).flatMap fun i =>
    match O[i]? with
    | some a => reportNames (landingAt n P O (mixedOf P L) i a) (spans n P a)
    | none => []

/-- The registry of a placement, for `SeaM.Premises`. -/
def registry : Registry n := fun p => ⟨BitVec.ofNat n (P.obj p).base, (P.obj p).size⟩

/-- One execution of a static access: leaf `l`, integer offset `off` (for a
numeral leaf, its signed `n`-bit reading: the convention of `Access.off`),
width `w`. -/
def exec (a : SAccess) (l : Leaf) (off : Int) (w : Nat) : Access n :=
  { prov := l.prov
    addr := BitVec.ofNat n (P.obj l.prov).base + BitVec.ofInt n off
    width := w
    kind := if a.write then .write else .read
    off := off }

/-- An execution is decomposed by construction. -/
theorem exec_decomposed (a : SAccess) (l : Leaf) (off : Int) (w : Nat) :
    Decomposed (registry n P) (exec n P a l off w) := rfl

end

/-! ## Positive results

On the fragment the report is meant for, it is sound for A-SEP and A-NULL:
every executed access either satisfies A-INB or executes a flagged access
with one numeral leaf and a known width. The C++ integer span tests are
proved sound for the cells they stand for (`meets_of_cell`,
`overlap_of_cell`). A-NOWRAP has no such result. At sea-mlir 19a433a a
flagged access whose start wraps names A-NOWRAP
(`SeaM.ReportExamples.wrap_names_nowrap`), but the test reads only the start:
an access that starts inside the address space and ends past it is not
named, though it breaks A-NOWRAP as `SeaM.Premises.ANoWrap` states it
(`SeaM.ReportExamples.wrapEnd_names_nothing`, `wrapEnd_not_ANoWrap`). -/

section Positive
variable {n : Nat} {P : Placement}

theorem cell_toNat {x : Access n} {c : Address n} (h : x.cell c) :
    ∃ k, k < x.width ∧ c.toNat = (x.addr.toNat + k) % 2 ^ n := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k, hk, ?_⟩
  simp [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem landing_object {O M : List SAccess} {i : Nat} {a : SAccess}
    (h : (spans n P a).object = true) : landingAt n P O M i a = .object := by
  simp [landingAt, h]

theorem landing_shared {O M : List SAccess} {i j : Nat} {a b : SAccess}
    (ho : (spans n P a).object = false) (hj : O[j]? = some b) (hij : j ≠ i)
    (hp : pairShared n P a b = true) : landingAt n P O M i a = .shared := by
  have hjl : j < O.length := by
    rcases Nat.lt_or_ge j O.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hsh : sharedAt n P O i a = true := by
    unfold sharedAt
    rw [List.any_eq_true]
    exact ⟨j, List.mem_range.mpr hjl, by simp [hij, pairAt, hj, hp]⟩
  simp [landingAt, ho, hsh]

theorem spans_single (a : SAccess) (p o u : Nat) (hl : a.leaves = [⟨p, some o⟩])
    (hw : a.width = some u) (hu : 0 < u) :
    spans n P a =
      (if meets n P p (((P.obj p).base + o) % 2 ^ n : Nat)
          ((((P.obj p).base + o) % 2 ^ n : Nat) + u) then
        ⟨true, false, (P.obj p).size == 0, wrapAt n (P.obj p).base o, []⟩
      else ⟨false, false, (P.obj p).size == 0, wrapAt n (P.obj p).base o,
        [⟨p, (((P.obj p).base + o) % 2 ^ n : Nat), (((P.obj p).base + o) % 2 ^ n : Nat) + u⟩]⟩) := by
  have hu' : u ≠ 0 := by omega
  simp only [spans, hl, hw, List.foldr, leafSpans, spanLen, Option.getD, hu', ite_false]
  split <;> simp [Spans.join]


theorem mod_cases {M x : Nat} (hx : x < 2 * M) :
    (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M = x - M) := by
  rcases Nat.lt_or_ge x M with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

theorem meets_of_cell {p q lo u k c : Nat} (hlo : lo < 2 ^ n) (hu : u ≤ 2 ^ n)
    (hk : k < u) (hc : c = (lo + k) % 2 ^ n) (hq : q ∈ P.provs) (hqp : q ≠ p)
    (hs : (P.obj q).size ≠ 0) (hin1 : (P.obj q).base ≤ c)
    (hin2 : c < (P.obj q).base + (P.obj q).size) :
    meets n P p lo (lo + u) = true := by
  unfold meets
  rw [List.any_eq_true]
  refine ⟨q, hq, ?_⟩
  have hM : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by push_cast; rfl
  simp only [bne_iff_ne, ne_eq, hqp, not_false_eq_true, hs,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hM]
  generalize 2 ^ n = M at *
  rcases mod_cases (M := M) (x := lo + k) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨trivial, trivial⟩, Or.inl ?_⟩; omega
  · refine ⟨⟨trivial, trivial⟩, Or.inr ?_⟩; omega

theorem overlap_of_cell {p q lo1 u1 k1 lo2 u2 k2 : Nat} (hlo1 : lo1 < 2 ^ n) (hu1 : u1 ≤ 2 ^ n)
    (hk1 : k1 < u1) (hlo2 : lo2 < 2 ^ n) (hu2 : u2 ≤ 2 ^ n) (hk2 : k2 < u2)
    (hc : (lo1 + k1) % 2 ^ n = (lo2 + k2) % 2 ^ n) :
    spanOverlap n ⟨p, lo1, lo1 + u1⟩ ⟨q, lo2, lo2 + u2⟩ = true := by
  have hM : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by push_cast; rfl
  simp only [spanOverlap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hM]
  generalize 2 ^ n = M at *
  rcases mod_cases (M := M) (x := lo1 + k1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases mod_cases (M := M) (x := lo2 + k2) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  omega

/-- The placement facts `--seam` enforces: every registered object fits the
address space, and registered objects are pairwise disjoint. -/
def PlacementOk (n : Nat) (P : Placement) : Prop :=
  (∀ q ∈ P.provs, (P.obj q).base + (P.obj q).size ≤ 2 ^ n) ∧
  ∀ p ∈ P.provs, ∀ q ∈ P.provs, p ≠ q → ∀ c,
    (P.obj p).base ≤ c → c < (P.obj p).base + (P.obj p).size →
    (P.obj q).base ≤ c → c < (P.obj q).base + (P.obj q).size → False

/-- `x` executes the `i`-th flagged access `a`, which has one numeral leaf
and a known positive width (no larger than the space). -/
def KnownAt (n : Nat) (P : Placement) (O : List SAccess) (x : Access n) (i : Nat)
    (a : SAccess) : Prop :=
  O[i]? = some a ∧ ∃ o u, a.leaves = [⟨x.prov, some o⟩] ∧ a.width = some u ∧ 0 < u ∧
    u ≤ 2 ^ n ∧ x.width = u ∧ x.addr = BitVec.ofNat n ((P.obj x.prov).base + o) ∧
    (x.kind = .write ↔ a.write = true)

/-- `x` satisfies A-INB through a registered provenance. -/
def InbAt (n : Nat) (P : Placement) (x : Access n) : Prop :=
  x.prov ∈ P.provs ∧ rangeCond (registry n P x.prov).base x.addr (P.obj x.prov).size x.width

theorem inb_linear {x : Access n} {c : Address n} (hP : PlacementOk n P) (hx : InbAt n P x)
    (hc : x.cell c) :
    0 < (P.obj x.prov).size ∧ (P.obj x.prov).base ≤ c.toNat ∧
      c.toNat < (P.obj x.prov).base + (P.obj x.prov).size := by
  obtain ⟨hp, hr⟩ := hx
  have hw : 0 < x.width := by obtain ⟨k, hk, _⟩ := hc; omega
  have hs : 0 < (P.obj x.prov).size := by have := hr.1; omega
  have hfit := hP.1 _ hp
  have hb : (P.obj x.prov).base < 2 ^ n := by omega
  have hbt : (BitVec.ofNat n (P.obj x.prov).base).toNat = (P.obj x.prov).base := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  let o : Obj n := registry n P x.prov
  have hof : o.fits := by
    show (BitVec.ofNat n (P.obj x.prov).base).toNat + (P.obj x.prov).size ≤ 2 ^ n
    rw [hbt]; exact hfit
  have hcont := cell_contained_of_rangeCond o x hof hr c hc
  have hl := (o.contains_iff_linear hof c).mp hcont
  simp only [o, registry, Obj.linearContains, hbt] at hl
  exact ⟨hs, hl⟩

theorem known_cell {x : Access n} {o u : Nat}
    (hl : x.width = u) (ha : x.addr = BitVec.ofNat n ((P.obj x.prov).base + o))
    {c : Address n} (hc : x.cell c) :
    ∃ k, k < u ∧ c.toNat = (((P.obj x.prov).base + o) % 2 ^ n + k) % 2 ^ n := by
  obtain ⟨k, hk, he⟩ := cell_toNat hc
  refine ⟨k, hl ▸ hk, ?_⟩
  rw [he, ha, BitVec.toNat_ofNat]

/-- **Report soundness for A-SEP on the known fragment.** If every executed
access satisfies A-INB or executes a flagged access with one numeral leaf
and a known width, and no flagged access lands `object` or `shared`, then
A-SEP holds. So on this fragment the `gap` / `null` / `unknown` classes
cannot hide an A-SEP violation. The fragment matters: a flagged gap access
and an unflagged ite with an out-of-object leaf break A-SEP; at sea-mlir
19a433a the report pairs them (`shared`, `SeaM.ReportExamples.gs_report`),
at 5d4c546 it did not (`gs_not_ASep`). -/
theorem ASep_of_report {O M : List SAccess} {S : AccessSet n} (hP : PlacementOk n P)
    (hS : ∀ x, S x → InbAt n P x ∨ ∃ i a, KnownAt n P O x i a)
    (hrep : ∀ i a, O[i]? = some a →
      landingAt n P O M i a ≠ .object ∧ landingAt n P O M i a ≠ .shared) :
    ASep S := by
  intro x y hx hy hne hw c hcx hcy
  have hobj : ∀ (z : Access n) i a, KnownAt n P O z i a → (spans n P a).object = false := by
    intro z i a hz
    cases h : (spans n P a).object
    · rfl
    · exact absurd (landing_object h) (hrep i a hz.1).1
  -- a known access and an in-bounds one through another provenance: `object`
  have cross : ∀ (z w : Access n) i a, KnownAt n P O z i a → InbAt n P w →
      z.prov ≠ w.prov → z.cell c → w.cell c → False := by
    intro z w i a hz hwb hzw hzc hwc
    have hz0 := hz
    obtain ⟨-, o, u, hl, hwd, hu, huM, hzw', hza, -⟩ := hz
    obtain ⟨hs, hb1, hb2⟩ := inb_linear hP hwb hwc
    obtain ⟨k, hk, hck⟩ := known_cell hzw' hza hzc
    have hm := meets_of_cell (P := P) (p := z.prov) (q := w.prov)
      (lo := ((P.obj z.prov).base + o) % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n)) huM hk hck
      hwb.1 (Ne.symm hzw) (by omega) hb1 hb2
    have := hobj z i a hz0
    rw [spans_single a z.prov o u hl hwd hu] at this
    simp only [hm, ite_true, Bool.true_eq_false] at this
  rcases hS x hx with hxi | ⟨i, a, hxk⟩ <;> rcases hS y hy with hyi | ⟨j, b, hyk⟩
  · obtain ⟨-, hx1, hx2⟩ := inb_linear hP hxi hcx
    obtain ⟨-, hy1, hy2⟩ := inb_linear hP hyi hcy
    exact hP.2 _ hxi.1 _ hyi.1 hne _ hx1 hx2 hy1 hy2
  · exact cross y x j b hyk hxi (Ne.symm hne) hcy hcx
  · exact cross x y i a hxk hyi hne hcx hcy
  · have hoa := hobj x i a hxk
    have hob := hobj y j b hyk
    obtain ⟨hOi, o1, u1, hl1, hw1, hu1, hM1, hxw, hxa, hk1⟩ := hxk
    obtain ⟨hOj, o2, u2, hl2, hw2, hu2, hM2, hyw, hya, hk2⟩ := hyk
    have hij : j ≠ i := by
      rintro rfl
      rw [hOi] at hOj
      cases hOj
      rw [hl1] at hl2
      simp only [List.cons.injEq, Leaf.mk.injEq, and_true] at hl2
      exact hne hl2.1
    have hsa := spans_single (n := n) (P := P) a x.prov o1 u1 hl1 hw1 hu1
    have hsb := spans_single (n := n) (P := P) b y.prov o2 u2 hl2 hw2 hu2
    have hm1 : meets n P x.prov (((P.obj x.prov).base + o1) % 2 ^ n : Nat)
        ((((P.obj x.prov).base + o1) % 2 ^ n : Nat) + u1) = false := by
      cases h : meets n P x.prov _ _
      · rfl
      · rw [hsa] at hoa; simp only [h, ite_true, Bool.true_eq_false] at hoa
    have hm2 : meets n P y.prov (((P.obj y.prov).base + o2) % 2 ^ n : Nat)
        ((((P.obj y.prov).base + o2) % 2 ^ n : Nat) + u2) = false := by
      cases h : meets n P y.prov _ _
      · rfl
      · rw [hsb] at hob; simp only [h, ite_true, Bool.true_eq_false] at hob
    obtain ⟨k1, hkk1, hc1⟩ := known_cell hxw hxa hcx
    obtain ⟨k2, hkk2, hc2⟩ := known_cell hyw hya hcy
    have hov := overlap_of_cell (n := n) (p := x.prov) (q := y.prov)
      (Nat.mod_lt _ (Nat.two_pow_pos n)) hM1 hkk1 (Nat.mod_lt _ (Nat.two_pow_pos n)) hM2 hkk2
      (hc1.symm.trans hc2)
    have hwr : (a.write || b.write) = true := by
      rcases hw with h | h
      · simp [hk1.mp h]
      · simp [hk2.mp h]
    have hp : pairShared n P a b = true := by
      unfold pairShared
      rw [hsa, hsb]
      simp only [hm1, hm2, Bool.false_eq_true, ite_false, List.any_cons, List.any_nil,
        Bool.or_false, hwr, Bool.true_and]
      rw [Bool.and_eq_true]
      exact ⟨by simpa using hne, hov⟩
    exact (hrep i a hOi).2 (landing_shared hoa hOj hij hp)

/-- **Report soundness for A-NULL on the known fragment.** If every flagged
access lands `gap`, A-NULL holds. (Outside `gap`, the report may name the
wrong premise at sea-mlir 5d4c546: a definite A-NULL violation with a
symbolic offset lands `unknown`, whose warning named A-SEP only;
at 19a433a it also names A-NULL: `SeaM.ReportExamples.nu_names`.) -/
theorem ANull_of_report {O M : List SAccess} {S : AccessSet n}
    (hS : ∀ x, S x → InbAt n P x ∨ ∃ i a, KnownAt n P O x i a)
    (hrep : ∀ i a, O[i]? = some a → landingAt n P O M i a = .gap) :
    ANull (registry n P) S := by
  intro x hx hs0
  simp only [registry] at hs0
  rcases hS x hx with hi | ⟨i, a, hOi, o, u, hl, hwd, hu, -, hxw, -, -⟩
  · have := hi.2.1
    omega
  · exfalso
    have hnull : (spans n P a).null = true := by
      rw [spans_single a x.prov o u hl hwd hu]
      split <;> simp [hs0]
    have := hrep i a hOi
    simp only [landingAt, hnull, ite_true] at this
    revert this
    split
    · exact Landing.noConfusion
    split
    · exact Landing.noConfusion
    split
    · exact Landing.noConfusion
    · exact Landing.noConfusion

end Positive

end SeaM.Report
