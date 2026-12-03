-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.Ackermann

/-! # The difference decider: intervals and congruences

sea-mlir cfe9cc3, `include/sea/Expr/DiffDecider.hh` (the specification
`:5-48`, `decide()` `:104-157`, `leaves()` `:248-303`, `leafPair()`
`:305-317`, `test()` `:324-364`, `noMultiple()` `:366-390`) and
`include/sea/Expr/BvRange.hh` (atom ranges, `:8-30`); design:
`docs/design/Ackermann.md:104-155`, "The difference decider"; tests:
`unittests/DiffDecider/DiffDeciderTest.cpp`.

Ackermann's pair tests ask whether two index terms, compared at width `w`,
can ever be equal. `SeaM.Boundary.Linear` proves the tests that look only at
the two linear forms: equal symbolic parts with different numerals
(`offset_apart`) and the residue test (`apart_sound`). This file proves the
tests that also use what is known about the size of each atom.

Write the difference of the two forms as `m = Σ K_i · a_i + Γ` over the
integers, where `K_i` is an integer that agrees with the `i`-th coefficient
modulo `2^w`, `a_i` is the integer value of the `i`-th atom, and `Γ` agrees
with the difference of the two numerals. The two terms are equal only if `2^w`
divides `m` (`dvd_of_eq`). So the pair is never equal when no value
that `m` can take is a multiple of `2^w`. Three facts bound those values:

* **interval** (`never_of_interval_only`): each atom lies in a known integer
  range, so `m` lies in an interval `[lo, hi]` (`diffInterval`). If that
  interval holds no multiple of `2^w`, the terms differ.
* **congruence** (`never_of_congr`): if `g` divides every `K_i`, then
  `m ≡ Γ (mod g)`. With no ranges this refutes `2^w ∣ m` exactly when
  `gcd(g, 2^w)` does not divide `Γ` (`congrApart`). That gcd is a power of
  two, so this case accepts the same pairs as the residue test.
* **both** (`never_of_congr_interval`, the main lemma): no `m` in
  `[lo, hi]` is both a multiple of `2^w` and congruent to `Γ` modulo `g`.

An atom's range is read unsigned (`toNat`) or signed (`toInt`, for a sign
extension). The coefficient `2^w - 1` may be read as `-1`; any integer that
agrees with the coefficient modulo `2^w` is a valid choice (`K`). The
representative matters for the interval: `-1 · a` gives a narrow interval
where `(2^w - 1) · a` gives a wide one.

Ranges are side conditions, like the layout values of `ValuesHold`: the
lemmas assume `RangesHold` in the model, or the weaker `RepHold`, under which
a range bounds any integer that agrees with the atom's value modulo `2^w` (a
representative, which can lie outside both the `toNat` and the `toInt`
window). `SeaM.Boundary.Linear.BvRange` models `BvRanges::repr` on the index
terms (`reprRange`) and proves that its two tables hold in every model of the
layout values, so the decider theorems there (`neverByRepr_sound`,
`Ackermann.never_of_leafDiffRepr`) need no range hypothesis.
`range_zext`, `range_sext`, `range_and`, `range_urem`, `range_udiv` (on the
SMT-LIB `bvudiv`, `x udiv 0 = ~0`) and `range_ushiftRight` bound such terms by
their shape alone, given ranges of their operands' values. `reprRange` bounds
the `Idx` terms of these operators by the C++ rules instead
(`BvRange.zextRange_sound` to `BvRange.shlRange_sound`), from the operands'
structural ranges.

`DiffApart` packages the certificate the decider must find. The Ackermann
adapter `Ackermann.never_of_diffApart` turns it into the never-equal case of
`Ackermann.Covered`. A certificate found at `w` bits says nothing about the
same offsets narrowed to `k < w` bits: `SeaM.VCDefs.drop_interval` needs one
found at `k` bits.

`NeverBy` lifts a pair certificate to the leaf-wise decider: the unsplit
forms, or every pair of leaves (`LeafDecider::leaves`). `neverEqualBy`
generalises `neverEqual` to any pair certificate, and `neverBy_sound` is its
soundness. `NeverBy` tracks no ite conditions, so it needs a certificate even
for a leaf pair that no model reaches. `NeverByFeasible` is the C++ leaf
semantics: its leaves (`leavesC`) carry the conditions they were taken under,
and it skips a pair that takes one condition both ways
(`neverByFeasible_sound`). This is exact only below the cap. The C++ splits
an n-ary bvadd with one fold, and when the cap is hit the whole node becomes
one leaf (`DiffDecider.hh:243-246`, `:274-292`). Lean's `Idx.add` is binary, so
near the cap the two leaf sets can differ, and a C++ NEVER need not have a Lean
`NeverByFeasible` at the same cap. Soundness is unaffected.

The ranges are `BvRange.reprRange`, which reads every operator that
`BvRanges` bounds by its shape (`zext`, `sext`, `concat`, `extract`,
`bvand`, `bvor`, `bvurem`, `bvudiv`, shifts by a numeral) as the C++ does.
The header of `SeaM.Boundary.Linear.BvRange` lists the differences.

The C++ classes and their Lean counterparts (`DiffDecider.hh`, `Class` at
`:79`, `Verdict` at `:76`):

* residue (`:17-18`, `:325-333`): `congrApart` and `congrCheck_cert`, which
  cover the case with no atom (`gcd(0, 2^w) = 2^w`). `apart_sound` is the
  same test on the linear forms.
* interval (`:19`, `:373-374`): `never_of_interval_only`, `intervalApart_cert`,
  `intervalCheck_cert`; `noMultiple_sound` is the interval branch of
  `noMultiple()`.
* congruence (`:20-23`, `:375-389`): `never_of_congr_interval`. Lean has no
  executable check for this class; `DiffApart` states it.
* signed (`:24-26`, the second pass of `test()`, `:334-362`): the atoms are
  read by their representatives (`RepHold`; the table `BvRange.reprRanges`),
  and `signedRep` reads each coefficient and the constant in
  `[-2^(w-1), 2^(w-1))`, the symmetric representative of `:36-37`
  (`BvRange.hh:87-96`). A `Range` with `signed` reads the atom by `toInt`
  (`range_sext`). The two passes of `test()` per pair are
  `BvRange.ReprApart`.
* ALWAYS (`:27`, `:325-327`): `always_eq`. An ALWAYS leaf pair may be equal
  (`leafPair()`, `:313-314`): it has no certificate
  (`not_diffApart_of_always`).
* premise none and LAYOUT (`:44-45`): `lin` with no values, or with the
  layout values `vals` under `ValuesHold`. `BvRanges` with the values makes
  each layout constant a point; `BvRange.reprRange vals` does the same, and
  `ValuesHold` gives its tables (`repHold_reprRanges`,
  `rangesHold_unsignedRanges`).
* leaf semantics (`:28-37`): `NeverByFeasible`, `neverByFeasible_sound`.
  The budgets (`:39-42`) are the `cap` of `leavesC`; the pair budget only
  makes the decider answer UNKNOWN, so the model omits it.
* the callers (`include/sea/Expr/Ackermann.hh`, `decided()` at
  `:1316-1333`): the `w`-bit read indices with the layout values (`:834-837`)
  are `Ackermann.never_of_diffApart`, `never_of_leafDiff` and
  `never_of_leafDiffFeasible`, and with the structural ranges and no range
  hypothesis `Ackermann.never_of_leafDiffRepr`; the `k`-bit narrowed offsets
  with no values (`:1309-1311`) are `SeaM.VCDefs.drop_interval`,
  `drop_leafDiff`, `drop_leafDiffFeasible` and `drop_leafDiffRepr`. -/
namespace SeaM.Boundary.Linear

/-! ## Atom ranges -/

/-- Integer bounds on an atom's value, read unsigned (`toNat`) or signed
(`toInt`). -/
structure Range where
  signed : Bool
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- The integer value of a bit-vector that the range bounds. -/
def Range.read {n : Nat} (r : Range) (v : BitVec n) : Int :=
  if r.signed then v.toInt else (v.toNat : Int)

/-- The value lies in the range. -/
def Range.Holds {n : Nat} (r : Range) (v : BitVec n) : Prop :=
  r.lo ≤ r.read v ∧ r.read v ≤ r.hi

/-- Known ranges of coefficient keys (the atoms of a linear form). -/
abbrev Ranges (n : Nat) := Idx n → Option Range

/-- Every known range holds in the model. -/
def RangesHold {n : Nat} (rs : Ranges n) (ρ : IEnv n) : Prop :=
  ∀ a r, rs a = some r → r.Holds (a.eval ρ)

/-- The integer value of an atom: through its range when it has one,
unsigned otherwise. -/
def readAt {n : Nat} (rs : Ranges n) (a : Idx n) (v : BitVec n) : Int :=
  match rs a with
  | some r => r.read v
  | none => (v.toNat : Int)

theorem ofInt_toNat {n : Nat} (v : BitVec n) : BitVec.ofInt n (v.toNat : Int) = v := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_read {n : Nat} (r : Range) (v : BitVec n) : BitVec.ofInt n (r.read v) = v := by
  unfold Range.read; split
  · exact BitVec.ofInt_toInt
  · exact ofInt_toNat v

theorem ofInt_readAt {n : Nat} (rs : Ranges n) (a : Idx n) (v : BitVec n) :
    BitVec.ofInt n (readAt rs a v) = v := by
  unfold readAt; split
  · exact ofInt_read _ v
  · exact ofInt_toNat v

/-! ### Structural ranges

Each lemma bounds an atom by its shape alone. -/

section Structural
variable {v w : Nat}

/-- A zero extension from `v` bits is below `2^v`. -/
theorem range_zext (x : BitVec v) : (x.setWidth w).toNat < 2 ^ v := by
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt

/-- A sign extension from `v ≤ w` bits reads, signed, in
`[-2^(v-1), 2^(v-1) - 1]`. -/
theorem range_sext (x : BitVec v) (h : v ≤ w) :
    -(2 : Int) ^ (v - 1) ≤ (x.signExtend w).toInt ∧
      (x.signExtend w).toInt ≤ (2 : Int) ^ (v - 1) - 1 := by
  rw [BitVec.toInt_signExtend_of_le h]
  have := BitVec.toInt_lt (x := x)
  exact ⟨BitVec.le_toInt x, by omega⟩

/-- A conjunction with a mask is at most the mask. -/
theorem range_and (x mask : BitVec w) : (x &&& mask).toNat ≤ mask.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- An unsigned remainder by a nonzero divisor is below the divisor. -/
theorem range_urem (x d : BitVec w) (hd : d.toNat ≠ 0) : (x % d).toNat < d.toNat := by
  rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hd)

/-- An unsigned quotient by `d`, with the SMT-LIB semantics (`bvudiv`,
`BitVec.smtUDiv`: `x udiv 0 = ~0`), is at most `(2^w - 1) / d`, and at most
`2^w - 1` for `d = 0`. Lean's `x / d` gives `0` for `d = 0` instead; the
C++ term is the SMT-LIB one. -/
theorem range_udiv (x d : BitVec w) :
    (x.smtUDiv d).toNat ≤ if d.toNat = 0 then 2 ^ w - 1 else (2 ^ w - 1) / d.toNat := by
  have hlt := (x.smtUDiv d).isLt
  split
  · omega
  · rename_i hd
    have hd' : d ≠ 0#w := by intro h; subst h; simp at hd
    simp only [BitVec.smtUDiv_eq, hd', ↓reduceIte, BitVec.toNat_udiv]
    exact Nat.div_le_div_right (by have := x.isLt; omega)

/-- A logical right shift by `s` is at most `(2^w - 1) / 2^s`. -/
theorem range_ushiftRight (x : BitVec w) (s : Nat) :
    (x >>> s).toNat ≤ (2 ^ w - 1) / 2 ^ s := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right (by have := x.isLt; omega)

end Structural

/-- An unsigned range holds when the value's `toNat` is within its bounds. -/
theorem Range.holds_unsigned {n : Nat} (lo hi : Int) (v : BitVec n)
    (h₁ : lo ≤ (v.toNat : Int)) (h₂ : (v.toNat : Int) ≤ hi) :
    (Range.mk false lo hi).Holds v := ⟨h₁, h₂⟩

/-- A signed range holds when the value's `toInt` is within its bounds. -/
theorem Range.holds_signed {n : Nat} (lo hi : Int) (v : BitVec n)
    (h₁ : lo ≤ v.toInt) (h₂ : v.toInt ≤ hi) : (Range.mk true lo hi).Holds v := ⟨h₁, h₂⟩

/-! ## The integer difference -/

/-- `Σ K(p) · a_p` over a coefficient list, with each atom read through its
range (`readAt`). -/
def intSum {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (ρ : IEnv n) :
    List (Idx n × BitVec n) → Int
  | [] => 0
  | p :: r => K p * readAt rs p.1 (p.1.eval ρ) + intSum rs K ρ r

/-- `K` gives an integer representative of every coefficient in `l`. -/
def Reps {n : Nat} (K : Idx n × BitVec n → Int) (l : List (Idx n × BitVec n)) : Prop :=
  ∀ p ∈ l, BitVec.ofInt n (K p) = p.2

theorem ofInt_intSum {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (ρ : IEnv n)
    (l : List (Idx n × BitVec n)) (hK : Reps K l) :
    BitVec.ofInt n (intSum rs K ρ l) = sumEval ρ l := by
  induction l with
  | nil => simp [intSum, sumEval]
  | cons p r ih =>
      obtain ⟨a, k⟩ := p
      simp only [intSum, sumEval, BitVec.ofInt_add, BitVec.ofInt_mul, ofInt_readAt]
      rw [hK _ (List.mem_cons_self ..), ih (fun q hq => hK q (List.mem_cons_of_mem _ hq))]

/-- `2^w ∣ m` when `m` represents the zero bit-vector. -/
theorem dvd_of_ofInt_eq_zero {n : Nat} (m : Int) (h : BitVec.ofInt n m = 0) :
    (2 : Int) ^ n ∣ m := by
  have h1 := congrArg BitVec.toNat h
  have h0' : BitVec.toNat (0 : BitVec n) = 0 := by simp
  have e : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  rw [BitVec.toNat_ofInt, h0', e] at h1
  have hpos : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have h0 : 0 ≤ m % 2 ^ n := Int.emod_nonneg _ (by omega)
  exact Int.dvd_of_emod_eq_zero (by omega)

/-- **The two forms are equal only if `2^w` divides the integer difference.** -/
theorem dvd_of_eq {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (ρ : IEnv n) (heq : x.eval ρ = y.eval ρ) :
    (2 : Int) ^ n ∣ intSum rs K ρ (diffCoef x y) + Γ := by
  apply dvd_of_ofInt_eq_zero
  rw [BitVec.ofInt_add, ofInt_intSum rs K ρ _ hK, hΓ, sumEval_diff]
  simp only [Lin.eval] at heq
  grind

/-- A common divisor of the coefficient representatives divides the sum. -/
theorem dvd_intSum {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (ρ : IEnv n)
    (g : Int) (l : List (Idx n × BitVec n)) (hg : ∀ p ∈ l, g ∣ K p) :
    g ∣ intSum rs K ρ l := by
  induction l with
  | nil => exact Int.dvd_zero g
  | cons p r ih =>
      exact Int.dvd_add (Int.dvd_trans (hg p (List.mem_cons_self ..)) (Int.dvd_mul_right _ _))
        (ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)))

/-! ## The interval of the difference -/

/-- Bounds of `K · a` for `a` in `[lo, hi]`. -/
theorem mul_bounds (K lo hi a : Int) (h₁ : lo ≤ a) (h₂ : a ≤ hi) :
    min (K * lo) (K * hi) ≤ K * a ∧ K * a ≤ max (K * lo) (K * hi) := by
  by_cases hK : 0 ≤ K
  · have := Int.mul_le_mul_of_nonneg_left h₁ hK
    have := Int.mul_le_mul_of_nonneg_left h₂ hK
    omega
  · have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge hK)) h₁
    have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge hK)) h₂
    omega

/-- The integer interval of `Σ K(p) · a_p` that the ranges give (exact only
when the atoms are independent), or `none` when some key has no range. -/
def sumInterval {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) :
    List (Idx n × BitVec n) → Option (Int × Int)
  | [] => some (0, 0)
  | p :: r =>
      match rs p.1, sumInterval rs K r with
      | some rg, some (lo, hi) =>
          some (min (K p * rg.lo) (K p * rg.hi) + lo, max (K p * rg.lo) (K p * rg.hi) + hi)
      | _, _ => none

/-- The interval of the difference `Σ K_i · a_i + Γ` of two forms. -/
def diffInterval {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) : Option (Int × Int) :=
  (sumInterval rs K (diffCoef x y)).map fun b => (b.1 + Γ, b.2 + Γ)

theorem intSum_mem {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (ρ : IEnv n)
    (hr : RangesHold rs ρ) (l : List (Idx n × BitVec n)) (lo hi : Int)
    (h : sumInterval rs K l = some (lo, hi)) :
    lo ≤ intSum rs K ρ l ∧ intSum rs K ρ l ≤ hi := by
  induction l generalizing lo hi with
  | nil => simp only [sumInterval, Option.some.injEq, Prod.mk.injEq] at h; simp [intSum]; omega
  | cons p r ih =>
      simp only [sumInterval] at h
      split at h
      · rename_i rg lo' hi' hrg hsr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hlo, hhi⟩ := h
        have ⟨hr₁, hr₂⟩ := hr p.1 rg hrg
        have hm := mul_bounds (K p) rg.lo rg.hi _ hr₁ hr₂
        have := ih lo' hi' hsr
        simp only [intSum, readAt, hrg]
        omega
      · cases h

theorem diff_mem {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) (ρ : IEnv n) (hr : RangesHold rs ρ) (lo hi : Int)
    (h : diffInterval rs K Γ x y = some (lo, hi)) :
    lo ≤ intSum rs K ρ (diffCoef x y) + Γ ∧ intSum rs K ρ (diffCoef x y) + Γ ≤ hi := by
  unfold diffInterval at h
  cases hs : sumInterval rs K (diffCoef x y) with
  | none => rw [hs] at h; cases h
  | some b =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have := intSum_mem rs K ρ hr _ b.1 b.2 hs
      omega

/-! ## Representatives

`RangesHold` reads each atom by `toNat` or `toInt`. The ranges of
`BvRanges::repr` (`SeaM.Boundary.Linear.BvRange`) bound a representative
instead: an integer that agrees with the atom's value modulo `2^w`. For a sum
or a product by a numeral it is the integer sum or product of the operands'
representatives, which can lie outside both the `toNat` and the `toInt`
window (sea-mlir cfe9cc3, `include/sea/Expr/BvRange.hh:8-19`). The interval
of the difference only needs some integer reading of each atom that agrees
with its value modulo `2^w` and lies in its range, so the lemmas below take
`RepHold`. `RangesHold` implies it (`repHold_of_rangesHold`), and the
theorems stated with `RangesHold` are corollaries. -/

/-- Every known range holds a representative of the atom's value: an integer
that agrees with the value modulo `2^w` and lies in `[lo, hi]`. The `signed`
flag of the range is not read. -/
def RepHold {n : Nat} (rs : Ranges n) (ρ : IEnv n) : Prop :=
  ∀ a r, rs a = some r → ∃ x : Int, BitVec.ofInt n x = a.eval ρ ∧ r.lo ≤ x ∧ x ≤ r.hi

/-- Ranges that hold for the `toNat` or `toInt` reading hold for a
representative: the reading itself. -/
theorem repHold_of_rangesHold {n : Nat} {rs : Ranges n} {ρ : IEnv n} (hr : RangesHold rs ρ) :
    RepHold rs ρ :=
  fun a r h => ⟨r.read (a.eval ρ), ofInt_read r _, hr a r h⟩

/-- `Σ K(p) · rd(a_p)`: the integer sum with each atom read by `rd`. -/
def intSumBy {n : Nat} (rd : Idx n → Int) (K : Idx n × BitVec n → Int) :
    List (Idx n × BitVec n) → Int
  | [] => 0
  | p :: r => K p * rd p.1 + intSumBy rd K r

/-- Under `RepHold`, one reading `rd` picks a representative of every atom,
in its range when it has one. -/
theorem exists_reading {n : Nat} {rs : Ranges n} {ρ : IEnv n} (hr : RepHold rs ρ) :
    ∃ rd : Idx n → Int, ∀ a, BitVec.ofInt n (rd a) = a.eval ρ ∧
      ∀ r, rs a = some r → r.lo ≤ rd a ∧ rd a ≤ r.hi := by
  refine Classical.axiomOfChoice
    (r := fun a (x : Int) => BitVec.ofInt n x = a.eval ρ ∧
      ∀ r, rs a = some r → r.lo ≤ x ∧ x ≤ r.hi) fun a => ?_
  cases h : rs a with
  | none => exact ⟨((a.eval ρ).toNat : Int), ofInt_toNat _, fun r hr' => by cases hr'⟩
  | some r =>
      obtain ⟨x, hx, h₁, h₂⟩ := hr a r h
      refine ⟨x, hx, fun r' hr' => ?_⟩
      cases hr'
      exact ⟨h₁, h₂⟩

theorem ofInt_intSumBy {n : Nat} (rd : Idx n → Int) (K : Idx n × BitVec n → Int) (ρ : IEnv n)
    (hrd : ∀ a, BitVec.ofInt n (rd a) = a.eval ρ) (l : List (Idx n × BitVec n))
    (hK : Reps K l) : BitVec.ofInt n (intSumBy rd K l) = sumEval ρ l := by
  induction l with
  | nil => simp [intSumBy, sumEval]
  | cons p r ih =>
      obtain ⟨a, k⟩ := p
      simp only [intSumBy, sumEval, BitVec.ofInt_add, BitVec.ofInt_mul, hrd]
      rw [hK _ (List.mem_cons_self ..), ih (fun q hq => hK q (List.mem_cons_of_mem _ hq))]

theorem dvd_intSumBy {n : Nat} (rd : Idx n → Int) (K : Idx n × BitVec n → Int) (g : Int)
    (l : List (Idx n × BitVec n)) (hg : ∀ p ∈ l, g ∣ K p) : g ∣ intSumBy rd K l := by
  induction l with
  | nil => exact Int.dvd_zero g
  | cons p r ih =>
      exact Int.dvd_add (Int.dvd_trans (hg p (List.mem_cons_self ..)) (Int.dvd_mul_right _ _))
        (ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)))

theorem intSumBy_mem {n : Nat} (rs : Ranges n) (rd : Idx n → Int) (K : Idx n × BitVec n → Int)
    (hb : ∀ a r, rs a = some r → r.lo ≤ rd a ∧ rd a ≤ r.hi) (l : List (Idx n × BitVec n))
    (lo hi : Int) (h : sumInterval rs K l = some (lo, hi)) :
    lo ≤ intSumBy rd K l ∧ intSumBy rd K l ≤ hi := by
  induction l generalizing lo hi with
  | nil => simp only [sumInterval, Option.some.injEq, Prod.mk.injEq] at h; simp [intSumBy]; omega
  | cons p r ih =>
      simp only [sumInterval] at h
      split at h
      · rename_i rg lo' hi' hrg hsr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hlo, hhi⟩ := h
        have ⟨hr₁, hr₂⟩ := hb p.1 rg hrg
        have hm := mul_bounds (K p) rg.lo rg.hi _ hr₁ hr₂
        have := ih lo' hi' hsr
        simp only [intSumBy]
        omega
      · cases h

/-- **The main lemma, for representatives**: `never_of_congr_interval` with
`RepHold` in place of `RangesHold`. -/
theorem never_of_congr_interval_rep {n : Nat} (x y : Lin n) (rs : Ranges n)
    (K : Idx n × BitVec n → Int) (Γ g lo hi : Int)
    (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (hg : ∀ p ∈ diffCoef x y, g ∣ K p)
    (hI : diffInterval rs K Γ x y = some (lo, hi))
    (hnone : ∀ m : Int, lo ≤ m → m ≤ hi → (2 : Int) ^ n ∣ m → g ∣ m - Γ → False)
    (ρ : IEnv n) (hr : RepHold rs ρ) : x.eval ρ ≠ y.eval ρ := by
  intro heq
  obtain ⟨rd, hrd⟩ := exists_reading hr
  have hmem : lo ≤ intSumBy rd K (diffCoef x y) + Γ ∧ intSumBy rd K (diffCoef x y) + Γ ≤ hi := by
    unfold diffInterval at hI
    cases hs : sumInterval rs K (diffCoef x y) with
    | none => rw [hs] at hI; cases hI
    | some b =>
        rw [hs] at hI
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hI
        have := intSumBy_mem rs rd K (fun a r h => (hrd a).2 r h) _ b.1 b.2 hs
        omega
  refine hnone _ hmem.1 hmem.2 ?_ ?_
  · apply dvd_of_ofInt_eq_zero
    rw [BitVec.ofInt_add, ofInt_intSumBy rd K ρ (fun a => (hrd a).1) _ hK, hΓ, sumEval_diff]
    simp only [Lin.eval] at heq
    grind
  · rw [Int.add_sub_cancel]
    exact dvd_intSumBy rd K g _ hg

/-! ## Soundness -/

/-- **The main lemma: congruence and interval together.** Let `K` and `Γ`
represent the coefficients of `S_x - S_y` and the numeral difference
`c_x - c_y`, let `g` divide every `K_i`, and let the ranges give the interval
`[lo, hi]` of the difference. If no `m` in `[lo, hi]` is a multiple of `2^w`
congruent to `Γ` modulo `g`, the two forms are never equal where the ranges
hold. -/
theorem never_of_congr_interval {n : Nat} (x y : Lin n) (rs : Ranges n)
    (K : Idx n × BitVec n → Int) (Γ g lo hi : Int)
    (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (hg : ∀ p ∈ diffCoef x y, g ∣ K p)
    (hI : diffInterval rs K Γ x y = some (lo, hi))
    (hnone : ∀ m : Int, lo ≤ m → m ≤ hi → (2 : Int) ^ n ∣ m → g ∣ m - Γ → False)
    (ρ : IEnv n) (hr : RangesHold rs ρ) : x.eval ρ ≠ y.eval ρ :=
  never_of_congr_interval_rep x y rs K Γ g lo hi hK hΓ hg hI hnone ρ (repHold_of_rangesHold hr)

/-- **Interval only**: no multiple of `2^w` in the interval of the
difference. -/
theorem never_of_interval_only {n : Nat} (x y : Lin n) (rs : Ranges n)
    (K : Idx n × BitVec n → Int) (Γ lo hi : Int)
    (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (hI : diffInterval rs K Γ x y = some (lo, hi))
    (hnone : ∀ m : Int, lo ≤ m → m ≤ hi → (2 : Int) ^ n ∣ m → False)
    (ρ : IEnv n) (hr : RangesHold rs ρ) : x.eval ρ ≠ y.eval ρ :=
  never_of_congr_interval x y rs K Γ 1 lo hi hK hΓ (fun _ _ => Int.one_dvd _) hI
    (fun m h₁ h₂ h₃ _ => hnone m h₁ h₂ h₃) ρ hr

/-- **Congruence only**, with no ranges: no multiple of `2^w` is congruent
to `Γ` modulo `g`. -/
theorem never_of_congr {n : Nat} (x y : Lin n) (K : Idx n × BitVec n → Int) (Γ g : Int)
    (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (hg : ∀ p ∈ diffCoef x y, g ∣ K p)
    (hnone : ∀ m : Int, (2 : Int) ^ n ∣ m → g ∣ m - Γ → False)
    (ρ : IEnv n) : x.eval ρ ≠ y.eval ρ := by
  intro heq
  refine hnone _ (dvd_of_eq (fun _ => none) K Γ x y hK hΓ ρ heq) ?_
  rw [Int.add_sub_cancel]
  exact dvd_intSum _ K ρ g _ hg

/-- `m` lies in the interval of the difference, when the ranges give one. -/
def InWindow {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) (m : Int) : Prop :=
  match diffInterval rs K Γ x y with
  | some (lo, hi) => lo ≤ m ∧ m ≤ hi
  | none => True

/-- **The certificate of the difference decider.** Representatives `K` and
`Γ` and a modulus `g` dividing every `K_i`, such that no `m` in the interval of
the difference (all of `Int` when some key has no range) is a multiple of
`2^w` congruent to `Γ` modulo `g`. Every NEVER class of the decider (residue,
interval, congruence, signed: sea-mlir cfe9cc3,
`include/sea/Expr/DiffDecider.hh:17-26`, `test()` `:324-364`) is a
certificate. -/
def DiffApart {n : Nat} (rs : Ranges n) (x y : Lin n) : Prop :=
  ∃ (K : Idx n × BitVec n → Int) (Γ g : Int),
    Reps K (diffCoef x y) ∧ BitVec.ofInt n Γ = x.c - y.c ∧
    (∀ p ∈ diffCoef x y, g ∣ K p) ∧
    ∀ m : Int, InWindow rs K Γ x y m → (2 : Int) ^ n ∣ m → g ∣ m - Γ → False

/-- **A certificate makes the forms never equal** where each range holds a
representative of its atom. -/
theorem diffApart_sound_rep {n : Nat} (rs : Ranges n) (x y : Lin n) (h : DiffApart rs x y)
    (ρ : IEnv n) (hr : RepHold rs ρ) : x.eval ρ ≠ y.eval ρ := by
  obtain ⟨K, Γ, g, hK, hΓ, hg, hnone⟩ := h
  unfold InWindow at hnone
  cases hI : diffInterval rs K Γ x y with
  | none =>
      rw [hI] at hnone
      exact never_of_congr x y K Γ g hK hΓ hg (fun m h₁ h₂ => hnone m trivial h₁ h₂) ρ
  | some b =>
      rw [hI] at hnone
      exact never_of_congr_interval_rep x y rs K Γ g b.1 b.2 hK hΓ hg hI
        (fun m h₁ h₂ h₃ h₄ => hnone m ⟨h₁, h₂⟩ h₃ h₄) ρ hr

/-- **A certificate makes the forms never equal** where the ranges hold. -/
theorem diffApart_sound {n : Nat} (rs : Ranges n) (x y : Lin n) (h : DiffApart rs x y)
    (ρ : IEnv n) (hr : RangesHold rs ρ) : x.eval ρ ≠ y.eval ρ :=
  diffApart_sound_rep rs x y h ρ (repHold_of_rangesHold hr)

/-! ## ALWAYS

sea-mlir cfe9cc3, `include/sea/Expr/DiffDecider.hh:325-327`: a difference
with no atom and constant `0` is ALWAYS. The caller keeps the constraint
(`Ackermann.hh:1326-1331`), and a leaf pair that is ALWAYS counts as one that
may be equal (`DiffDecider.hh:313-314`). -/

/-- **ALWAYS: a zero difference makes the forms equal** in every model. -/
theorem always_eq {n : Nat} (x y : Lin n) (hs : diffCoef x y = []) (hc : x.c = y.c)
    (ρ : IEnv n) : x.eval ρ = y.eval ρ := by
  have h := sumEval_diff ρ x y
  rw [hs] at h
  simp only [sumEval] at h
  simp only [Lin.eval, hc]
  have : sumEval ρ x.coef = sumEval ρ y.coef := by grind
  rw [this]

/-- **An ALWAYS pair has no certificate**, whatever the ranges. So a leaf pair
that is ALWAYS blocks the leaf-wise decider, as in the C++. -/
theorem not_diffApart_of_always {n : Nat} (rs : Ranges n) (x y : Lin n)
    (hs : diffCoef x y = []) (hc : x.c = y.c) : ¬ DiffApart rs x y := by
  rintro ⟨K, Γ, g, -, hΓ, -, hnone⟩
  have hΓ0 : BitVec.ofInt n Γ = 0 := by rw [hΓ, hc]; simp
  refine hnone Γ ?_ (dvd_of_ofInt_eq_zero Γ hΓ0) (by simp)
  simp [InWindow, diffInterval, hs, sumInterval]

/-! ## Executable checks -/

/-- No multiple of `M > 0` lies in `[lo, hi]`: the largest multiple at most
`hi` is below `lo`. -/
def noMultiple (M lo hi : Int) : Bool := decide (hi / M * M < lo)

theorem noMultiple_sound (M lo hi : Int) (hM : 0 < M) (h : noMultiple M lo hi = true)
    (m : Int) (h₁ : lo ≤ m) (h₂ : m ≤ hi) (hd : M ∣ m) : False := by
  simp only [noMultiple, decide_eq_true_eq] at h
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≤ hi / M := Int.le_ediv_of_mul_le hM (by rw [Int.mul_comm]; exact h₂)
  have := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hM)
  rw [Int.mul_comm q M] at this
  omega

/-- **The interval check**: the ranges give an interval of the difference
that holds no multiple of `2^w`. Signed ranges and the choice of `K` enter
through the interval. -/
def intervalApart {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) : Bool :=
  match diffInterval rs K Γ x y with
  | some (lo, hi) => noMultiple (2 ^ n) lo hi
  | none => false

theorem intervalApart_cert {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (h : intervalApart rs K Γ x y = true) : DiffApart rs x y := by
  refine ⟨K, Γ, 1, hK, hΓ, fun _ _ => Int.one_dvd _, fun m hw hd _ => ?_⟩
  unfold intervalApart at h; unfold InWindow at hw
  split at h
  · rename_i lo hi hI
    rw [hI] at hw
    exact noMultiple_sound _ lo hi (Int.pow_pos (by decide)) h m hw.1 hw.2 hd
  · cases h

/-- The gcd of the coefficient representatives (`0` for no coefficient). -/
def coefGcd {n : Nat} (K : Idx n × BitVec n → Int) (l : List (Idx n × BitVec n)) : Int :=
  l.foldr (fun p acc => (Int.gcd (K p) acc : Int)) 0

theorem coefGcd_dvd {n : Nat} (K : Idx n × BitVec n → Int) (l : List (Idx n × BitVec n)) :
    ∀ p ∈ l, coefGcd K l ∣ K p := by
  induction l with
  | nil => intro p hp; cases hp
  | cons q r ih =>
      intro p hp
      simp only [coefGcd, List.foldr_cons] at ih ⊢
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Int.gcd_dvd_left _ _
      · exact Int.dvd_trans (Int.gcd_dvd_right _ _) (ih p hp)

/-- **The congruence check with no ranges**: `gcd(g, 2^w)` does not divide
`Γ`, for `g` the gcd of the representatives. -/
def congrApart {n : Nat} (K : Idx n × BitVec n → Int) (Γ : Int) (x y : Lin n) : Bool :=
  Γ % (Int.gcd (coefGcd K (diffCoef x y)) (2 ^ n) : Int) != 0

theorem congrApart_cert {n : Nat} (rs : Ranges n) (K : Idx n × BitVec n → Int) (Γ : Int)
    (x y : Lin n) (hK : Reps K (diffCoef x y)) (hΓ : BitVec.ofInt n Γ = x.c - y.c)
    (h : congrApart K Γ x y = true) : DiffApart rs x y := by
  refine ⟨K, Γ, coefGcd K (diffCoef x y), hK, hΓ, coefGcd_dvd K _, fun m _ hd hg => ?_⟩
  simp only [congrApart, bne_iff_ne, ne_eq] at h
  apply h
  apply Int.emod_eq_zero_of_dvd
  have h₁ := Int.dvd_trans (Int.gcd_dvd_right (coefGcd K (diffCoef x y)) (2 ^ n)) hd
  have h₂ := Int.dvd_trans (Int.gcd_dvd_left (coefGcd K (diffCoef x y)) (2 ^ n)) hg
  have := Int.dvd_sub h₁ h₂
  rwa [Int.sub_sub_self] at this

/-- The signed representative: `toInt`, so `2^w - 1` reads as `-1`. -/
def signedRep {n : Nat} (p : Idx n × BitVec n) : Int := p.2.toInt

theorem reps_signedRep {n : Nat} (l : List (Idx n × BitVec n)) : Reps signedRep l :=
  fun _ _ => BitVec.ofInt_toInt

/-- The interval check with signed representatives of the coefficients and
of the numeral difference. -/
def intervalCheck {n : Nat} (rs : Ranges n) (x y : Lin n) : Bool :=
  intervalApart rs signedRep (x.c - y.c).toInt x y

/-- The unbounded congruence check with signed representatives. -/
def congrCheck {n : Nat} (x y : Lin n) : Bool :=
  congrApart signedRep (x.c - y.c).toInt x y

theorem intervalCheck_cert {n : Nat} (rs : Ranges n) (x y : Lin n)
    (h : intervalCheck rs x y = true) : DiffApart rs x y :=
  intervalApart_cert rs _ _ x y (reps_signedRep _) BitVec.ofInt_toInt h

theorem congrCheck_cert {n : Nat} (rs : Ranges n) (x y : Lin n)
    (h : congrCheck x y = true) : DiffApart rs x y :=
  congrApart_cert rs _ _ x y (reps_signedRep _) BitVec.ofInt_toInt h

/-! ## The leaf-wise decider

The unsplit forms are tried first. If that fails, the leaves of each side
are paired. Ranges are keyed by `Idx`, and `RangesHold` covers every key, so
the keys of a leaf's coefficients need no extra hypothesis. -/

/-- The pair is never equal: the unsplit forms have a certificate, or every
pair of leaves does. Unlike the C++ (sea-mlir cfe9cc3,
`include/sea/Expr/DiffDecider.hh:28-35`), the leaves carry no conditions, so
pairs that no model reaches need a certificate too; `NeverByFeasible` drops
them. -/
def NeverBy {n : Nat} (rs : Ranges n) (cap : Nat) (vals : Values n) (a b : Idx n) : Prop :=
  DiffApart rs (lin vals a) (lin vals b) ∨
    ∀ x ∈ leaves cap vals a, ∀ y ∈ leaves cap vals b, DiffApart rs x y

/-- The leaf-wise decider with a pair test `ok` (`neverEqual` with the test
as a parameter): the unsplit forms pass, or every pair of leaves passes. -/
def neverEqualBy {n : Nat} (ok : Lin n → Lin n → Bool) (cap : Nat) (vals : Values n)
    (a b : Idx n) : Bool :=
  ok (lin vals a) (lin vals b) ||
    (leaves cap vals a).all fun x => (leaves cap vals b).all fun y => ok x y

/-- A pair test whose `true` gives a certificate makes `NeverBy` hold. -/
theorem neverEqualBy_neverBy {n : Nat} (rs : Ranges n) (ok : Lin n → Lin n → Bool)
    (hok : ∀ x y, ok x y = true → DiffApart rs x y) (cap : Nat) (vals : Values n)
    (a b : Idx n) (h : neverEqualBy ok cap vals a b = true) : NeverBy rs cap vals a b := by
  simp only [neverEqualBy, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact Or.inl (hok _ _ h)
  · exact Or.inr fun x hx y hy => hok _ _ (h x hx y hy)

/-- **The leaf-wise decider is sound** under layout values and ranges that
hold. -/
theorem neverBy_sound {n : Nat} (rs : Ranges n) (cap : Nat) (vals : Values n) (a b : Idx n)
    (h : NeverBy rs cap vals a b) (ρ : IEnv n) (hv : ValuesHold vals ρ)
    (hr : RangesHold rs ρ) : a.eval ρ ≠ b.eval ρ := by
  rcases h with h | h
  · rw [← eval_lin vals ρ hv a, ← eval_lin vals ρ hv b]
    exact diffApart_sound rs _ _ h ρ hr
  · obtain ⟨x, hx, ex⟩ := leaves_cover cap vals ρ hv a
    obtain ⟨y, hy, ey⟩ := leaves_cover cap vals ρ hv b
    rw [← ex, ← ey]
    exact diffApart_sound rs x y (h x hx y hy) ρ hr

/-! ## Leaves with conditions

sea-mlir cfe9cc3, `include/sea/Expr/DiffDecider.hh:28-35`, `leaves()`
(`:248-303`), `merge` and `compatible` (`:205-240`), and the leaf loop of
`decide()` (`:131-147`). Each leaf records the ite conditions it was taken
under. A combination that takes one condition both ways cannot occur in any
model: `leavesC` drops it inside one term, and `NeverByFeasible` skips it
across the two terms. A condition is named by the `cond` of `Idx.ite`, so two
ites with one name share their condition, as two ites over one C++ node do.
The correspondence gives each C++ condition node its own name, and `ρ.conds`
gives it that node's value. Lean reads the conditions as free Booleans, so
conditions that the C++ relates (one atom, two nodes) are independent here, as
they are in `compatible`.

`leaves` tracks no conditions, so `NeverBy` needs a certificate for such
pairs too. The C++ test `testSplit`
(`unittests/DiffDecider/DiffDeciderTest.cpp:287-297`) has a pair
that only the condition-tracking decider proves. -/

/-- A partial assignment of ite conditions: `(c, v)` says that condition `c`
was taken as `v`. -/
abbrev Conds := List (Nat × Bool)

/-- The assignment agrees with the conditions of the model. -/
def Agrees {n : Nat} (ρ : IEnv n) (cs : Conds) : Prop := ∀ p ∈ cs, ρ.conds p.1 = p.2

/-- No condition is taken one way in `x` and the other way in `y`
(`compatible`). -/
def compat (x y : Conds) : Bool :=
  x.all fun p => y.all fun q => p.1 != q.1 || p.2 == q.2

/-- `merge`: both assignments together, or `none` when they take one condition
both ways. -/
def mergeConds (x y : Conds) : Option Conds := if compat x y then some (x ++ y) else none

theorem compat_of_agrees {n : Nat} (ρ : IEnv n) {x y : Conds} (hx : Agrees ρ x)
    (hy : Agrees ρ y) : compat x y = true := by
  simp only [compat, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  intro p hp q hq
  by_cases h : p.1 = q.1
  · exact Or.inr (by rw [← hx p hp, ← hy q hq, h])
  · exact Or.inl h

theorem agrees_append {n : Nat} (ρ : IEnv n) {x y : Conds} (hx : Agrees ρ x)
    (hy : Agrees ρ y) : Agrees ρ (x ++ y) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hx p h
  · exact hy p h

theorem mergeConds_of_agrees {n : Nat} (ρ : IEnv n) {x y : Conds} (hx : Agrees ρ x)
    (hy : Agrees ρ y) : mergeConds x y = some (x ++ y) := by
  simp [mergeConds, compat_of_agrees ρ hx hy]

/-- `combine` with conditions: every sum (or difference) of a leaf of each
side whose conditions merge. Above the cap the result is empty; the cap counts
only the combinations whose conditions merge (`maxLeaves`,
`DiffDecider.hh:283-286`). -/
def combineC {n : Nat} (cap : Nat) (xs ys : List (Lin n × Conds)) (k : BitVec n) :
    List (Lin n × Conds) :=
  let r := xs.flatMap fun x => ys.filterMap fun y =>
    (mergeConds x.2 y.2).map fun c => (x.1.add (y.1.scale k), c)
  if r.length ≤ cap then r else []

/-- `DiffDecider::leaves` (`DiffDecider.hh:248-303`): the leaves of a term
through ite, sum and difference, each with the conditions it was taken under.
A node with no leaf or with more than `cap` leaves is one leaf, its linear
form, with no condition. -/
def leavesC {n : Nat} (cap : Nat) (vals : Values n) : Idx n → List (Lin n × Conds)
  | .ite cd t e =>
      let r := (leavesC cap vals t).filterMap (fun l => (mergeConds l.2 [(cd, true)]).map (l.1, ·)) ++
        (leavesC cap vals e).filterMap (fun l => (mergeConds l.2 [(cd, false)]).map (l.1, ·))
      if r.length ≤ cap ∧ r ≠ [] then r else [(lin vals (.ite cd t e), [])]
  | .add a b =>
      let r := combineC cap (leavesC cap vals a) (leavesC cap vals b) 1
      if r = [] then [(lin vals (.add a b), [])] else r
  | .sub a b =>
      let r := combineC cap (leavesC cap vals a) (leavesC cap vals b) (-1)
      if r = [] then [(lin vals (.sub a b), [])] else r
  | t => [(lin vals t, [])]

/-- **The cover lemma**: in every model where the layout values hold, some leaf
whose conditions agree with the model has the term's value. -/
theorem leavesC_cover {n : Nat} (cap : Nat) (vals : Values n) (ρ : IEnv n)
    (hv : ValuesHold vals ρ) (t : Idx n) :
    ∃ l ∈ leavesC cap vals t, Agrees ρ l.2 ∧ l.1.eval ρ = t.eval ρ := by
  have one : ∀ s : Idx n,
      ∃ l ∈ [(lin vals s, ([] : Conds))], Agrees ρ l.2 ∧ l.1.eval ρ = s.eval ρ :=
    fun s => ⟨_, List.mem_singleton_self _, fun _ h => by simp at h, eval_lin vals ρ hv s⟩
  induction t with
  | ite cd t e iht ihe =>
      simp only [leavesC]; split
      · obtain ⟨lt, hlt, at', et⟩ := iht vals ρ hv one; obtain ⟨le, hle, ae, ee⟩ := ihe vals ρ hv one
        cases hc : ρ.conds cd
        · have hm : mergeConds le.2 [(cd, false)] = some (le.2 ++ [(cd, false)]) :=
            mergeConds_of_agrees ρ ae (by simp [Agrees, hc])
          refine ⟨(le.1, le.2 ++ [(cd, false)]), List.mem_append_right _
            (List.mem_filterMap.mpr ⟨le, hle, by rw [hm]; rfl⟩),
            agrees_append ρ ae (by simp [Agrees, hc]), ?_⟩
          simp [Idx.eval, hc, ee]
        · have hm : mergeConds lt.2 [(cd, true)] = some (lt.2 ++ [(cd, true)]) :=
            mergeConds_of_agrees ρ at' (by simp [Agrees, hc])
          refine ⟨(lt.1, lt.2 ++ [(cd, true)]), List.mem_append_left _
            (List.mem_filterMap.mpr ⟨lt, hlt, by rw [hm]; rfl⟩),
            agrees_append ρ at' (by simp [Agrees, hc]), ?_⟩
          simp [Idx.eval, hc, et]
      · exact one _
  | add a b iha ihb =>
      simp only [leavesC]; split
      · exact one _
      · rename_i hne
        obtain ⟨la, hla, aa, ea⟩ := iha vals ρ hv one; obtain ⟨lb, hlb, ab, eb⟩ := ihb vals ρ hv one
        unfold combineC at hne ⊢
        dsimp only at hne ⊢
        split
        · refine ⟨(la.1.add (lb.1.scale 1), la.2 ++ lb.2), ?_, agrees_append ρ aa ab, ?_⟩
          · refine List.mem_flatMap.mpr ⟨la, hla, List.mem_filterMap.mpr ⟨lb, hlb, ?_⟩⟩
            rw [mergeConds_of_agrees ρ aa ab]; rfl
          · simp only [Lin.eval_add, Lin.eval_scale, ea, eb, Idx.eval]; grind
        · simp_all
  | sub a b iha ihb =>
      simp only [leavesC]; split
      · exact one _
      · rename_i hne
        obtain ⟨la, hla, aa, ea⟩ := iha vals ρ hv one; obtain ⟨lb, hlb, ab, eb⟩ := ihb vals ρ hv one
        unfold combineC at hne ⊢
        dsimp only at hne ⊢
        split
        · refine ⟨(la.1.add (lb.1.scale (-1)), la.2 ++ lb.2), ?_, agrees_append ρ aa ab, ?_⟩
          · refine List.mem_flatMap.mpr ⟨la, hla, List.mem_filterMap.mpr ⟨lb, hlb, ?_⟩⟩
            rw [mergeConds_of_agrees ρ aa ab]; rfl
          · simp only [Lin.eval_add, Lin.eval_scale, ea, eb, Idx.eval]; grind
        · simp_all
  | atom a => exact one _
  | num c => exact one _
  | neg a _ => exact one _
  | mul a b _ _ => exact one _
  | _ => exact one _

/-- **The leaf-wise decider with conditions** (`decide()`, `DiffDecider.hh:104-157`):
the unsplit forms have a certificate, or every feasible pair of leaves does.
A pair is feasible when no condition is taken both ways; an infeasible pair
needs nothing. -/
def NeverByFeasible {n : Nat} (rs : Ranges n) (cap : Nat) (vals : Values n) (a b : Idx n) :
    Prop :=
  DiffApart rs (lin vals a) (lin vals b) ∨
    ∀ x ∈ leavesC cap vals a, ∀ y ∈ leavesC cap vals b, compat x.2 y.2 = true →
      DiffApart rs x.1 y.1

/-- `NeverByFeasible` with a pair test `ok`, as a decision procedure. -/
def neverEqualByFeasible {n : Nat} (ok : Lin n → Lin n → Bool) (cap : Nat) (vals : Values n)
    (a b : Idx n) : Bool :=
  ok (lin vals a) (lin vals b) ||
    (leavesC cap vals a).all fun x => (leavesC cap vals b).all fun y =>
      !compat x.2 y.2 || ok x.1 y.1

/-- A pair test whose `true` gives a certificate makes `NeverByFeasible`
hold. -/
theorem neverEqualByFeasible_neverByFeasible {n : Nat} (rs : Ranges n)
    (ok : Lin n → Lin n → Bool) (hok : ∀ x y, ok x y = true → DiffApart rs x y) (cap : Nat)
    (vals : Values n) (a b : Idx n) (h : neverEqualByFeasible ok cap vals a b = true) :
    NeverByFeasible rs cap vals a b := by
  simp only [neverEqualByFeasible, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact Or.inl (hok _ _ h)
  · refine Or.inr fun x hx y hy hc => hok _ _ ?_
    rcases h x hx y hy with h' | h'
    · rw [hc] at h'; cases h'
    · exact h'

/-- **The leaf-wise decider with conditions is sound** under layout values
and ranges that hold. The two leaves that the cover lemma picks agree with
the model, so their conditions are compatible. -/
theorem neverByFeasible_sound {n : Nat} (rs : Ranges n) (cap : Nat) (vals : Values n)
    (a b : Idx n) (h : NeverByFeasible rs cap vals a b) (ρ : IEnv n) (hv : ValuesHold vals ρ)
    (hr : RangesHold rs ρ) : a.eval ρ ≠ b.eval ρ := by
  rcases h with h | h
  · rw [← eval_lin vals ρ hv a, ← eval_lin vals ρ hv b]
    exact diffApart_sound rs _ _ h ρ hr
  · obtain ⟨x, hx, ax, ex⟩ := leavesC_cover cap vals ρ hv a
    obtain ⟨y, hy, ay, ey⟩ := leavesC_cover cap vals ρ hv b
    rw [← ex, ← ey]
    exact diffApart_sound rs x.1 y.1 (h x hx y hy (compat_of_agrees ρ ax ay)) ρ hr

/-- **The leaf-wise decider with conditions and a pair test `ok`.** If every
pair of forms that `ok` accepts is never equal in the model, the unsplit
forms pass `ok`, or every feasible pair of leaves does, the two terms differ.
`neverByFeasible_sound` is the case `ok = DiffApart rs`; the C++ pair test
tries two range tables (`SeaM.Boundary.Linear.BvRange.ReprApart`). -/
theorem neverByFeasible_sound_by {n : Nat} (ok : Lin n → Lin n → Prop) (cap : Nat)
    (vals : Values n) (a b : Idx n) (ρ : IEnv n) (hv : ValuesHold vals ρ)
    (hok : ∀ x y, ok x y → x.eval ρ ≠ y.eval ρ)
    (h : ok (lin vals a) (lin vals b) ∨
      ∀ x ∈ leavesC cap vals a, ∀ y ∈ leavesC cap vals b, compat x.2 y.2 = true → ok x.1 y.1) :
    a.eval ρ ≠ b.eval ρ := by
  rcases h with h | h
  · rw [← eval_lin vals ρ hv a, ← eval_lin vals ρ hv b]
    exact hok _ _ h
  · obtain ⟨x, hx, ax, ex⟩ := leavesC_cover cap vals ρ hv a
    obtain ⟨y, hy, ay, ey⟩ := leavesC_cover cap vals ρ hv b
    rw [← ex, ← ey]
    exact hok _ _ (h x hx y hy (compat_of_agrees ρ ax ay))

end SeaM.Boundary.Linear

namespace SeaM.Boundary.Ackermann
open SeaM.Boundary.Linear

/-- **The difference decider discharges `Covered`.** A pair whose linear
forms (after the layout substitution) have a `DiffApart` certificate, under
layout values and ranges that hold in every model of the query, is never
equal in every model of the query. The C++ caller runs the decider on the
`w`-bit read indices with the layout values (sea-mlir cfe9cc3,
`include/sea/Expr/Ackermann.hh:834-837`, `decided()` `:1316-1333`). -/
theorem never_of_diffApart {n : Nat} {S V : Type} (R : Nat → Read n S V)
    (φ : S → (Nat → V) → Prop) (env : S → (Nat → V) → IEnv n) (vals : Values n)
    (rs : Ranges n) (hvals : ∀ σ ν, φ σ ν → ValuesHold vals (env σ ν))
    (hrs : ∀ σ ν, φ σ ν → RangesHold rs (env σ ν)) (k l : Nat) (ik il : Idx n)
    (hk : ∀ σ ν, (R k).idx σ ν = ik.eval (env σ ν))
    (hl : ∀ σ ν, (R l).idx σ ν = il.eval (env σ ν))
    (h : DiffApart rs (lin vals ik) (lin vals il)) :
    ∀ σ ν, φ σ ν → (R k).idx σ ν ≠ (R l).idx σ ν := by
  intro σ ν hφ
  rw [hk, hl, ← eval_lin vals _ (hvals σ ν hφ) ik, ← eval_lin vals _ (hvals σ ν hφ) il]
  exact diffApart_sound rs _ _ h _ (hrs σ ν hφ)

/-- **The leaf-wise difference decider discharges `Covered`.** The unsplit
forms or every pair of leaves have a certificate, under layout values and
ranges that hold in every model of the query (the caller of
`never_of_diffApart`). -/
theorem never_of_leafDiff {n : Nat} {S V : Type} (R : Nat → Read n S V)
    (φ : S → (Nat → V) → Prop) (env : S → (Nat → V) → IEnv n) (vals : Values n)
    (rs : Ranges n) (hvals : ∀ σ ν, φ σ ν → ValuesHold vals (env σ ν))
    (hrs : ∀ σ ν, φ σ ν → RangesHold rs (env σ ν)) (cap : Nat) (k l : Nat) (ik il : Idx n)
    (hk : ∀ σ ν, (R k).idx σ ν = ik.eval (env σ ν))
    (hl : ∀ σ ν, (R l).idx σ ν = il.eval (env σ ν))
    (h : NeverBy rs cap vals ik il) :
    ∀ σ ν, φ σ ν → (R k).idx σ ν ≠ (R l).idx σ ν := by
  intro σ ν hφ
  rw [hk, hl]
  exact neverBy_sound rs cap vals ik il h _ (hvals σ ν hφ) (hrs σ ν hφ)

/-- **The leaf-wise difference decider with conditions discharges
`Covered`.** The unsplit forms or every feasible pair of leaves have a
certificate, under layout values and ranges that hold in every model of the
query. This is the C++ decider's NEVER at the `w`-bit read indices (sea-mlir
cfe9cc3, `include/sea/Expr/Ackermann.hh:834-837`). -/
theorem never_of_leafDiffFeasible {n : Nat} {S V : Type} (R : Nat → Read n S V)
    (φ : S → (Nat → V) → Prop) (env : S → (Nat → V) → IEnv n) (vals : Values n)
    (rs : Ranges n) (hvals : ∀ σ ν, φ σ ν → ValuesHold vals (env σ ν))
    (hrs : ∀ σ ν, φ σ ν → RangesHold rs (env σ ν)) (cap : Nat) (k l : Nat) (ik il : Idx n)
    (hk : ∀ σ ν, (R k).idx σ ν = ik.eval (env σ ν))
    (hl : ∀ σ ν, (R l).idx σ ν = il.eval (env σ ν))
    (h : NeverByFeasible rs cap vals ik il) :
    ∀ σ ν, φ σ ν → (R k).idx σ ν ≠ (R l).idx σ ν := by
  intro σ ν hφ
  rw [hk, hl]
  exact neverByFeasible_sound rs cap vals ik il h _ (hvals σ ν hφ) (hrs σ ν hφ)

end SeaM.Boundary.Ackermann
