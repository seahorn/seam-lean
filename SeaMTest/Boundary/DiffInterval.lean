-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.DiffInterval
import SeaM.VCDefs.Narrow

/-! Examples and negative controls for the difference decider
(`SeaM.Boundary.Linear.DiffApart`): one positive example per class, and the
control that a `w`-bit answer must not be reused for offsets narrowed to `k`
bits. -/
namespace SeaMTest.DiffInterval
open SeaM.Boundary.Linear

def a : Idx 8 := .atom 0
def b : Idx 8 := .atom 1
def none8 : Values 8 := fun _ => none

/-- Unsigned ranges `a ∈ [0, 10]`, `b ∈ [16, 31]`. -/
def rsAB : Ranges 8 := fun t =>
  if t = .atom 0 then some ⟨false, 0, 10⟩
  else if t = .atom 1 then some ⟨false, 16, 31⟩ else none

/-! ## Interval

`a - b` lies in `[-31, -6]`, which holds no multiple of `256`. The residue
test cannot tell: the coefficients are `1` and `-1`. -/

example : intervalCheck rsAB (lin none8 a) (lin none8 b) = true := by decide
example : apart (lin none8 a) (lin none8 b) = false := by decide
/-- Without ranges the interval check keeps the pair. -/
example : intervalCheck (fun _ => none) (lin none8 a) (lin none8 b) = false := by decide

/-! ## Congruence and interval

`3a` and `3b + 1` with `a, b ∈ [0, 10]`: the difference `m = 3a - 3b - 1`
lies in `[-31, 29]`. Its only multiple of `256` there is `0`, and
`0 ≢ -1 (mod 3)`. Neither check alone answers: the interval holds `0`, and
`gcd(3, 256) = 1` divides every constant. -/

def rsAB10 : Ranges 8 := fun t =>
  if t = .atom 0 then some ⟨false, 0, 10⟩
  else if t = .atom 1 then some ⟨false, 0, 10⟩ else none

def x3 : Lin 8 := lin none8 (.mul (.num 3) a)
def y3 : Lin 8 := lin none8 (.add (.mul (.num 3) b) (.num 1))

example : diffInterval rsAB10 signedRep (x3.c - y3.c).toInt x3 y3 = some (-31, 29) := by decide
example : intervalCheck rsAB10 x3 y3 = false := by decide
example : congrCheck x3 y3 = false := by decide

theorem congr_interval_apart : DiffApart rsAB10 x3 y3 := by
  have hI : diffInterval rsAB10 signedRep (-1) x3 y3 = some (-31, 29) := by decide
  refine ⟨signedRep, -1, 3, reps_signedRep _, by decide, by decide, ?_⟩
  simp only [InWindow, hI]
  intro m ⟨h₁, h₂⟩ h₃ h₄
  omega

/-! ## Congruence without ranges

`6a` and `10b + 3`: every coefficient is even and the constant is odd. As
`gcd(g, 2^w)` is a power of two, this class accepts the residue test's
pairs. -/

example : congrCheck (lin none8 (.mul (.num 6) a)) (lin none8 (.add (.mul (.num 10) b) (.num 3)))
    = true := by decide
example : apart (lin none8 (.mul (.num 6) a)) (lin none8 (.add (.mul (.num 10) b) (.num 3)))
    = true := by decide

/-! ## Signed representatives

`255 · a` against `20`, with `a` a sign extension from 4 bits, so
`a.toInt ∈ [-8, 7]`. With the coefficient read as `-1` and the constant as
`-20`, the difference `-a - 20` lies in `[-27, -12]`. With the unsigned
readings `255` and `236`, the interval is `[-1804, 2021]`, which holds `0`,
and the check keeps the pair. -/

def rsSext : Ranges 8 := fun t => if t = .atom 0 then some ⟨true, -8, 7⟩ else none

def xs : Lin 8 := lin none8 (.mul (.num 255) a)
def ys : Lin 8 := lin none8 (.num 20)

example : intervalCheck rsSext xs ys = true := by decide
example : intervalApart rsSext (fun p => (p.2.toNat : Int)) ((xs.c - ys.c).toNat : Int) xs ys
    = false := by decide

/-- The range holds when atom `0` is a sign extension from 4 bits (`wide := 0`:
no term here has an operand of another width). -/
theorem rsSext_holds (v : BitVec 4) (cs : Nat → Bool) :
    RangesHold rsSext { atoms := fun _ => v.signExtend 8, conds := cs, wide := fun _ _ => 0 } := by
  intro t r h
  simp only [rsSext] at h
  split at h
  · cases h; subst_vars
    have := range_sext (w := 8) v (by decide)
    exact Range.holds_signed _ _ _ (by simpa [Idx.eval] using this.1)
      (by simpa [Idx.eval] using this.2)
  · cases h

/-! ## Layout values

With the layout value `a = 5` and `b ∈ [0, 4]`, the difference `5 - b` lies
in `[1, 5]`. Without the layout value, `a` has no range and the check keeps
the pair. -/

def layout : Values 8 := fun t => if t = 0 then some 5 else none
def rsB : Ranges 8 := fun t => if t = .atom 1 then some ⟨false, 0, 4⟩ else none

example : intervalCheck rsB (lin layout a) (lin layout b) = true := by decide
example : intervalCheck rsB (lin none8 a) (lin none8 b) = false := by decide

/-! ## A `w`-bit answer does not carry over to `k` bits

Offsets `0` and `2048` of one base, over a 64-bit index, narrowed to
`k = 11` bits. At 64 bits the difference `-2048` is no multiple of `2^64`,
so the interval check answers "never equal". At 11 bits both offsets are
`0`, so the narrowed indices are equal: `drop_interval` needs a certificate
found at `k` bits, and none exists. -/

def none64 : Values 64 := fun _ => none
def none11 : Values 11 := fun _ => none

example : intervalCheck (fun _ => none) (lin none64 (.num 0)) (lin none64 (.num 2048)) = true := by
  decide

/-- The narrowed indices are equal for every base. -/
theorem narrowed_equal (base : BitVec 64) :
    base + ((0#64).setWidth 11).setWidth 64 = base + ((2048#64).setWidth 11).setWidth 64 := by
  have : (2048#64).setWidth 11 = (0#64).setWidth 11 := by decide
  rw [this]

/-- No certificate exists for the 11-bit offsets. -/
theorem no_cert_at_k :
    ¬ DiffApart (fun _ => none) (lin none11 (.num ((0#64).setWidth 11)))
      (lin none11 (.num ((2048#64).setWidth 11))) := by
  intro h
  -- `wide := 0`: no term here has an operand of another width.
  exact diffApart_sound _ _ _ h { atoms := fun _ => 0, conds := fun _ => false, wide := fun _ _ => 0 }
    (by intro t r h'; cases h') (by decide)

/-- The negative control as one statement: a 64-bit certificate exists for
offsets `0` and `2048`, yet the 11-bit narrowed indices are equal. -/
theorem no_reuse_at_k :
    ¬ ∀ base : BitVec 64,
      DiffApart (fun _ => none) (lin none64 (.num 0)) (lin none64 (.num 2048)) →
        base + ((0#64).setWidth 11).setWidth 64 ≠ base + ((2048#64).setWidth 11).setWidth 64 := by
  intro h
  have hc : DiffApart (fun _ => none) (lin none64 (.num 0)) (lin none64 (.num 2048)) :=
    intervalCheck_cert _ _ _ (by decide)
  exact h 0 hc (narrowed_equal 0)

/-! ## Leaf-wise

`ite c 0 100` against `200`: the ite has different numerals on its branches,
so the unsplit form keeps it as an atom with no range, and the interval check
fails. Per leaf the differences are `-200` and `-100`, and neither is a
multiple of `256`. -/

def tIte : Idx 8 := .ite 0 (.num 0) (.num 100)
def t200 : Idx 8 := .num 200

example : intervalCheck (fun _ => none) (lin none8 tIte) (lin none8 t200) = false := by decide
example : (leaves 4 none8 tIte).length = 2 := by decide
example : ∀ x ∈ leaves 4 none8 tIte, ∀ y ∈ leaves 4 none8 t200,
    intervalCheck (fun _ => none) x y = true := by decide

example : neverEqualBy (intervalCheck (fun _ => none)) 4 none8 tIte t200 = true := by decide

theorem leafwise_never : NeverBy (fun _ => none) 4 none8 tIte t200 :=
  neverEqualBy_neverBy _ _ (fun _ _ => intervalCheck_cert _ _ _) 4 _ _ _ (by decide)

/-! ## ALWAYS

A zero difference has no certificate: the leaf-wise decider cannot use an
ALWAYS leaf pair. -/

example : ¬ DiffApart rsAB (lin none8 (.add a (.num 1))) (lin none8 (.add (.num 1) a)) :=
  not_diffApart_of_always _ _ _ (by decide) (by decide)

/-! ## Leaf-wise with conditions

`ite c 0 100` against `ite c 100 0` over one condition `c`: the two terms
differ in every model. The unsplit forms are two unrelated atoms with no
range, and nothing separates them. The leaves `0` and `100` of each side
give two pairs under consistent conditions, `(0, 100)` and `(100, 0)`, and
the interval check proves both. The other two pairs, `(0, 0)` and
`(100, 100)`, take `c` both ways. They are equal, so they have no
certificate: `NeverBy` fails and `NeverByFeasible` holds. -/

/-- With no ranges, two forms with equal constants have no certificate: the
constant difference `Γ` is itself a multiple of `2^w` that every window
holds. -/
theorem no_cert_of_c_eq {n : Nat} (x y : Lin n) (hc : x.c = y.c) :
    ¬ DiffApart (fun _ => none) x y := by
  rintro ⟨K, Γ, g, -, hΓ, -, hnone⟩
  have hΓ0 : BitVec.ofInt n Γ = 0 := by rw [hΓ, hc]; simp
  refine hnone Γ ?_ (dvd_of_ofInt_eq_zero Γ hΓ0) (by simp)
  unfold InWindow diffInterval
  cases diffCoef x y with
  | nil => simp [sumInterval]
  | cons p r => simp [sumInterval]

def tA : Idx 8 := .ite 0 (.num 0) (.num 100)
def tB : Idx 8 := .ite 0 (.num 100) (.num 0)

example : neverEqualBy (intervalCheck (fun _ => none)) 4 none8 tA tB = false := by decide
example : neverEqualByFeasible (intervalCheck (fun _ => none)) 4 none8 tA tB = true := by decide

theorem correlated_never : NeverByFeasible (fun _ => none) 4 none8 tA tB :=
  neverEqualByFeasible_neverByFeasible _ _ (fun _ _ => intervalCheck_cert _ _ _) 4 _ _ _
    (by decide)

/-- Without conditions the infeasible pair `(0, 0)` blocks the split. -/
theorem uncorrelated_not_never : ¬ NeverBy (fun _ => none) 4 none8 tA tB := by
  rintro (h | h)
  · exact no_cert_of_c_eq _ _ (by decide) h
  · exact not_diffApart_of_always _ ⟨[], 0⟩ ⟨[], 0⟩ (by decide) rfl
      (h _ (by decide) _ (by decide))

/-! The C++ unit test `testSplit` (sea-mlir cfe9cc3,
`unittests/DiffDecider/DiffDeciderTest.cpp:287-297`), at 8 bits:
`ite(c, ga + 1, gb + 2) - ite(c, ga, gb)` against `0`. The feasible leaves
are `1` and `2`. The infeasible leaf `ga + 1 - gb` is `0` at `ga = 0`,
`gb = 1`, so no certificate exists for it. -/

def ga : Idx 8 := .atom 0
def gb : Idx 8 := .atom 1
def tSplit : Idx 8 :=
  .sub (.ite 0 (.add ga (.num 1)) (.add gb (.num 2))) (.ite 0 ga gb)

example : neverEqualByFeasible (intervalCheck (fun _ => none)) 16 none8 tSplit (.num 0) = true := by
  decide

theorem split_never : NeverByFeasible (fun _ => none) 16 none8 tSplit (.num 0) :=
  neverEqualByFeasible_neverByFeasible _ _ (fun _ _ => intervalCheck_cert _ _ _) 16 _ _ _
    (by decide)

/-- The infeasible leaf `ga + 1 - gb`. -/
def infeasibleLeaf : Lin 8 := (lin none8 (.add ga (.num 1))).add ((lin none8 gb).scale (-1))

theorem split_not_neverBy : ¬ NeverBy (fun _ => none) 16 none8 tSplit (.num 0) := by
  rintro (h | h)
  · exact no_cert_of_c_eq _ _ (by decide) h
  · -- `wide := 0`: no term here has an operand of another width.
    exact diffApart_sound _ _ _ (h infeasibleLeaf (by decide) (lin none8 (.num 0)) (by decide))
      { atoms := fun i => if i = 0 then 0 else 1, conds := fun _ => true,
        wide := fun _ _ => 0 } (by intro t r h'; cases h') (by decide)

end SeaMTest.DiffInterval
