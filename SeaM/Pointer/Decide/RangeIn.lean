-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Intervals
import SeaM.MemOps.Basic

/-! # Membership decisions of a read against a memop range

C++ `Rules::decideInPair` (sea-mlir cfe9cc3,
`include/sea/Expr/SeaMRules.hh:5757-5851`) decides `in(j, d, n)`, the circular
membership `(j - d) mod 2^w < n`, in two steps.

1. `offsetDiff` (`SeaMRules.hh:5709-5752`) bounds the integer representative
   `k` of `j - d`: exactly (`mem.in-exact`: equal terms, numerals,
   cancellation), by the placed numerals (`mem.in-layout`, records
   `PremLayout`), or by ARM intervals over one base (`arm.range`, no premise).
2. `circularIn` / `smallarith::circular` (`include/sea/Expr/SmallArith.hh:93-139`)
   tests the arc of residues of `[lo, hi]` against the range of `n`.

This file states both steps. `circular` is the GMP reference definition
(`ref::circular`); the fast path of the header computes the same value on the
`int64` domain (the two extra guards `n0 > 0` and `n1 <= 0` only restate
`h < nlo` and `l >= nhi` for a residue `h, l >= 0`). The facts that the
syntactic matchers establish (the address equations, the ARM interval claim)
are hypotheses: they are the obligations of each label. -/
namespace SeaM.Pointer

/-- `ref::circular` (`SmallArith.hh:102-118`): `1` when every residue of
`[lo, hi]` is below `nlo`, `2` when every residue is at least `nhi`, `-1` when
the arc wraps or is empty, `0` otherwise. -/
def circular (lo hi nlo nhi : Int) (w : Nat) : Int :=
  let span := hi - lo
  if span < 0 ∨ span ≥ 2 ^ w then -1
  else
    let l := lo % 2 ^ w
    let h := l + span
    if h ≥ 2 ^ w then -1
    else if h < nlo then 1
    else if l ≥ nhi then 2
    else 0

private theorem pow2_pos (w : Nat) : (0 : Int) < 2 ^ w := by
  have := Nat.two_pow_pos w
  have h : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  omega

/-- The residue of `k` lies on the arc `[lo % 2^w, lo % 2^w + (hi - lo)]` when
the arc does not wrap. -/
private theorem residue_on_arc {w : Nat} {lo hi k : Int} (hk : lo ≤ k ∧ k ≤ hi)
    (hwrap : lo % 2 ^ w + (hi - lo) < 2 ^ w) :
    lo % 2 ^ w ≤ k % 2 ^ w ∧ k % 2 ^ w ≤ lo % 2 ^ w + (hi - lo) := by
  have hp : (0 : Int) < 2 ^ w := pow2_pos w
  have hl0 := Int.emod_nonneg lo (by omega : (2 : Int) ^ w ≠ 0)
  have hk0 := Int.emod_nonneg k (by omega : (2 : Int) ^ w ≠ 0)
  have hlt := Int.emod_lt_of_pos k hp
  have hdl := Int.mul_ediv_add_emod lo (2 ^ w)
  -- k = lo + t with 0 ≤ t ≤ hi - lo, and lo % 2^w + t < 2^w, so k % 2^w = lo % 2^w + t
  have ht : k % 2 ^ w = lo % 2 ^ w + (k - lo) := by
    have : k = (lo % 2 ^ w + (k - lo)) + 2 ^ w * (lo / 2 ^ w) := by omega
    have e : k % 2 ^ w = (lo % 2 ^ w + (k - lo) + 2 ^ w * (lo / 2 ^ w)) % 2 ^ w :=
      congrArg (· % 2 ^ w) this
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- The unsigned value of `BitVec.ofInt w k` is `k % 2^w`. -/
private theorem toNat_ofInt_eq {w : Nat} (k : Int) :
    ((BitVec.ofInt w k).toNat : Int) = k % 2 ^ w := by
  rw [BitVec.toNat_ofInt]
  have hp : (0 : Int) < 2 ^ w := pow2_pos w
  have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  rw [h2, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

private theorem ofInt_sub' {w : Nat} (a b : Int) :
    BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- `circular = 1`: the read is in the range (`Range::In`). -/
theorem circular_in {w : Nat} {lo hi nlo nhi k : Int} (d a len : Address w)
    (hdiff : a - d = BitVec.ofInt w k) (hk : lo ≤ k ∧ k ≤ hi)
    (hlen : nlo ≤ (len.toNat : Int) ∧ (len.toNat : Int) ≤ nhi)
    (hc : circular lo hi nlo nhi w = 1) : inRange d len a := by
  unfold circular at hc
  simp only at hc
  repeat' split at hc
  all_goals try omega
  have harc := residue_on_arc (w := w) hk (by omega)
  have := toNat_ofInt_eq (w := w) k
  simp only [inRange, distance, hdiff]
  omega

/-- `circular = 2`: the read is out of the range (`Range::Out`). -/
theorem circular_out {w : Nat} {lo hi nlo nhi k : Int} (d a len : Address w)
    (hdiff : a - d = BitVec.ofInt w k) (hk : lo ≤ k ∧ k ≤ hi)
    (hlen : nlo ≤ (len.toNat : Int) ∧ (len.toNat : Int) ≤ nhi)
    (hc : circular lo hi nlo nhi w = 2) : ¬ inRange d len a := by
  unfold circular at hc
  simp only at hc
  repeat' split at hc
  all_goals try omega
  have harc := residue_on_arc (w := w) hk (by omega)
  have := toNat_ofInt_eq (w := w) k
  simp only [inRange, distance, hdiff]
  omega

/-- A span read `[a, a + span)` (`decideInPair`'s `span`): byte `t < span` is at
offset `k + t`, inside `[lo, hi + span - 1]`. -/
theorem span_byte_diff {w : Nat} {lo hi k : Int} (d a : Address w) (t : Nat)
    (span : Nat) (ht : t < span) (hdiff : a - d = BitVec.ofInt w k)
    (hk : lo ≤ k ∧ k ≤ hi) :
    (a + BitVec.ofNat w t) - d = BitVec.ofInt w (k + t) ∧
      lo ≤ k + t ∧ k + t ≤ hi + (span - 1 : Nat) := by
  refine ⟨?_, by omega, by omega⟩
  have : a + BitVec.ofNat w t - d = (a - d) + BitVec.ofNat w t := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  rw [this, hdiff, BitVec.ofInt_add, BitVec.ofInt_natCast]

/-- `mem.in-exact` (`offsetDiff`, `SeaMRules.hh:5712-5730`) and the exact
difference `cancelDiff` gives: `j - d` is the numeral `k`. -/
theorem diff_exact {w : Nat} (j d : Address w) (k : Int)
    (h : j - d = BitVec.ofInt w k) : j - d = BitVec.ofInt w k ∧ k ≤ k ∧ k ≤ k :=
  ⟨h, Int.le_refl _, Int.le_refl _⟩

/-- `mem.in-layout` and `cmp.layout` (`layoutDiff`, `SeaMRules.hh:5686-5707`):
under the layout equations `obj.a = na`, `obj.b = nb` and numeral offsets, the
difference is the integer `(na + oa) - (nb + ob)` modulo `2^w`. The C++ reads
`na`, `nb` unsigned and `oa`, `ob` as their residues; any representatives
give the same residue. -/
theorem diff_layout {w : Nat} (na nb oa ob : Int) :
    (BitVec.ofInt w na + BitVec.ofInt w oa) - (BitVec.ofInt w nb + BitVec.ofInt w ob) =
      BitVec.ofInt w (na + oa - nb - ob) := by
  rw [ofInt_sub', ofInt_sub', BitVec.ofInt_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- `arm.range` (`offsetDiff`, `SeaMRules.hh:5738-5751`): ARM's claim for an
entry `(b, [l, h])` of a term `t` (`include/sea/Expr/AddrRangeMap.hh:24-27`) is
`t = b + o (mod 2^w)` for an integer `o` in `[l, h]`. Two terms with one entry
each over the same base (or both absolute: `b = 0`) differ by an integer in
`[lj - hd, hj - ld]`. No premise: the base cancels modulo `2^w`. -/
theorem diff_arm_range {w : Nat} (b j d : Address w) (oj od lj hj ld hd : Int)
    (hj' : j = b + BitVec.ofInt w oj) (hd' : d = b + BitVec.ofInt w od)
    (hoj : lj ≤ oj ∧ oj ≤ hj) (hod : ld ≤ od ∧ od ≤ hd) :
    j - d = BitVec.ofInt w (oj - od) ∧ lj - hd ≤ oj - od ∧ oj - od ≤ hj - ld := by
  refine ⟨?_, by omega, by omega⟩
  rw [hj', hd', address_add_sub_cancel, ofInt_sub']

/-- `arm.range` with equal bounds (`decideInPair`, `SeaMRules.hh:5849-5850`):
when `lj - hd = hj - ld`, the difference is that integer, which the C++ returns
as the numeral `k` of `decideIn`. No premise. -/
theorem diff_arm_range_exact {w : Nat} (b j d : Address w) (oj od lj hj ld hd : Int)
    (hj' : j = b + BitVec.ofInt w oj) (hd' : d = b + BitVec.ofInt w od)
    (hoj : lj ≤ oj ∧ oj ≤ hj) (hod : ld ≤ od ∧ od ≤ hd) (hexact : lj - hd = hj - ld) :
    j - d = BitVec.ofInt w (lj - hd) := by
  obtain ⟨h, hlo, hhi⟩ := diff_arm_range b j d oj od lj hj ld hd hj' hd' hoj hod
  rw [h]
  congr 1
  omega

/-- **The numeral of an exact difference** (`decideInPair`,
`SeaMRules.hh:5849-5850`). When `offsetDiff` bounds the difference `j - d` by a
single integer `lo` (`lo = hi`), the C++ stores `kv = modPow2(lo, w)`, the floor
remainder of `lo` by `2^w`. That numeral is `j - d` modulo `2^w`. The copy hit
of `rowWideMemOp` (`SeaMRules.hh:2848`) reads the source at `s + kv` for this
reason (`Term.memop_leaf_copy_hit_numeral`). Every route of `offsetDiff`
supplies `hdiff` and `hk`: `offsetDiffExact_sound` (`mem.in-exact`),
`diff_layout` (`mem.in-layout`) and `Arm.arm_range_diff` (`arm.range`). -/
theorem diff_point_numeral {w : Nat} (j d : Address w) {k lo : Int}
    (hdiff : j - d = BitVec.ofInt w k) (hk : lo ≤ k ∧ k ≤ lo) :
    j - d = BitVec.ofNat w (lo % 2 ^ w).toNat := by
  obtain rfl : k = lo := by omega
  rw [hdiff]
  apply BitVec.eq_of_toNat_eq
  have hp : (0 : Int) < 2 ^ w := pow2_pos w
  have h0 := Int.emod_nonneg k (by omega : (2 : Int) ^ w ≠ 0)
  have h1 := Int.emod_lt_of_pos k hp
  have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, h2]
  rw [Nat.mod_eq_of_lt (by omega)]

end SeaM.Pointer
