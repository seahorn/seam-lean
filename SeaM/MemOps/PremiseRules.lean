-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremiseUses
import SeaM.MemOps.Wide

/-! # Reads over memory operations under A-SEP and A-NULL

`row.mset-skip`, `row.mcopy-skip`, `row.mhavoc-skip` (sea-mlir cfe9cc3,
`include/sea/Expr/SeaMRules.hh:5971-5993`, decided by `decideInPair`,
:5779-5852): the read is outside the written range `[d, d + len)` because the
range is written through `d`'s provenance and the read is through another one
(`cmp.diff-base`, `arm.skip`: A-SEP), or because one of them is through an
object of size `0` (`cmp.size0-vacuous`: A-NULL). The range write is covered
with width `len.toNat` (the C++ comment: "whatever n is"; at `len = 0` it
writes nothing and the read is outside anyway). -/
namespace SeaM.RangeAction
open SeaM.Premises

/-- A-SEP: a byte read covered through `pr` is outside a range written through
`pd ≠ pr`. -/
theorem not_inRange_sep {n : Nat} {S : AccessSet n} (hsep : ASep S) {pd pr : Nat}
    (hpq : pd ≠ pr) {d len a : Address n}
    (hd : Covered S pd (some .write) d len.toNat) (ha : Covered S pr none a 1) :
    ¬ inRange d len a := by
  intro hin
  exact hsep.disjoint_spans hd ha hpq a ⟨distance d a, hin, (offset_distance d a).symm⟩
    (span_start a (by decide))

/-- `row.<op>-skip` with `cmp.diff-base` or `arm.skip` under A-SEP. -/
theorem byte_skip_sep {n : Nat} (op : RangeAction n) (m : RangeExpr n .memory)
    (d len a : RangeExpr n (.bv n)) (ρ : Env n) (S : AccessSet n) (pd pr : Nat)
    (hpq : pd ≠ pr) (hsep : ASep S)
    (hd : Covered S pd (some .write) (d.eval ρ) (len.eval ρ).toNat)
    (ha : Covered S pr none (a.eval ρ) 1) :
    (RangeExpr.select (op.apply m d len) a).eval ρ = (RangeExpr.select m a).eval ρ :=
  op.byte_skip_sound m d len a ρ (not_inRange_sep hsep hpq hd ha)

/-- `row.<op>-skip` with `cmp.size0-vacuous` under A-NULL, written range side:
a range through a provenance of size `0` is empty. -/
theorem byte_skip_null_range {n : Nat} (op : RangeAction n) (m : RangeExpr n .memory)
    (d len a : RangeExpr n (.bv n)) (ρ : Env n) (R : Registry n) (S : AccessSet n)
    (pd : Nat) (hz : (R pd).size = 0) (hn : ANull R S)
    (hd : Covered S pd (some .write) (d.eval ρ) (len.eval ρ).toNat) :
    (RangeExpr.select (op.apply m d len) a).eval ρ = (RangeExpr.select m a).eval ρ := by
  apply op.byte_skip_sound m d len a ρ
  have := hn.covered_width_zero hd hz
  unfold inRange
  omega

/-- `row.<op>-skip` with `cmp.size0-vacuous` under A-NULL, read side: a read
through a provenance of size `0` is not executed (vacuous). -/
theorem byte_skip_null_read {n : Nat} (op : RangeAction n) (m : RangeExpr n .memory)
    (d len a : RangeExpr n (.bv n)) (ρ : Env n) (R : Registry n) (S : AccessSet n)
    (pr : Nat) (hz : (R pr).size = 0) (hn : ANull R S)
    (ha : Covered S pr none (a.eval ρ) 1) :
    (RangeExpr.select (op.apply m d len) a).eval ρ = (RangeExpr.select m a).eval ρ :=
  (hn.not_covered ha hz (by decide)).elim

/-- The wide read form (`wide.memop-skip`, per leaf pair) under A-SEP: the
whole read span is covered through `pr`. -/
theorem skip_sep {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) (ρ : Env n) (S : AccessSet n) (pd pr : Nat)
    (hpq : pd ≠ pr) (hsep : ASep S)
    (hd : Covered S pd (some .write) (d.eval ρ) (len.eval ρ).toNat)
    (hq : Covered S pr none (q.address.eval ρ) q.width.bytes) :
    (op.before q d len).eval ρ = q.term.eval ρ := by
  apply op.skip_sound q d len ρ
  intro k hk hin
  exact hsep.disjoint_spans hd hq hpq _
    ⟨distance (d.eval ρ) _, hin, (offset_distance _ _).symm⟩ ⟨k, hk, rfl⟩

end SeaM.RangeAction
