-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Wide

/-! # The undecided read of a memory operation

C++ `Rules::rowMemOp` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:5971-6039`)
rewrites a read `select(T, idx)` of an mset, mcopy or mhavoc term `T` with
destination `d` and length `len`. When `decideIn` decides neither In nor Out,
the rule (`row.mset`, `row.mcopy`, `row.mhavoc`) returns
`ite(in, hit, select(M, idx))`, with `M` the memory below `T`. Two parts of
this term differ from the defining read equation `RangeAction.byte_unknown_sound`:

* The offset `k`. `decideIn` (`:5859-5902`) returns the numeral `k` when every
  leaf pair has the same exact difference: `mem.in-exact`, `mem.in-layout`
  (the placed numerals) or `arm.range` with equal bounds (`:5849-5850`).
  Otherwise `k` is `PTR_DIFF(idx, d)` (`:5986-5987`). The hit uses `k`:
  `select(Ms, s + k)` for mcopy (`copySource`, `:1089-1091`), `v` for mset
  and `select(H, idx)` for mhavoc (`include/sea/Expr/MemOps.hh:167-174`).
* The in-test. It is `k <u len` (`memOpIn`, `MemOps.hh:93`). When `idx` or `d`
  is an ite and `buildIn` (`:5916-5948`) resolves a leaf pair, it is the tree
  of in-tests over the leaf pairs instead (`mem.in-push`, `:6013-6034`).

`RangeAction.byte_unknown_at_sound` states that the result equals the read
when `k` evaluates to `idx - d` and the in-test evaluates to the membership.
`guard_at_eval` gives the membership for `k <u len`, and `InTree.eval_eq`
gives it for the tree.

That `k` evaluates to `idx - d` is a fact of the model: `Pointer.diff_exact`,
`Pointer.diff_layout` under the placement equations, and
`Pointer.diff_arm_range_exact` for equal ARM bounds. On an undecided read the
C++ records no premise for `k`. The placement equations are facts of the VC,
stated at the solver boundary, not program premises (`SeaMRules.hh:303-313`), so the missing
record only lowers the `premise.layout` counter. -/
namespace SeaM
namespace RangeAction
open RangeExpr

/-- The hit byte of the C++ undecided read, with the offset `k` in place of
`a - d`: the source read `select(Ms, s + k)` for mcopy, `v` for mset and
`select(H, a)` for mhavoc. -/
def hitByteAt {n : Nat} (op : RangeAction n) (a k : RangeExpr n (.bv n)) :
    RangeExpr n (.bv 8) :=
  match op with
  | .set v => v
  | .copy ms s => .select ms (.add s k)
  | .havoc H => .select H a

/-- `row.mset`, `row.mcopy`, `row.mhavoc`: the undecided read
`ite(c, hitByteAt a k, select(m, a))` equals the read of the memory operation
when `k` evaluates to `a - d` and the in-test `c` evaluates to the membership
of `a` in `[d, d + len)`. -/
theorem byte_unknown_at_sound {n : Nat} (op : RangeAction n)
    (m : RangeExpr n .memory) (d len a k : RangeExpr n (.bv n)) (c : RangeExpr n .bool)
    (ρ : Env n) (hk : k.eval ρ = a.eval ρ - d.eval ρ)
    (hc : c.eval ρ = decide (inRange (d.eval ρ) (len.eval ρ) (a.eval ρ))) :
    (select (op.apply m d len) a).eval ρ =
      (ite c (op.hitByteAt a k) (select m a)).eval ρ := by
  rw [byte_unknown_sound]
  cases op <;> simp only [eval, eval_guard, hc, hitByte, hitByteAt, hk] <;> rfl

end RangeAction

namespace RangeExpr

/-- The in-test `k <u len` (`memOpIn`) is the membership of `a` in
`[d, d + len)` when `k` evaluates to `a - d`. -/
theorem guard_at_eval {n : Nat} (d len a k : RangeExpr n (.bv n)) (ρ : Env n)
    (hk : k.eval ρ = a.eval ρ - d.eval ρ) :
    (ult k len).eval ρ = decide (inRange (d.eval ρ) (len.eval ρ) (a.eval ρ)) := by
  simp only [eval, hk, inRange, distance]
  rfl

/-- The tree of in-tests that C++ `buildIn` (sea-mlir cfe9cc3,
`include/sea/Expr/SeaMRules.hh:5916-5948`) builds for a read at `l` of a
range at `r` of length `len`, at the environment `ρ`. Two ites with the same
condition pair branch by branch (`both`); an ite on one side splits that side
(`left`, `right`). A leaf pair is resolved to a constant (`decided`) or kept
as its own in-test `(j - d) <u len` (`undecided`). A branch constrains its
subtree only on the path that selects it, so a leaf decision is needed only
on its own path. -/
inductive InTree {n : Nat} (len : RangeExpr n (.bv n)) (ρ : Env n) :
    RangeExpr n (.bv n) → RangeExpr n (.bv n) → RangeExpr n .bool → Prop
  | both (c : RangeExpr n .bool) (lt le rt re : RangeExpr n (.bv n))
      (t e : RangeExpr n .bool)
      (ht : c.eval ρ = true → InTree len ρ lt rt t)
      (he : c.eval ρ = false → InTree len ρ le re e) :
      InTree len ρ (.ite c lt le) (.ite c rt re) (.ite c t e)
  | left (c : RangeExpr n .bool) (lt le r : RangeExpr n (.bv n))
      (t e : RangeExpr n .bool)
      (ht : c.eval ρ = true → InTree len ρ lt r t)
      (he : c.eval ρ = false → InTree len ρ le r e) :
      InTree len ρ (.ite c lt le) r (.ite c t e)
  | right (c : RangeExpr n .bool) (l rt re : RangeExpr n (.bv n))
      (t e : RangeExpr n .bool)
      (ht : c.eval ρ = true → InTree len ρ l rt t)
      (he : c.eval ρ = false → InTree len ρ l re e) :
      InTree len ρ l (.ite c rt re) (.ite c t e)
  | decided (j d : RangeExpr n (.bv n)) (b : Bool)
      (h : b = decide (inRange (d.eval ρ) (len.eval ρ) (j.eval ρ))) :
      InTree len ρ j d (.core (.bool b))
  | undecided (j d : RangeExpr n (.bv n)) :
      InTree len ρ j d (.ult (.sub j d) len)

/-- `mem.in-push`: the tree of in-tests evaluates to the membership of the
whole read `l` in the whole range `[r, r + len)`. Each resolved leaf must hold
on its path; the decisions of `decideInPair` (`circular_in`, `circular_out`,
`range_out_of_ASep`, `range_out_of_ANull`, `range_out_of_ANull_read`) give it. -/
theorem InTree.eval_eq {n : Nat} {len : RangeExpr n (.bv n)} {ρ : Env n}
    {l r : RangeExpr n (.bv n)} {t : RangeExpr n .bool} (h : InTree len ρ l r t) :
    t.eval ρ = decide (inRange (r.eval ρ) (len.eval ρ) (l.eval ρ)) := by
  induction h with
  | both c lt le rt re t e _ _ iht ihe =>
    cases hc : c.eval ρ
    · simp only [eval, hc, ihe hc]; rfl
    · simp only [eval, hc, iht hc]; rfl
  | left c lt le r t e _ _ iht ihe =>
    cases hc : c.eval ρ
    · simp only [eval, hc, ihe hc]; rfl
    · simp only [eval, hc, iht hc]; rfl
  | right c l rt re t e _ _ iht ihe =>
    cases hc : c.eval ρ
    · simp only [eval, hc, ihe hc]; rfl
    · simp only [eval, hc, iht hc]; rfl
  | decided j d b h => exact h
  | undecided j d => rfl

end RangeExpr
end SeaM
