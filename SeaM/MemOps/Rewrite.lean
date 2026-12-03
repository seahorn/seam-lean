-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Syntax

namespace SeaM
namespace RangeExpr

def guard {n : Nat} (dst len a : RangeExpr n (.bv n)) : RangeExpr n .bool :=
  .ult (.sub a dst) len

theorem eval_guard {n : Nat} (dst len a : RangeExpr n (.bv n)) (ρ : Env n) :
    (guard dst len a).eval ρ = decide (inRange (dst.eval ρ) (len.eval ρ) (a.eval ρ)) := rfl

theorem read_mset {n : Nat} (m : RangeExpr n .memory) (d l a : RangeExpr n (.bv n))
    (v : RangeExpr n (.bv 8)) (ρ : Env n) :
    (select (mset m d l v) a).eval ρ =
      (ite (guard d l a) v (select m a)).eval ρ := by
  change rangeSet (m.eval ρ) (d.eval ρ) (l.eval ρ) (v.eval ρ) (a.eval ρ) =
    (if decide (inRange (d.eval ρ) (l.eval ρ) (a.eval ρ)) then v.eval ρ else m.eval ρ (a.eval ρ))
  simp only [rangeSet, decide_eq_true_eq]

theorem read_mcopy {n : Nat} (md ms : RangeExpr n .memory)
    (d s l a : RangeExpr n (.bv n)) (ρ : Env n) :
    (select (mcopy md ms d s l) a).eval ρ =
      (ite (guard d l a) (select ms (add s (sub a d))) (select md a)).eval ρ := by
  change rangeCopy (md.eval ρ) (ms.eval ρ) (d.eval ρ) (s.eval ρ) (l.eval ρ) (a.eval ρ) =
    (if decide (inRange (d.eval ρ) (l.eval ρ) (a.eval ρ)) then
      ms.eval ρ (s.eval ρ + (a.eval ρ - d.eval ρ)) else md.eval ρ (a.eval ρ))
  simp only [rangeCopy, decide_eq_true_eq]

theorem read_mhavoc {n : Nat} (m h : RangeExpr n .memory)
    (d l a : RangeExpr n (.bv n)) (ρ : Env n) :
    (select (mhavoc m h d l) a).eval ρ =
      (ite (guard d l a) (select h a) (select m a)).eval ρ := by
  change rangeHavoc (m.eval ρ) (h.eval ρ) (d.eval ρ) (l.eval ρ) (a.eval ρ) =
    (if decide (inRange (d.eval ρ) (l.eval ρ) (a.eval ρ)) then h.eval ρ (a.eval ρ) else m.eval ρ (a.eval ρ))
  simp only [rangeHavoc, decide_eq_true_eq]

/-- A conditional equality of source observations transfers to serialized
scalar targets. No range-memory target or equality is introduced. -/
theorem compiled_equivalence {n : Nat} {s : Ty} (a b : RangeExpr n s)
    (ta tb : Target n s) (ha : a.compileObservation = some ta)
    (hb : b.compileObservation = some tb) (ρ : Env n)
    (h : a.eval ρ = b.eval ρ) : ta.eval ρ = tb.eval ρ := by
  rw [compileObservation_correct a ta ha ρ, compileObservation_correct b tb hb ρ, h]

/-- Congruence for observations with both a rewritten memory and a rewritten
index; indices may themselves depend on memory reads. -/
theorem select_congr {n : Nat} (m m' : RangeExpr n .memory)
    (a a' : RangeExpr n (.bv n)) (ρ : Env n)
    (hm : m.eval ρ = m'.eval ρ) (ha : a.eval ρ = a'.eval ρ) :
    (select m a).eval ρ = (select m' a').eval ρ := by simp only [eval, hm, ha]

end RangeExpr
end SeaM
