-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Rewrite
import SeaM.MemOps.Bounds

namespace SeaM.MemOpsExamples

def numbered : Memory 8 := fun a => a

theorem wrapping_set : rangeSet numbered 254 4 99 0 = 99 := by decide

theorem range_endpoint_skipped : rangeSet numbered 254 4 99 2 = 2 := by decide

theorem zero_is_not_full_circle : rangeSet numbered 254 0 99 254 = 254 := by decide

theorem wrapping_copy : rangeCopy numbered numbered 254 10 4 0 = 12 := by decide

/-- Overlapping copy reads original byte 1, not byte 0 written at destination 1. -/
theorem overlap_snapshot : rangeCopy numbered numbered 1 0 3 2 = 1 := by decide

theorem sequential_copy_differs :
    storeByte (storeByte numbered 1 (numbered 0)) 2
      ((storeByte numbered 1 (numbered 0)) 1) 2 ≠
      rangeCopy numbered numbered 1 0 3 2 := by decide

theorem explicit_source_snapshot :
    rangeCopy (rangeSet numbered 0 4 99) numbered 1 0 3 2 = 1 := by decide

theorem shared_havoc (m h : Memory 8) :
    rangeHavoc m h 254 4 0 = rangeHavoc m h 0 1 0 := by
  rw [rangeHavoc_hit m h 254 4 0 (by decide), rangeHavoc_hit m h 0 1 0 (by decide)]

def mem : RangeExpr 8 .memory := .core (.var .memory 0)
def addr (x : BitVec 8) : RangeExpr 8 (.bv 8) := .core (.bv x)

/-- Destination, length, and final observation index all depend on memory. -/
def dependentObservation : RangeExpr 8 (.bv 8) :=
  let d := RangeExpr.select mem (addr 0)
  let l := RangeExpr.select mem (addr 1)
  let updated := RangeExpr.mset mem d l (addr 99)
  RangeExpr.select updated (RangeExpr.select updated (addr 2))

theorem dependent_compiler (ρ : Env 8) :
    dependentObservation.lower.eval ρ = dependentObservation.eval ρ :=
  dependentObservation.lower_correct ρ

theorem read_copy_compiled (md ms : RangeExpr 8 .memory)
    (d s l a : RangeExpr 8 (.bv 8)) (ρ : Env 8) :
    (RangeExpr.select (.mcopy md ms d s l) a).lower.eval ρ =
    (RangeExpr.ite (.guard d l a) (.select ms (.add s (.sub a d))) (.select md a)).lower.eval ρ := by
  exact RangeExpr.compiled_equivalence _ _ _ _ rfl rfl ρ
    (RangeExpr.read_mcopy md ms d s l a ρ)

theorem memory_root_refused :
    (RangeExpr.mset mem (addr 0) (addr 3) (addr 99)).compileObservation = none := rfl

/-- An earlier production boundary refused this residual constant-array read
(fixed before sea-mlir 0870370); Lean compiles it by the defining
constant-array equation. -/
def constOverRange : RangeExpr 8 (.bv 8) :=
  let x := RangeExpr.select (.mset mem (addr 0) (addr 4) (addr 99)) (addr 2)
  .select (.constMem x) (addr 8)

theorem const_over_range_compiles (ρ : Env 8) :
    constOverRange.lower.eval ρ = constOverRange.eval ρ :=
  constOverRange.lower_correct ρ

theorem const_over_range_value (ρ : Env 8) : constOverRange.eval ρ = 99 := by
  change rangeSet (mem.eval ρ) (0 : Address 8) 4 99 2 = 99
  exact rangeSet_hit _ _ _ _ _ (by decide)

/-- A start in one object is insufficient if the range reaches another. -/
theorem start_only_does_not_justify_skip :
    let A : Obj 3 := ⟨0, 4⟩
    let B : Obj 3 := ⟨4, 4⟩
    A.contains 2 ∧ B.contains 4 ∧ inRange (2#3) (4#3) (4#3) ∧
      ¬ prodRangeLeaf A 2 4 := by
  simp only [Obj.contains, distance, inRange, prodRangeLeaf]
  decide

end SeaM.MemOpsExamples
