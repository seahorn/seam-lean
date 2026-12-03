-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Access
import SeaMTest.Pointer.Companion.Load

namespace SeaM.Pointer.CompanionAccessExamples
open KeyedExamples CompanionLoadExamples

def data : CompanionExpr 8 .memory :=
  .memory (.store (.constMem (.bv 0)) (addr 10) (.bv 42))

def loaded : CompanionExpr 8 .ptr := .exactLoad stale zero (.bv 9)
def indexed : CompanionExpr 8 .ptr := .index loaded .nil 1 0 .plain

/-- A stale companion at 7 does not redirect the data access from 9+1 to 7+1. -/
theorem stale_index_read :
    (CompanionExpr.select data indexed).eval scalarEnv cells = 42 ∧
    (CompanionExpr.select data (.index (.read stale zero) .nil 1 0 .plain)).eval scalarEnv cells = 0 := by
  decide

theorem stale_index_read_compiled :
    (CompanionExpr.select data indexed).compile.eval (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 42 := by
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  exact stale_index_read.1

/-- The updated byte is at the actual loaded-and-indexed address. -/
theorem indexed_store_read :
    (CompanionExpr.select (.store data indexed (.bvTerm (.bv 99))) (.pointer (addr 10))).eval
      scalarEnv cells = 99 ∧
    (CompanionExpr.select (.store data indexed (.bvTerm (.bv 99))) (.pointer (addr 8))).eval
      scalarEnv cells = 0 := by decide

/-- Failed-guard substitution also changes the resulting memory, not just a read. -/
theorem stale_store_substitution_invalid :
    (CompanionExpr.select (.store data indexed (.bvTerm (.bv 99))) (.pointer (addr 10))).eval
      scalarEnv cells ≠
    (CompanionExpr.select (.store data (.index (.read stale zero) .nil 1 0 .plain)
      (.bvTerm (.bv 99))) (.pointer (addr 10))).eval scalarEnv cells := by decide

/-- A passing guard carries the candidate metadata through indexing. -/
theorem matching_index_metadata :
    ((CompanionExpr.index (.exactLoad (.var 0) (addr 2) (.bv 2)) .nil 1 0 .plain).eval
      scalarEnv cells).addr = 3 ∧
    ((CompanionExpr.index (.exactLoad (.var 0) (addr 2) (.bv 2)) .nil 1 0 .plain).eval
      scalarEnv cells).metadata = some 2 := by decide

/-- The same two one-byte addresses overlap, irrespective of metadata. -/
theorem indexed_unit_overlap :
    (CompanionExpr.unitOverlap indexed (.pointer (addr 10))).eval scalarEnv cells = true := by decide

/-- A nontrivial query checks the extended compiler in both model directions. -/
def storeQuery : CompanionExpr 8 .bool :=
  .eq (.select (.store data indexed (.bvTerm (.bv 99))) (.pointer (addr 10))) (.bvTerm (.bv 99))

theorem store_query_compiled :
    storeQuery.compile.eval (eraseEnv scalarEnv) (eraseKeyedEnv cells) = true := by
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

theorem store_query_satisfiable :
    (∃ ρ κ, storeQuery.eval ρ κ = true) ∧ (∃ σ κ, storeQuery.compile.eval σ κ = true) := by
  have h : ∃ ρ κ, storeQuery.eval ρ κ = true := ⟨scalarEnv, cells, by decide⟩
  exact ⟨h, storeQuery.sat_iff.mp h⟩

end SeaM.Pointer.CompanionAccessExamples
