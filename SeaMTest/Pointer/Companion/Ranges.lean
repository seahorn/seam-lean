-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Ranges
import SeaMTest.Pointer.Companion.Wide

namespace SeaM.Pointer.CompanionRangeExamples
open KeyedExamples CompanionLoadExamples CompanionAccessExamples CompanionWideExamples

def source : CompanionExpr 8 .memory := .store data (.pointer (addr 11)) (.bvTerm (.bv 17))
def dest : CompanionExpr 8 .ptr := .exactLoad stale zero (.bv 11)
def copied : CompanionExpr 8 .memory := .mcopy source source dest indexed (.bvTerm (.bv 2))

/-- Overlapping copy reads the old source: the second byte is 17, not 42. -/
theorem copy_snapshot :
    (CompanionExpr.select copied (.pointer (addr 11))).eval scalarEnv cells = 42 ∧
    (CompanionExpr.select copied (.pointer (addr 12))).eval scalarEnv cells = 17 := by decide

def wrongSource : CompanionExpr 8 .memory := .store source dest (.bvTerm (.bv 42))
def wrongCopy : CompanionExpr 8 .memory := .mcopy source wrongSource dest indexed (.bvTerm (.bv 2))

theorem updated_source_changes_copy :
    (CompanionExpr.select wrongCopy (.pointer (addr 12))).eval scalarEnv cells ≠
      (CompanionExpr.select copied (.pointer (addr 12))).eval scalarEnv cells := by decide

theorem copy_compiled :
    (CompanionExpr.wselect two copied dest 1).compile.eval (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 0x112a := by
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

def wrappedSet : CompanionExpr 8 .memory :=
  .mset source wrapPointer (.bvTerm (.bv 2)) (.bvTerm (.bv 99))

theorem set_wraparound :
    (CompanionExpr.select wrappedSet (.pointer (addr 255))).eval scalarEnv cells = 99 ∧
    (CompanionExpr.select wrappedSet (.pointer (addr 0))).eval scalarEnv cells = 99 ∧
    (CompanionExpr.select wrappedSet (.pointer (addr 1))).eval scalarEnv cells = 0 := by decide

/-- Zero is the empty range, not a whole-circle width. -/
theorem zero_length :
    (CompanionExpr.select (.mset source indexed (.bvTerm (.bv 0)) (.bvTerm (.bv 99))) indexed).eval scalarEnv cells = 42 ∧
    (CompanionExpr.select (.mcopy source data indexed dest (.bvTerm (.bv 0))) dest).eval scalarEnv cells = 17 ∧
    (CompanionExpr.select (.mhavoc source data dest (.bvTerm (.bv 0))) dest).eval scalarEnv cells = 17 := by decide

def havocMemory : CompanionExpr 8 .memory :=
  .store (.store (.memory (.constMem (.bv 0))) indexed (.bvTerm (.bv 77)))
    (.pointer (addr 11)) (.bvTerm (.bv 88))
def havoced : CompanionExpr 8 .memory := .mhavoc source havocMemory indexed (.bvTerm (.bv 2))

theorem shared_havoc :
    (CompanionExpr.select havoced indexed).eval scalarEnv cells = 77 ∧
    (CompanionExpr.select havoced (.pointer (addr 11))).eval scalarEnv cells = 88 ∧
    (CompanionExpr.select havoced indexed).eval scalarEnv cells =
      (CompanionExpr.select havocMemory indexed).eval scalarEnv cells := by decide

theorem havoc_compiled :
    (CompanionExpr.wselect two havoced indexed 1).compile.eval (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 0x584d := by
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

def rangeQuery : CompanionExpr 8 .bool :=
  .eq (.wselect two copied dest 1) (.bvTerm (.bv 0x112a))

theorem range_query_backward : ∃ ρ κ, rangeQuery.eval ρ κ = true := by
  apply rangeQuery.sat_iff.mpr
  refine ⟨eraseEnv scalarEnv, eraseKeyedEnv cells, ?_⟩
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

/-- The function type alone does not enforce dependence only on address value. -/
def spelling : Target 8 (.bv 8) → CompanionTarget 8 (.bv 8)
  | .bv v => .scalar (.bv v)
  | _ => .scalar (.bv 0)

theorem spelling_not_substitutive (σ : Env 8) (κ : KeyedTargetEnv 8) :
    ¬ CompanionTarget.Substitutive spelling σ κ := by
  intro h
  have h1 : (0 : BitVec 8) = 1 := h (.add (.bv 1) (.bv 0))
  exact absurd h1 (by decide)

end SeaM.Pointer.CompanionRangeExamples
