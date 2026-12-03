-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Wide
import SeaMTest.Pointer.Companion.Access

namespace SeaM.Pointer.CompanionWideExamples
open KeyedExamples CompanionLoadExamples CompanionAccessExamples

def two : Width 8 := ⟨2, by decide, by decide⟩
def word : CompanionExpr 8 (.bv 16) := .bvTerm (.bv 0x1234)
def updated : CompanionExpr 8 .memory := .wstore two data indexed word 1

/-- The stale candidate cannot redirect either byte of the write. -/
theorem stale_wide_store :
    (CompanionExpr.wselect two updated (.pointer (addr 10)) 1).eval scalarEnv cells = 0x1234 ∧
    (CompanionExpr.wselect two updated (.pointer (addr 8)) 1).eval scalarEnv cells = 0 := by decide

/-- Byte reassembly and the wide read agree at this loaded address. -/
def splitRead : CompanionExpr 8 (.bv 16) :=
  .concat (.select updated (.index indexed .nil 0 1 .plain)) (.select updated indexed)

theorem split_read :
    splitRead.eval scalarEnv cells = (CompanionExpr.wselect two updated indexed 1).eval scalarEnv cells := by
  rfl

/-- Extracts and concat can feed fromBits; this observes the reconstructed address. -/
def reconstructed : CompanionExpr 8 .ptr :=
  .fromBits (.concat (.extract 4 4 (.select updated indexed)) (.extract 0 4 (.select updated indexed)))

theorem reconstruct_byte :
    (reconstructed.eval scalarEnv cells).addr = 0x34 := by decide

def wrapPointer : CompanionExpr 8 .ptr := .exactLoad stale zero (.bv 255)
def wrapped : CompanionExpr 8 .memory := .wstore two data wrapPointer word 1

theorem wraparound_bytes :
    (CompanionExpr.select wrapped (.pointer (addr 255))).eval scalarEnv cells = 0x34 ∧
    (CompanionExpr.select wrapped (.pointer (addr 0))).eval scalarEnv cells = 0x12 := by decide

theorem wrapped_compiled :
    (CompanionExpr.wselect two wrapped wrapPointer 1).compile.eval
      (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 0x1234 := by
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

def wideQuery : CompanionExpr 8 .bool := .eq (.wselect two updated indexed 1) word

theorem wide_query_backward :
    (∃ ρ κ, wideQuery.eval ρ κ = true) := by
  apply wideQuery.sat_iff.mpr
  refine ⟨eraseEnv scalarEnv, eraseKeyedEnv cells, ?_⟩
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

/-- Full-circle write at one-bit addresses: the length must not become zero. -/
def smallEnv : Environment 1
  | .bool, _ => false
  | .bv _, _ => 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def smallCells : KeyedEnv 1 := fun _ _ => fromRaw 0
def full : Width 1 := ⟨2, by decide, by decide⟩
def fullPointer : CompanionExpr 1 .ptr := .exactLoad (.var 0) (.fromBits (.bv 0)) (.bv 1)
def fullWrite : CompanionExpr 1 .memory :=
  .wstore full (.memory (.constMem (.bv 0))) fullPointer (.bvTerm (.bv 0x1234)) 1

theorem full_circle_compiled :
    (CompanionExpr.select fullWrite (.pointer (.fromBits (.bv 0)))).compile.eval
      (eraseEnv smallEnv) (eraseKeyedEnv smallCells) = 0x12 := by
  rw [CompanionExpr.compile_correct _ smallEnv _ (eraseEnv_related smallEnv) smallCells]
  decide

end SeaM.Pointer.CompanionWideExamples
