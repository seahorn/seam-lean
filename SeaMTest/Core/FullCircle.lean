-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PositiveWidths
import SeaM.Core.AnnotatedRules

/-! Full-circle result shapes and compiled derivations.
AlignmentByteInExamples contains strict-width byteIn counterexamples;
byteInFixed covers the full width domain. These examples do not execute the production recognizers. -/
namespace SeaM.FullCircleFixExamples

def wFull : Width 2 := ⟨4, by decide, by decide⟩
def wStrict : Width 4 := ⟨4, by decide, by decide⟩

def zeroEnv : Env 2
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 0

theorem full_circle_result_shape (m : Expr 2 .memory) (i j : Expr 2 (.bv 2))
    (v : Expr 2 (.bv 32)) :
    Expr.byteInFixed wFull m i j v = Expr.byteOf wFull v (.sub j i) := rfl

theorem strict_result_shape (m : Expr 4 .memory) (i j : Expr 4 (.bv 4))
    (v : Expr 4 (.bv 32)) :
    Expr.byteInFixed wStrict m i j v = Expr.byteIn wStrict m i j v := rfl

/-- Symbolic addresses and arbitrary memory/value; no A-INB or alignment premise. -/
theorem full_circle_derivable (m : Expr 2 .memory) (i j : Expr 2 (.bv 2))
    (v : Expr 2 (.bv 32)) (al : Nat) :
    Derivation 2 (fun _ => True) (.select (.awstore wFull m i v al) j)
      (Expr.byteOf wFull v (.sub j i)) :=
  Derivation.fixedByteIn wFull m i j v al

theorem strict_derivable (m : Expr 4 .memory) (i j : Expr 4 (.bv 4))
    (v : Expr 4 (.bv 32)) (al : Nat) :
    Derivation 4 (fun _ => True) (.select (.awstore wStrict m i v al) j)
      (Expr.byteIn wStrict m i j v) :=
  Derivation.fixedByteIn wStrict m i j v al

/-- Main commuting theorem applies to the fixed production expression at any
admitted width representable by production, including the full circle. -/
theorem compiled_production_byte_in {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (al : Nat) (ρ : Env n)
    (hhost : w.bytes < 2 ^ 64) :
    (compile (.select (.awstore w m i v al) j)).eval ρ =
      (compile (Expr.byteInProduction w m i j v)).eval ρ :=
  compiled_rewrite_sound (Derivation.productionByteIn w m i j v al hhost) ρ True.intro

theorem compiled_full_circle (m : Expr 2 .memory) (i j : Expr 2 (.bv 2))
    (v : Expr 2 (.bv 32)) (al : Nat) (ρ : Env 2) :
    (compile (.select (.awstore wFull m i v al) j)).eval ρ =
      (compile (Expr.byteOf wFull v (.sub j i))).eval ρ :=
  compiled_rewrite_sound (full_circle_derivable m i j v al) ρ True.intro

/-- Nonuniform stored bytes check the offset as well as unconditional coverage. -/
theorem full_circle_wrap_value :
    (Expr.byteInFixed wFull (.constMem (.bv 0)) (.bv 3) (.bv 0)
      (.bv 0x44332211)).eval zeroEnv = (0x22 : Byte) := by decide

/-- Same symbolic syntax and environment: old and fixed builders differ. -/
theorem fixed_symbolic_reads_written_byte :
    (Expr.byteIn wFull (.constMem (.bv 0)) (.var (.bv 2) 0)
      (.add (.var (.bv 2) 0) (.bv 1)) (.bv (-1))).eval zeroEnv = (0 : Byte) ∧
    (Expr.byteInFixed wFull (.constMem (.bv 0)) (.var (.bv 2) 0)
      (.add (.var (.bv 2) 0) (.bv 1)) (.bv (-1))).eval zeroEnv = (255 : Byte) := by
  decide

/-- Every byte in a full-circle all-ones store is read as 255, matching the
property checked by production's @all regression (not just one numeral read). -/
theorem full_circle_all_bytes (i j : Expr 2 (.bv 2)) (ρ : Env 2) :
    (Expr.byteInFixed wFull (.constMem (.bv 0)) i j (.bv (-1))).eval ρ = (255 : Byte) := by
  rw [Expr.byteInFixed_full_circle wFull _ _ _ _ rfl]
  rw [Expr.eval_byteOf ρ wFull (.bv (-1)) (.sub j i) ((j.eval ρ - i.eval ρ).isLt)]
  have hk := (j.eval ρ - i.eval ρ).isLt
  change byte (w := 4) (-1) (j.eval ρ - i.eval ρ).toNat = (255 : Byte)
  have hcases : (j.eval ρ - i.eval ρ).toNat = 0 ∨
      (j.eval ρ - i.eval ρ).toNat = 1 ∨ (j.eval ρ - i.eval ρ).toNat = 2 ∨
      (j.eval ρ - i.eval ρ).toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

end SeaM.FullCircleFixExamples
