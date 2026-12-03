-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PositiveWidths
import SeaM.Core.AnnotatedRules

/-! General derivations, production-shaped trees, and negative boundary controls. -/
namespace SeaM.AlignmentByteInExamples

def w4 : Width 4 := ⟨4, by decide, by decide⟩
def w16 : Width 4 := ⟨16, by decide, by decide⟩

def zeroEnv : Env 4
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 0

/-- Erasure is semantic even when the metadata is false. -/
theorem false_annotation_does_not_change_compilation
    (m : Expr 4 .memory) (a : Expr 4 (.bv 4)) :
    compile (.awselect w4 m a 8) = compile (.awselect w4 m a 1) := rfl

theorem annotated_aligned_derivable (m : Expr 4 .memory)
    (i j : Expr 4 (.bv 4)) (v : Expr 4 (.bv 32)) :
    Derivation 4 (fun ρ => aAlign i 8 ρ ∧ aAlign j 4 ρ)
      (.awselect w4 (.awstore w4 m i v 8) j 4)
      (.ite (.eq i j) v (.awselect w4 m j 4)) :=
  .rule (.alignedAnnotated w4 2 2 3 rfl (by decide) (by decide) m i j v)

/-- The rule is usable with satisfiable alignment facts and distinct addresses. -/
theorem compiled_annotated_aligned (m : Expr 4 .memory) (v : Expr 4 (.bv 32))
    (ρ : Env 4) :
    (compile (.awselect w4 (.awstore w4 m (.bv 0) v 8) (.bv 4) 4)).eval ρ =
      (compile (.ite (.eq (.bv 0 : Expr 4 (.bv 4)) (.bv 4)) v
        (.awselect w4 m (.bv 4) 4))).eval ρ :=
  compiled_rewrite_sound (annotated_aligned_derivable m (.bv 0) (.bv 4) v) ρ (by simp only [aAlign, Expr.eval]; decide)

theorem byte_in_derivable (m : Expr 4 .memory) (i j : Expr 4 (.bv 4))
    (v : Expr 4 (.bv 32)) (al : Nat) :
    Derivation 4 (fun _ => True) (.select (.awstore w4 m i v al) j)
      (Expr.byteIn w4 m i j v) :=
  .rule (.byteIn w4 (by decide) m i j v al)

/-- The production guard and ITE selector use constants, never shifts. -/
theorem byte_in_four_shape (m : Expr 4 .memory) (i j : Expr 4 (.bv 4))
    (v : Expr 4 (.bv 32)) :
    Expr.byteIn w4 m i j v =
      .ite (.ult (.sub j i) (.bv 4))
        (.ite (.eq (.sub j i) (.bv 0)) (.extract 0 8 v)
          (.ite (.eq (.sub j i) (.bv 1)) (.extract 8 8 v)
            (.ite (.eq (.sub j i) (.bv 2)) (.extract 16 8 v) (.extract 24 8 v))))
        (.select m j) := rfl

theorem numeral_byte_of_shape (v : Expr 4 (.bv 32)) :
    Expr.byteOf w4 v (.bv 2) = .extract 16 8 v := rfl

theorem wrapping_byte_in :
    (Expr.byteIn w4 (.constMem (.bv 0)) (.bv 14) (.bv 0) (.bv 0x44332211)).eval zeroEnv =
      (0x33 : Byte) := by decide

theorem final_byte_default :
    (Expr.byteIn w4 (.constMem (.bv 0)) (.bv 14) (.bv 1) (.bv 0x44332211)).eval zeroEnv =
      (0x44 : Byte) := by decide

theorem outside_write_reads_old :
    (Expr.byteIn w4 (.constMem (.bv 0x99)) (.bv 14) (.bv 2) (.bv 0x44332211)).eval zeroEnv =
      (0x99 : Byte) := by decide

/-- The final-byte default is only meaningful when the range guard holds. -/
theorem byte_of_outside_is_not_zero :
    (Expr.byteOf w4 (.bv 0x44332211) (.var (.bv 4) 0)).eval
      (fun s _ => match s with
        | .bool => false
        | .bv bits => BitVec.ofNat bits 4
        | .memory => fun _ => 0) = (0x44 : Byte) := by decide

/-- Existing admitted full-circle width makes the n-bit width numeral zero.
This is a counterexample to using the strict-width guard at full-circle width. -/
theorem full_circle_guard_is_false (k : BitVec 4) :
    ¬ k.toNat < (BitVec.ofNat 4 w16.bytes).toNat := by simp only [w16, BitVec.toNat_ofNat]; omega

/-- The mathematical byteOf tree itself works at the full-circle bound. -/
theorem full_circle_byte_of (ρ : Env 4) (v : Expr 4 (.bv 128)) (k : Expr 4 (.bv 4)) :
    (Expr.byteOf w16 v k).eval ρ = byte (w := 16) (v.eval ρ) (k.eval ρ).toNat :=
  Expr.eval_byteOf ρ w16 v k (k.eval ρ).isLt

theorem full_circle_production_byte_in_fails :
    (Expr.select (.awstore w16 (.constMem (.bv 0)) (.bv 0) (.bv (-1)) 1)
      (.bv 1)).eval zeroEnv ≠
    (Expr.byteIn w16 (.constMem (.bv 0)) (.bv 0) (.bv 1) (.bv (-1))).eval zeroEnv := by
  decide

/-- Symbolic same-base syntax; this does not assert that the C++ recognizer
reaches the fallback. The general collapse theorem covers every environment. -/
theorem full_circle_symbolic_byte_in_fails :
    (Expr.select (.awstore w16 (.constMem (.bv 0)) (.var (.bv 4) 0) (.bv (-1)) 1)
      (.add (.var (.bv 4) 0) (.bv 1))).eval zeroEnv ≠
    (Expr.byteIn w16 (.constMem (.bv 0)) (.var (.bv 4) 0)
      (.add (.var (.bv 4) 0) (.bv 1)) (.bv (-1))).eval zeroEnv := by
  decide

/-- Numerically >= is insufficient when alignment is not a power of two. -/
theorem nonpower_alignment_not_sufficient :
    4 ≤ 6 ∧ Aligned (6 : Address 4) 6 ∧ ¬ Aligned (6 : Address 4) 4 := by unfold Aligned; decide

theorem false_alignment_row_fails :
    readWide (writeWide (w := 4) (fun _ => 0 : Memory 4) 0 (0x44332211 : BitVec 32)) 1 4 ≠
      (if (0 : Address 4) = 1 then (0x44332211 : BitVec 32)
       else readWide (fun _ => 0 : Memory 4) 1 4) := by decide

/-- The failing ROW instance is excluded by the reader's alignment premise. -/
theorem false_alignment_premise_excludes_row :
    ¬ aAlign (.bv 1) 4 zeroEnv ∧
    readWide (writeWide (w := 4) (fun _ => 0 : Memory 4) 0 (0x44332211 : BitVec 32)) 1 4 ≠
      (if (0 : Address 4) = 1 then (0x44332211 : BitVec 32)
       else readWide (fun _ => 0 : Memory 4) 1 4) := by
  refine ⟨?_, false_alignment_row_fails⟩
  change ¬ (1 : BitVec 4).toNat % 4 = 0
  decide

/-- A copy-source translation may change alignment: dropping it to 1 is safe. -/
theorem changed_address_needs_new_promise :
    Aligned (0 : Address 4) 4 ∧ ¬ Aligned (1 : Address 4) 4 ∧
      Aligned (1 : Address 4) 1 := by unfold Aligned; decide

end SeaM.AlignmentByteInExamples
