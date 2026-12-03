-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Rewrite

/-! Positive-width preservation is not a complete SMT-LIB serializer theorem.
In particular this predicate does not check extraction bounds. -/
namespace SeaM

def Ty.Positive : Ty → Prop
  | .bool => True
  | .bv bits => 0 < bits
  | .memory => True

def Expr.PositiveWidths {n : Nat} : {s : Ty} → Expr n s → Prop
  | _, .var s _ => s.Positive
  | _, .bool _ => True
  | @Ty.bv bits, .bv _ => 0 < bits
  | _, .ite c t e => c.PositiveWidths ∧ t.PositiveWidths ∧ e.PositiveWidths
  | _, .eq a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ult a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .add a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sub a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .mul a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .udiv a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sdiv a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .urem a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .srem a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .bvAnd a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .bvOr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .bvXor a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .shl a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .lshr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ashr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sext _ v => v.PositiveWidths
  | _, .zext _ v => v.PositiveWidths
  | _, .ne a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ule a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ugt a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .uge a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .slt a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sle a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sgt a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sge a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .umulNoOverflow a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .smulNoOverflow a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .smulNoUnderflow a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolNot a => a.PositiveWidths
  | _, .boolAnd a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolOr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolImpl a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolEq a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolNe a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .extract _ len v => 0 < len ∧ v.PositiveWidths
  | _, .concat a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .cast _ v => v.PositiveWidths
  | _, .constMem v => v.PositiveWidths
  | _, .select m a => m.PositiveWidths ∧ a.PositiveWidths
  | _, .store m a v => m.PositiveWidths ∧ a.PositiveWidths ∧ v.PositiveWidths
  | _, .wselect _ m a => m.PositiveWidths ∧ a.PositiveWidths
  | _, .wstore _ m a v => m.PositiveWidths ∧ a.PositiveWidths ∧ v.PositiveWidths
  | _, .awselect _ m a _ => m.PositiveWidths ∧ a.PositiveWidths
  | _, .awstore _ m a v _ => m.PositiveWidths ∧ a.PositiveWidths ∧ v.PositiveWidths

def Target.PositiveWidths {n : Nat} : {s : Ty} → Target n s → Prop
  | _, .var s _ => s.Positive
  | _, .bool _ => True
  | @Ty.bv bits, .bv _ => 0 < bits
  | _, .ite c t e => c.PositiveWidths ∧ t.PositiveWidths ∧ e.PositiveWidths
  | _, .eq a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ne a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolNe a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolNot a => a.PositiveWidths
  | _, .boolAnd a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolOr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolImpl a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .boolEq a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ult a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .add a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sub a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .mul a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .bvAnd a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .bvOr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .bvXor a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .udiv a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sdiv a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .urem a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .srem a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .shl a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .lshr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ashr a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sext _ v => v.PositiveWidths
  | _, .zext _ v => v.PositiveWidths
  | _, .ule a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .ugt a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .uge a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .slt a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sle a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sgt a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .sge a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .umulNoOverflow a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .smulNoOverflow a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .smulNoUnderflow a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .extract _ len v => 0 < len ∧ v.PositiveWidths
  | _, .concat a b => a.PositiveWidths ∧ b.PositiveWidths
  | _, .cast _ v => v.PositiveWidths
  | _, .constMem v => v.PositiveWidths
  | _, .select m a => m.PositiveWidths ∧ a.PositiveWidths
  | _, .store m a v => m.PositiveWidths ∧ a.PositiveWidths ∧ v.PositiveWidths

@[simp] theorem Target.positive_retype {n bits bits' : Nat} (h : bits = bits')
    (v : Target n (.bv bits)) : (retype h v).PositiveWidths ↔ v.PositiveWidths := by
  cases h; rfl

theorem Target.positive_offset {n : Nat} (hn : 0 < n) (a : Target n (.bv n))
    (ha : a.PositiveWidths) (k : Nat) : (a.offset k).PositiveWidths := by
  by_cases h : k = 0
  · simpa [offset, h] using ha
  · simpa [offset, h, PositiveWidths] using And.intro ha hn

theorem Target.positive_readBytes {n : Nat} (hn : 0 < n)
    (m : Target n .memory) (a : Target n (.bv n))
    (hm : m.PositiveWidths) (ha : a.PositiveWidths) (w : Nat) (hw : 0 < w) :
    (readBytes m a w).PositiveWidths := by
  induction w with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨hm, ha⟩
    | succ k =>
      simp only [readBytes, positive_retype, PositiveWidths]
      exact ⟨⟨hm, positive_offset hn a ha (k + 1)⟩, ih (by omega)⟩

theorem Target.positive_writeBytes {n w : Nat} (hn : 0 < n)
    (m : Target n .memory) (a : Target n (.bv n)) (v : Target n (.bv (8 * w)))
    (hm : m.PositiveWidths) (ha : a.PositiveWidths) (hv : v.PositiveWidths) (len : Nat) :
    (writeBytes m a v len).PositiveWidths := by
  induction len with
  | zero => exact hm
  | succ k ih =>
    exact ⟨ih, positive_offset hn a ha k, by decide, hv⟩

@[simp] theorem Expr.positive_retype {n bits bits' : Nat} (h : bits = bits')
    (v : Expr n (.bv bits)) : (retype h v).PositiveWidths ↔ v.PositiveWidths := by
  cases h; rfl

theorem Expr.positive_offset {n : Nat} (hn : 0 < n) (a : Expr n (.bv n))
    (ha : a.PositiveWidths) (k : Nat) : (a.offset k).PositiveWidths := by
  by_cases h : k = 0
  · simpa [offset, h] using ha
  · simpa [offset, h, PositiveWidths] using And.intro ha hn

theorem Expr.positive_readBytes {n : Nat} (hn : 0 < n)
    (m : Expr n .memory) (a : Expr n (.bv n))
    (hm : m.PositiveWidths) (ha : a.PositiveWidths) (w : Nat) (hw : 0 < w) :
    (readBytes m a w).PositiveWidths := by
  induction w with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨hm, ha⟩
    | succ k =>
      simp only [readBytes, positive_retype, PositiveWidths]
      exact ⟨⟨hm, positive_offset hn a ha (k + 1)⟩, ih (by omega)⟩

theorem Expr.positive_writeBytes {n w : Nat} (hn : 0 < n)
    (m : Expr n .memory) (a : Expr n (.bv n)) (v : Expr n (.bv (8 * w)))
    (hm : m.PositiveWidths) (ha : a.PositiveWidths) (hv : v.PositiveWidths) (len : Nat) :
    (writeBytes m a v len).PositiveWidths := by
  induction len with
  | zero => exact hm
  | succ k ih =>
    exact ⟨ih, positive_offset hn a ha k, by decide, hv⟩

/-- Compilation introduces no zero-width scalar terms when the source has none
and the address width is positive. The source/target helper lemmas also cover generated byte fallbacks. -/
theorem compile_preserves_positiveWidths {n : Nat} (hn : 0 < n) {s : Ty}
    (t : Expr n s) (h : t.PositiveWidths) : (compile t).PositiveWidths := by
  induction t <;> simp only [compile, Expr.PositiveWidths, Target.PositiveWidths] at *
  all_goals first
    | assumption
    | solve_by_elim
    | simp_all
  case wselect w m a ihM ihA =>
    exact Target.positive_readBytes hn _ _ ihM ihA _ w.positive
  case wstore w m a v ihM ihA ihV =>
    exact Target.positive_writeBytes hn _ _ _ ihM ihA ihV _

  case awselect w m a alignment ihM ihA =>
    exact Target.positive_readBytes hn _ _ ihM ihA _ w.positive
  case awstore w m a v alignment ihM ihA ihV =>
    exact Target.positive_writeBytes hn _ _ _ ihM ihA ihV _

/-- The production constant-extract selector preserves positive widths. -/
theorem Expr.positive_byteOfFrom {n w : Nat} (hn : 0 < n)
    (v : Expr n (.bv (8 * w))) (k : Expr n (.bv n))
    (hv : v.PositiveWidths) (hk : k.PositiveWidths) (start remaining : Nat) :
    (byteOfFrom v k start remaining).PositiveWidths := by
  induction remaining generalizing start with
  | zero => exact ⟨by decide, hv⟩
  | succ remaining ih => exact ⟨⟨hk, hn⟩, ⟨by decide, hv⟩, ih (start + 1)⟩

theorem Expr.positive_byteOf {n : Nat} (hn : 0 < n) (w : Width n)
    (v : Expr n (.bv (8 * w.bytes))) (k : Expr n (.bv n))
    (hv : v.PositiveWidths) (hk : k.PositiveWidths) :
    (byteOf w v k).PositiveWidths := by
  unfold byteOf
  split
  · exact ⟨by decide, hv⟩
  · exact positive_byteOfFrom hn v k hv hk 0 (w.bytes - 1)

theorem Expr.positive_byteIn {n : Nat} (hn : 0 < n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (hm : m.PositiveWidths) (hi : i.PositiveWidths) (hj : j.PositiveWidths)
    (hv : v.PositiveWidths) : (byteIn w m i j v).PositiveWidths := by
  exact ⟨⟨⟨hj, hi⟩, hn⟩, positive_byteOf hn w v (.sub j i) hv ⟨hj, hi⟩, hm, hj⟩

theorem Expr.positive_byteInFixed {n : Nat} (hn : 0 < n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (hm : m.PositiveWidths) (hi : i.PositiveWidths) (hj : j.PositiveWidths)
    (hv : v.PositiveWidths) : (byteInFixed w m i j v).PositiveWidths := by
  unfold byteInFixed
  split
  · exact positive_byteOf hn w v (.sub j i) hv ⟨hj, hi⟩
  · exact positive_byteIn hn w m i j v hm hi hj hv

theorem Expr.positive_byteInProduction {n : Nat} (hn : 0 < n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (hm : m.PositiveWidths) (hi : i.PositiveWidths) (hj : j.PositiveWidths)
    (hv : v.PositiveWidths) : (byteInProduction w m i j v).PositiveWidths := by
  unfold byteInProduction
  split
  · exact positive_byteOf hn w v (.sub j i) hv ⟨hj, hi⟩
  · exact positive_byteIn hn w m i j v hm hi hj hv

end SeaM
