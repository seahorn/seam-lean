-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.WideOps
import SeaM.Core.Objects

/-! Rule schemas with explicit side conditions, and sound contextual finite derivations. -/
namespace SeaM

def Expr.offset {n : Nat} (a : Expr n (.bv n)) (k : Nat) : Expr n (.bv n) :=
  if k = 0 then a else .add a (.bv (BitVec.ofNat n k))

@[simp] theorem Expr.eval_offset {n : Nat} (ρ : Env n) (a : Expr n (.bv n)) (k : Nat) :
    (a.offset k).eval ρ = SeaM.offset (a.eval ρ) k := by
  by_cases h : k = 0
  · subst k; simp [offset]
  · simp [offset, h, eval, SeaM.offset]

/-- Equality transport changes the Lean type index, not the expression tree. -/
def Expr.retype {n bits bits' : Nat} (h : bits = bits') (v : Expr n (.bv bits)) :
    Expr n (.bv bits') := h ▸ v

@[simp] theorem Expr.eval_retype {n bits bits' : Nat} (ρ : Env n)
    (h : bits = bits') (v : Expr n (.bv bits)) :
    (retype h v).eval ρ = (v.eval ρ).cast h := by
  cases h; rfl

def Expr.readBytes {n : Nat} (m : Expr n .memory) (a : Expr n (.bv n)) :
    (w : Nat) → Expr n (.bv (8 * w))
  | 0 => .bv 0 -- Total helper only; positive reads never recurse to this case.
  | 1 => .select m a
  | k + 2 => retype (by omega)
      (.concat (.select m (a.offset (k + 1))) (readBytes m a (k + 1)))

def Expr.writeBytes {n w : Nat} (m : Expr n .memory) (a : Expr n (.bv n))
    (v : Expr n (.bv (8 * w))) : Nat → Expr n .memory
  | 0 => m
  | k + 1 => .store (writeBytes m a v k) (a.offset k) (.extract (8 * k) 8 v)

theorem Expr.eval_readBytes {n : Nat} (ρ : Env n) (m : Expr n .memory)
    (a : Expr n (.bv n)) (w : Nat) :
    (readBytes m a w).eval ρ = readWide (m.eval ρ) (a.eval ρ) w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simpa only [readBytes, eval] using (readWide_one (m.eval ρ) (a.eval ρ)).symm
    | succ k =>
      simp only [readBytes, eval_retype, eval, eval_offset, ih, readWide, packLE]

theorem Expr.eval_writeBytes {n w : Nat} (ρ : Env n) (m : Expr n .memory)
    (a : Expr n (.bv n)) (v : Expr n (.bv (8 * w))) (len : Nat) :
    (writeBytes m a v len).eval ρ = storeBytes (m.eval ρ) (a.eval ρ) (v.eval ρ) len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [writeBytes, eval, ih, storeBytes, eval_offset, byte]

abbrev Condition (n : Nat) := Env n → Prop

/-- A named access's whole footprint remains within the supplied object/view. -/
def inFootprint {n : Nat} (w : Width n) (a : Expr n (.bv n))
    (footprint : Env n → Address n → Prop) : Condition n :=
  fun ρ => ∀ x, Span (a.eval ρ) w.bytes x → footprint ρ x

/-- A-INB as the finite rangeCond branch, using the symbolic object base.
LAYOUT connects that base to the registry's placed address separately. -/
def aInb {n : Nat} (o : Obj n) (base a : Expr n (.bv n)) (w : Width n) : Condition n :=
  fun ρ => rangeCond (base.eval ρ) (a.eval ρ) o.size w.bytes

def aAlign {n : Nat} (a : Expr n (.bv n)) (alignment : Nat) : Condition n :=
  fun ρ => (a.eval ρ).toNat % alignment = 0

def layout {n : Nat} (a : Expr n (.bv n)) (placed : Address n) : Condition n :=
  fun ρ => a.eval ρ = placed

/-- These are particular rule shapes, not arbitrary denotational equalities. -/
inductive RuleStep (n : Nat) : {s : Ty} → Condition n → Expr n s → Expr n s → Prop where
  | eraseReadAlign (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) (al : Nat) :
      RuleStep n (fun _ => True) (.awselect w m a al) (.wselect w m a)
  | eraseWriteAlign (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (al : Nat) :
      RuleStep n (fun _ => True) (.awstore w m a v al) (.wstore w m a v)
  | attachReadAlign (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) (al : Nat) :
      RuleStep n (fun _ => True) (.wselect w m a) (.awselect w m a al)
  | attachWriteAlign (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (al : Nat) :
      RuleStep n (fun _ => True) (.wstore w m a v) (.awstore w m a v al)
  | alignedAnnotated (w : Width n) (p readPow writePow : Nat)
      (hw : w.bytes = 2 ^ p)
      (hr : w.bytes ≤ 2 ^ readPow) (hs : w.bytes ≤ 2 ^ writePow)
      (m : Expr n .memory) (a b : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun ρ => aAlign a (2 ^ writePow) ρ ∧ aAlign b (2 ^ readPow) ρ)
        (.awselect w (.awstore w m a v (2 ^ writePow)) b (2 ^ readPow))
        (.ite (.eq a b) v (.awselect w m b (2 ^ readPow)))
  /-- Strict-width builder; requires width strictly below the address-space size. -/
  | byteIn (w : Width n) (hstrict : w.bytes < 2 ^ n)
      (m : Expr n .memory) (i j : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (al : Nat) :
      RuleStep n (fun _ => True) (.select (.awstore w m i v al) j)
        (Expr.byteIn w m i j v)
  /-- Full-circle-aware builder; all widths admitted by Width. -/
  | byteInFixed (w : Width n)
      (m : Expr n .memory) (i j : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (al : Nat) :
      RuleStep n (fun _ => True) (.select (.awstore w m i v al) j)
        (Expr.byteInFixed w m i j v)
  | byteReadAsWide (m : Expr n .memory) (a : Expr n (.bv n)) :
      RuleStep n (fun _ => True) (.select m a) (.wselect (Width.one n) m a)
  | byteWriteAsWide (m : Expr n .memory) (a : Expr n (.bv n)) (v : Expr n (.bv 8)) :
      RuleStep n (fun _ => True) (.store m a v) (.wstore (Width.one n) m a v)
  | wideReadAsByte (m : Expr n .memory) (a : Expr n (.bv n)) :
      RuleStep n (fun _ => True) (.wselect (Width.one n) m a) (.select m a)
  | wideWriteAsByte (m : Expr n .memory) (a : Expr n (.bv n)) (v : Expr n (.bv 8)) :
      RuleStep n (fun _ => True) (.wstore (Width.one n) m a v) (.store m a v)
  | hitEqual (w : Width n) (m : Expr n .memory) (a b : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun ρ => distance (a.eval ρ) (b.eval ρ) = 0)
        (.wselect w (.wstore w m a v) b) v
  | hit (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun _ => True) (.wselect w (.wstore w m a v) a) v
  | sub (w r : Width n) (m : Expr n .memory) (a b : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (k : Nat) (h : k + r.bytes ≤ w.bytes) :
      RuleStep n (fun ρ => distance (a.eval ρ) (b.eval ρ) = k)
        (.wselect r (.wstore w m a v) b) (.extract (8 * k) (8 * r.bytes) v)
  | skip (w r : Width n) (m : Expr n .memory) (a b : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun ρ => w.bytes ≤ distance (a.eval ρ) (b.eval ρ) ∧
          r.bytes ≤ distance (b.eval ρ) (a.eval ρ))
        (.wselect r (.wstore w m a v) b) (.wselect r m b)
  | congruent (w : Width n) (hdiv : w.bytes ∣ 2 ^ n)
      (m : Expr n .memory) (a b : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun ρ => (a.eval ρ).toNat % w.bytes = (b.eval ρ).toNat % w.bytes)
        (.wselect w (.wstore w m a v) b) (.ite (.eq a b) v (.wselect w m b))
  | aligned (w : Width n) (hdiv : w.bytes ∣ 2 ^ n)
      (m : Expr n .memory) (a b : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun ρ => aAlign a w.bytes ρ ∧ aAlign b w.bytes ρ)
        (.wselect w (.wstore w m a v) b) (.ite (.eq a b) v (.wselect w m b))
  | skipObjects (w r : Width n) (m : Expr n .memory) (a b : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (A B : Env n → Address n → Prop) :
      RuleStep n (fun ρ =>
          inFootprint w a A ρ ∧
          inFootprint r b B ρ ∧
          (∀ x, A ρ x → B ρ x → False))
        (.wselect r (.wstore w m a v) b) (.wselect r m b)
  | splitRead (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) :
      RuleStep n (fun _ => True) (.wselect w m a) (Expr.readBytes m a w.bytes)
  | expandWrite (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) :
      RuleStep n (fun _ => True) (.wstore w m a v) (Expr.writeBytes m a v w.bytes)
  | readIte (w : Width n) (c : Expr n .bool) (m₁ m₂ : Expr n .memory) (a : Expr n (.bv n)) :
      RuleStep n (fun _ => True) (.wselect w (.ite c m₁ m₂) a)
        (.ite c (.wselect w m₁ a) (.wselect w m₂ a))

/-- The hypotheses are the schema's side conditions, never the desired equality itself. -/
theorem rule_sound {n : Nat} {s : Ty} {P : Condition n} {t u : Expr n s}
    (step : RuleStep n P t u) (ρ : Env n) (hP : P ρ) : t.eval ρ = u.eval ρ := by
  cases step with
  | eraseReadAlign => rfl
  | eraseWriteAlign => rfl
  | attachReadAlign => rfl
  | attachWriteAlign => rfl
  | alignedAnnotated w p readPow writePow hw hr hs m a b v =>
    have ha := aligned_pow2_of_le (a.eval ρ) (hw ▸ hs) hP.1
    have hb := aligned_pow2_of_le (b.eval ρ) (hw ▸ hr) hP.2
    have hpn : p ≤ n :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hw ▸ w.bounded)
    have hdiv : w.bytes ∣ 2 ^ n := hw ▸ Nat.pow_dvd_pow 2 hpn
    have hc : (a.eval ρ).toNat % w.bytes = (b.eval ρ).toNat % w.bytes :=
      hw ▸ ha.trans hb.symm
    simpa only [Expr.eval, beq_iff_eq] using
      read_write_congruent (m.eval ρ) (a.eval ρ) (b.eval ρ) (v.eval ρ)
        w.positive w.bounded hdiv hc
  | byteIn w hstrict m i j v al => exact (Expr.eval_byteIn ρ w m i j v hstrict).symm
  | byteInFixed w m i j v al => exact (Expr.eval_byteInFixed ρ w m i j v).symm
  | byteReadAsWide m a => exact (readWide_one _ _).symm
  | byteWriteAsWide m a v => exact (writeWide_one _ _ _).symm
  | wideReadAsByte m a => exact readWide_one _ _
  | wideWriteAsByte m a v => exact writeWide_one _ _ _
  | hitEqual w m a b v =>
    have he := offset_distance (a.eval ρ) (b.eval ρ)
    rw [hP, offset_zero] at he
    simp only [Expr.eval, ← he]
    exact read_write_hit _ _ _ w.bounded
  | hit w m a v => exact read_write_hit _ _ _ w.bounded
  | sub w r m a b v k h =>
    have he := read_write_sub (m.eval ρ) (a.eval ρ) (b.eval ρ) (v.eval ρ) w.bounded
      (by simpa only [hP] using h)
    simpa only [Expr.eval, hP] using he
  | skip w r m a b v => exact read_write_skip _ _ _ _ w.positive hP.1 hP.2
  | congruent w hdiv m a b v =>
    simpa only [Expr.eval, beq_iff_eq] using
      read_write_congruent (m.eval ρ) (a.eval ρ) (b.eval ρ) (v.eval ρ)
        w.positive w.bounded hdiv hP
  | aligned w hdiv m a b v =>
    simpa only [Expr.eval, beq_iff_eq] using
      read_write_congruent (m.eval ρ) (a.eval ρ) (b.eval ρ) (v.eval ρ)
        w.positive w.bounded hdiv (hP.1.trans hP.2.symm)
  | skipObjects w r m a b v A B =>
    exact read_write_separate _ _ _ _
      (separate_of_footprints _ _ _ _ _ _ hP.1 hP.2.1 hP.2.2)
  | splitRead w m a => exact (Expr.eval_readBytes ρ m a w.bytes).symm
  | expandWrite w m a v =>
    exact ((Expr.eval_writeBytes ρ m a v w.bytes).trans
      (storeBytes_eq_writeWide _ _ _ w.bounded)).symm
  | readIte w c m₁ m₂ a => exact read_ite _ _ _ _

/-- A typed one-hole layer. Repeated `under` steps give arbitrary nesting. -/
inductive Frame (n : Nat) : Ty → Ty → Type where
  | iteCond {s : Ty} (t e : Expr n s) : Frame n .bool s
  | iteThen {s : Ty} (c : Expr n .bool) (e : Expr n s) : Frame n s s
  | iteElse {s : Ty} (c : Expr n .bool) (t : Expr n s) : Frame n s s
  | eqLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | eqRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | ultLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | ultRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | addLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | addRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | subLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | subRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | mulLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | mulRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | udivLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | udivRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | sdivLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | sdivRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | uremLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | uremRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | sremLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | sremRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | bvAndLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | bvAndRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | bvOrLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | bvOrRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | bvXorLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | bvXorRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | shlLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | shlRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | lshrLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | lshrRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | ashrLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | ashrRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) (.bv bits)
  | sext {bits : Nat} (k : Nat) : Frame n (.bv bits) (.bv (bits + k))
  | zext {bits : Nat} (k : Nat) : Frame n (.bv bits) (.bv (bits + k))
  | neLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | neRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | uleLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | uleRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | ugtLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | ugtRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | ugeLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | ugeRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sltLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sltRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sleLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sleRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sgtLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sgtRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sgeLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | umulNoOverflowLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | smulNoOverflowLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | smulNoUnderflowLeft {bits : Nat} (b : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | sgeRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | umulNoOverflowRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | smulNoOverflowRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | smulNoUnderflowRight {bits : Nat} (a : Expr n (.bv bits)) : Frame n (.bv bits) .bool
  | boolNot : Frame n .bool .bool
  | boolAndLeft (b : Expr n .bool) : Frame n .bool .bool
  | boolAndRight (a : Expr n .bool) : Frame n .bool .bool
  | boolOrLeft (b : Expr n .bool) : Frame n .bool .bool
  | boolImplLeft (b : Expr n .bool) : Frame n .bool .bool
  | boolEqLeft (b : Expr n .bool) : Frame n .bool .bool
  | boolNeLeft (b : Expr n .bool) : Frame n .bool .bool
  | boolOrRight (a : Expr n .bool) : Frame n .bool .bool
  | boolImplRight (a : Expr n .bool) : Frame n .bool .bool
  | boolEqRight (a : Expr n .bool) : Frame n .bool .bool
  | boolNeRight (a : Expr n .bool) : Frame n .bool .bool
  | extract {bits : Nat} (start len : Nat) : Frame n (.bv bits) (.bv len)
  | concatLeft {hi lo : Nat} (b : Expr n (.bv lo)) : Frame n (.bv hi) (.bv (hi + lo))
  | concatRight {hi lo : Nat} (a : Expr n (.bv hi)) : Frame n (.bv lo) (.bv (hi + lo))
  | cast {bits bits' : Nat} (h : bits = bits') : Frame n (.bv bits) (.bv bits')
  | constMem : Frame n (.bv 8) .memory
  | selectMem (a : Expr n (.bv n)) : Frame n .memory (.bv 8)
  | selectAddr (m : Expr n .memory) : Frame n (.bv n) (.bv 8)
  | storeMem (a : Expr n (.bv n)) (v : Expr n (.bv 8)) : Frame n .memory .memory
  | storeAddr (m : Expr n .memory) (v : Expr n (.bv 8)) : Frame n (.bv n) .memory
  | storeValue (m : Expr n .memory) (a : Expr n (.bv n)) : Frame n (.bv 8) .memory
  | wselectMem (w : Width n) (a : Expr n (.bv n)) : Frame n .memory (.bv (8 * w.bytes))
  | wselectAddr (w : Width n) (m : Expr n .memory) : Frame n (.bv n) (.bv (8 * w.bytes))
  | wstoreMem (w : Width n) (a : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) : Frame n .memory .memory
  | wstoreAddr (w : Width n) (m : Expr n .memory) (v : Expr n (.bv (8 * w.bytes))) : Frame n (.bv n) .memory
  | wstoreValue (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) : Frame n (.bv (8 * w.bytes)) .memory
  | awselectMem (w : Width n) (a : Expr n (.bv n)) (al : Nat) : Frame n .memory (.bv (8 * w.bytes))
  | awselectAddr (w : Width n) (m : Expr n .memory) (al : Nat) : Frame n (.bv n) (.bv (8 * w.bytes))
  | awstoreMem (w : Width n) (a : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) (al : Nat) : Frame n .memory .memory
  | awstoreAddr (w : Width n) (m : Expr n .memory) (v : Expr n (.bv (8 * w.bytes))) (al : Nat) : Frame n (.bv n) .memory
  | awstoreValue (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) (al : Nat) : Frame n (.bv (8 * w.bytes)) .memory

def Frame.plug {n : Nat} : {s t : Ty} → Frame n s t → Expr n s → Expr n t
  | _, _, .iteCond t e, x => .ite x t e
  | _, _, .iteThen c e, x => .ite c x e
  | _, _, .iteElse c t, x => .ite c t x
  | _, _, .eqLeft b, x => .eq x b
  | _, _, .eqRight a, x => .eq a x
  | _, _, .ultLeft b, x => .ult x b
  | _, _, .ultRight a, x => .ult a x
  | _, _, .addLeft b, x => .add x b
  | _, _, .addRight a, x => .add a x
  | _, _, .subLeft b, x => .sub x b
  | _, _, .subRight a, x => .sub a x
  | _, _, .mulLeft b, x => .mul x b
  | _, _, .mulRight a, x => .mul a x
  | _, _, .udivLeft b, x => .udiv x b
  | _, _, .udivRight a, x => .udiv a x
  | _, _, .sdivLeft b, x => .sdiv x b
  | _, _, .sdivRight a, x => .sdiv a x
  | _, _, .uremLeft b, x => .urem x b
  | _, _, .uremRight a, x => .urem a x
  | _, _, .sremLeft b, x => .srem x b
  | _, _, .sremRight a, x => .srem a x
  | _, _, .bvAndLeft b, x => .bvAnd x b
  | _, _, .bvAndRight a, x => .bvAnd a x
  | _, _, .bvOrLeft b, x => .bvOr x b
  | _, _, .bvOrRight a, x => .bvOr a x
  | _, _, .bvXorLeft b, x => .bvXor x b
  | _, _, .bvXorRight a, x => .bvXor a x
  | _, _, .shlLeft b, x => .shl x b
  | _, _, .shlRight a, x => .shl a x
  | _, _, .lshrLeft b, x => .lshr x b
  | _, _, .lshrRight a, x => .lshr a x
  | _, _, .ashrLeft b, x => .ashr x b
  | _, _, .ashrRight a, x => .ashr a x
  | _, _, .sext k, x => .sext k x
  | _, _, .zext k, x => .zext k x
  | _, _, .neLeft b, x => .ne x b
  | _, _, .neRight a, x => .ne a x
  | _, _, .uleLeft b, x => .ule x b
  | _, _, .uleRight a, x => .ule a x
  | _, _, .ugtLeft b, x => .ugt x b
  | _, _, .ugtRight a, x => .ugt a x
  | _, _, .ugeLeft b, x => .uge x b
  | _, _, .ugeRight a, x => .uge a x
  | _, _, .sltLeft b, x => .slt x b
  | _, _, .sltRight a, x => .slt a x
  | _, _, .sleLeft b, x => .sle x b
  | _, _, .sleRight a, x => .sle a x
  | _, _, .sgtLeft b, x => .sgt x b
  | _, _, .sgtRight a, x => .sgt a x
  | _, _, .sgeLeft b, x => .sge x b
  | _, _, .umulNoOverflowLeft b, x => .umulNoOverflow x b
  | _, _, .smulNoOverflowLeft b, x => .smulNoOverflow x b
  | _, _, .smulNoUnderflowLeft b, x => .smulNoUnderflow x b
  | _, _, .sgeRight a, x => .sge a x
  | _, _, .umulNoOverflowRight a, x => .umulNoOverflow a x
  | _, _, .smulNoOverflowRight a, x => .smulNoOverflow a x
  | _, _, .smulNoUnderflowRight a, x => .smulNoUnderflow a x
  | _, _, .boolNot, x => .boolNot x
  | _, _, .boolAndLeft b, x => .boolAnd x b
  | _, _, .boolAndRight a, x => .boolAnd a x
  | _, _, .boolOrLeft b, x => .boolOr x b
  | _, _, .boolImplLeft b, x => .boolImpl x b
  | _, _, .boolEqLeft b, x => .boolEq x b
  | _, _, .boolNeLeft b, x => .boolNe x b
  | _, _, .boolOrRight a, x => .boolOr a x
  | _, _, .boolImplRight a, x => .boolImpl a x
  | _, _, .boolEqRight a, x => .boolEq a x
  | _, _, .boolNeRight a, x => .boolNe a x
  | _, _, .extract start len, x => .extract start len x
  | _, _, .concatLeft b, x => .concat x b
  | _, _, .concatRight a, x => .concat a x
  | _, _, .cast h, x => .cast h x
  | _, _, .constMem, x => .constMem x
  | _, _, .selectMem a, x => .select x a
  | _, _, .selectAddr m, x => .select m x
  | _, _, .storeMem a v, x => .store x a v
  | _, _, .storeAddr m v, x => .store m x v
  | _, _, .storeValue m a, x => .store m a x
  | _, _, .wselectMem w a, x => .wselect w x a
  | _, _, .wselectAddr w m, x => .wselect w m x
  | _, _, .wstoreMem w a v, x => .wstore w x a v
  | _, _, .wstoreAddr w m v, x => .wstore w m x v
  | _, _, .wstoreValue w m a, x => .wstore w m a x
  | _, _, .awselectMem w a al, x => .awselect w x a al
  | _, _, .awselectAddr w m al, x => .awselect w m x al
  | _, _, .awstoreMem w a v al, x => .awstore w x a v al
  | _, _, .awstoreAddr w m v al, x => .awstore w m x v al
  | _, _, .awstoreValue w m a al, x => .awstore w m a x al

theorem Frame.congr {n : Nat} {s t : Ty} (f : Frame n s t) (a b : Expr n s)
    (ρ : Env n) (h : a.eval ρ = b.eval ρ) : (f.plug a).eval ρ = (f.plug b).eval ρ := by
  cases f <;> simp only [plug, Expr.eval, h]

/-- Premises remain about the original accesses even when those terms disappear. -/
inductive Derivation (n : Nat) : {s : Ty} → Condition n → Expr n s → Expr n s → Prop where
  | rule {s P} {t u : Expr n s} : RuleStep n P t u → Derivation n P t u
  | refl {s} (t : Expr n s) : Derivation n (fun _ => True) t t
  | under {s t P} {a b : Expr n s} (f : Frame n s t) :
      Derivation n P a b → Derivation n P (f.plug a) (f.plug b)
  | underIteThen {s P} {a b : Expr n s} (c : Expr n .bool) (e : Expr n s) :
      Derivation n P a b →
      Derivation n (fun ρ => c.eval ρ = true → P ρ) (.ite c a e) (.ite c b e)
  | underIteElse {s P} {a b : Expr n s} (c : Expr n .bool) (t : Expr n s) :
      Derivation n P a b →
      Derivation n (fun ρ => c.eval ρ = false → P ρ) (.ite c t a) (.ite c t b)
  | trans {s P Q} {a b c : Expr n s} :
      Derivation n P a b → Derivation n Q b c → Derivation n (fun ρ => P ρ ∧ Q ρ) a c
  | assuming {s P Q} {a b : Expr n s} :
      (∀ ρ, Q ρ → P ρ) → Derivation n P a b → Derivation n Q a b

theorem derivation_sound {n : Nat} {s : Ty} {P : Condition n} {t u : Expr n s}
    (d : Derivation n P t u) (ρ : Env n) (hP : P ρ) : t.eval ρ = u.eval ρ := by
  induction d with
  | rule step => exact rule_sound step ρ hP
  | refl => rfl
  | under f d ih => exact f.congr _ _ ρ (ih hP)
  | underIteThen c e d ih =>
    by_cases hc : c.eval ρ = true
    · simp only [Expr.eval, hc, ↓reduceIte]
      exact ih (hP hc)
    · simp [Expr.eval, hc]
  | underIteElse c t d ih =>
    by_cases hc : c.eval ρ = false
    · simp only [Expr.eval, hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (hP hc)
    · have ht : c.eval ρ = true := by cases h : c.eval ρ <;> simp_all
      simp [Expr.eval, ht]
  | trans d₁ d₂ ih₁ ih₂ => exact (ih₁ hP.1).trans (ih₂ hP.2)
  | assuming implication d ih => exact ih (implication ρ hP)

/-- Concrete production-facing instantiation of the generic footprint rule.
The two layout equations and range conditions are firing premises; hreg is
an external registry invariant. Shadow memories are not in this interface. -/
theorem Derivation.skipPlacedObjects {n : Nat} (A B : Obj n)
    (hreg : RegistryDisjoint A B) (w r : Width n) (m : Expr n .memory)
    (baseA baseB a b : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) :
    Derivation n
      (fun ρ => layout baseA A.base ρ ∧ layout baseB B.base ρ ∧
        aInb A baseA a w ρ ∧ aInb B baseB b r ρ)
      (.wselect r (.wstore w m a v) b) (.wselect r m b) := by
  apply Derivation.assuming (P := fun ρ =>
    inFootprint w a (fun _ => A.contains) ρ ∧
    inFootprint r b (fun _ => B.contains) ρ ∧
    (∀ x, A.contains x → B.contains x → False))
  · intro ρ h
    have hla : baseA.eval ρ = A.base := h.1
    have hlb : baseB.eval ρ = B.base := h.2.1
    have ha : rangeCond A.base (a.eval ρ) A.size w.bytes := by
      simpa only [aInb, hla] using h.2.2.1
    have hb : rangeCond B.base (b.eval ρ) B.size r.bytes := by
      simpa only [aInb, hlb] using h.2.2.2
    refine ⟨?_, ?_, hreg.footprints⟩
    · apply A.span_contained
      apply (rangeCond_iff_inBounds A _ _ w.positive ?_).mp ha
      have := hreg.1; unfold Obj.fits at this; omega
    · apply B.span_contained
      apply (rangeCond_iff_inBounds B _ _ r.positive ?_).mp hb
      have := hreg.2.1; unfold Obj.fits at this; omega
  · exact .rule (.skipObjects w r m a b v (fun _ => A.contains) (fun _ => B.contains))

/-- The requested commuting diagram for every finite, context-closed derivation. -/
theorem compiled_rewrite_sound {n : Nat} {s : Ty} {P : Condition n} {t u : Expr n s}
    (d : Derivation n P t u) (ρ : Env n) (hP : P ρ) :
    (compile t).eval ρ = (compile u).eval ρ := by
  rw [compile_correct, compile_correct]
  exact derivation_sound d ρ hP

end SeaM
