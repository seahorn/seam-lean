-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Keyed.Memory

namespace SeaM.Pointer

/-- A separate whole-cell source layer. Scalar operands are existing Terms;
reads of this layer are not recursively embedded into those Terms. -/
inductive KeyedExpr (n : Nat) where
  | var (name : Nat)
  | const (v : Term n .ptr)
  | store (m : KeyedExpr n) (key value : Term n .ptr)
  | copy (dst src : KeyedExpr n) (d s : Term n .ptr) (len : Term n (.bv n))
  | ite (c : Term n .bool) (t e : KeyedExpr n)

abbrev KeyedEnv (n : Nat) := Nat → KeyedMemory n (Value n)
abbrev KeyedTargetEnv (n : Nat) := Nat → KeyedMemory n (Address n)

def eraseKeyedEnv {n : Nat} (κ : KeyedEnv n) : KeyedTargetEnv n :=
  fun name => KeyedMemory.map Value.addr (κ name)

def KeyedExpr.eval {n : Nat} (ρ : Environment n) (κ : KeyedEnv n) :
    KeyedExpr n → KeyedMemory n (Value n)
  | .var name => κ name
  | .const v => fun _ => v.eval ρ
  | .store m key value => KeyedMemory.store (m.eval ρ κ) (key.eval ρ).addr (value.eval ρ)
  | .copy md ms d s len => KeyedMemory.copy (md.eval ρ κ) (ms.eval ρ κ)
      (d.eval ρ).addr (s.eval ρ).addr (len.eval ρ)
  | .ite c t e => KeyedMemory.join (c.eval ρ) (t.eval ρ κ) (e.eval ρ κ)

/-- Scalar array-theory target: only reads of root arrays remain. Store, copy
and array joins compile to scalar ITEs. It shares Env with the byte Target
but has no serialization or compileObservation connection. -/
inductive KeyedReadTarget (n : Nat) where
  | scalar (value : Target n (.bv n))
  | read (name : Nat) (key : Target n (.bv n))
  | ite (cond : Target n .bool) (t e : KeyedReadTarget n)

def KeyedReadTarget.eval {n : Nat} (σ : Env n) (κ : KeyedTargetEnv n) :
    KeyedReadTarget n → Address n
  | .scalar v => v.eval σ
  | .read name key => κ name (key.eval σ)
  | .ite c t e => if c.eval σ then t.eval σ κ else e.eval σ κ

def pointerScalar {n : Nat} (p : Term n .ptr) : Target n (.bv n) := p.erase.expand.lower
def booleanScalar {n : Nat} (p : Term n .bool) : Target n .bool := p.erase.expand.lower
def bitsScalar {n bits : Nat} (p : Term n (.bv bits)) : Target n (.bv bits) := p.erase.expand.lower

theorem pointerScalar_correct {n : Nat} (p : Term n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    (pointerScalar p).eval σ = (p.eval ρ).addr :=
  p.compile_correct_related _ rfl ρ σ hρ

theorem booleanScalar_correct {n : Nat} (p : Term n .bool)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    (booleanScalar p).eval σ = p.eval ρ :=
  p.compile_correct_related _ rfl ρ σ hρ

theorem bitsScalar_correct {n bits : Nat} (p : Term n (.bv bits))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    (bitsScalar p).eval σ = p.eval ρ :=
  p.compile_correct_related _ rfl ρ σ hρ

/-- Pointwise elimination of keyed updates. Copy retains the source snapshot. -/
def KeyedExpr.compileRead {n : Nat} : KeyedExpr n → Target n (.bv n) → KeyedReadTarget n
  | .var name, key => .read name key
  | .const value, _ => .scalar (pointerScalar value)
  | .store m p v, key => .ite (.eq key (pointerScalar p))
      (.scalar (pointerScalar v)) (m.compileRead key)
  | .copy md ms d s len, key =>
      let delta := Target.sub key (pointerScalar d)
      .ite (.ult delta (bitsScalar len))
        (ms.compileRead (.add (pointerScalar s) delta)) (md.compileRead key)
  | .ite c t e, key => .ite (booleanScalar c) (t.compileRead key) (e.compileRead key)

/-- Source-to-array observation theorem under any related scalar environment.
Cells are whole: no byte overlap is modeled. -/
theorem KeyedExpr.compileRead_correct {n : Nat} (m : KeyedExpr n)
    (key : Target n (.bv n)) (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ)
    (κ : KeyedEnv n) :
    (m.compileRead key).eval σ (eraseKeyedEnv κ) = (m.eval ρ κ (key.eval σ)).addr := by
  induction m generalizing key with
  | var name => rfl
  | const v => exact pointerScalar_correct v ρ σ hρ
  | store m p v ih =>
      simp only [compileRead, KeyedReadTarget.eval, Target.eval, pointerScalar_correct _ ρ σ hρ,
        ih, KeyedExpr.eval, KeyedMemory.store]
      split <;> simp_all
  | copy md ms d s len ihd ihs =>
      simp only [compileRead, KeyedReadTarget.eval, Target.eval, pointerScalar_correct _ ρ σ hρ,
        bitsScalar_correct _ ρ σ hρ, ihd, ihs, KeyedExpr.eval, KeyedMemory.copy, inRange, distance]
      by_cases hc : (key.eval σ - (d.eval ρ).addr).toNat < (len.eval ρ).toNat
      · simp only [hc, decide_true, ↓reduceIte]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
  | ite c t e iht ihe =>
      simp only [compileRead, KeyedReadTarget.eval, booleanScalar_correct _ ρ σ hρ,
        iht, ihe, KeyedExpr.eval, KeyedMemory.join]
      split <;> rfl

/-- An actual typed address read uses the same compilation theorem. -/
theorem KeyedExpr.read_correct {n : Nat} (m : KeyedExpr n) (p : Term n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (m.compileRead (pointerScalar p)).eval σ (eraseKeyedEnv κ) =
      (m.eval ρ κ (p.eval ρ).addr).addr := by
  simpa only [pointerScalar_correct _ ρ σ hρ] using
    m.compileRead_correct (pointerScalar p) ρ σ hρ κ

/-- Lift arbitrary target cells with no metadata. Keys and address values stay fixed. -/
def liftKeyedEnv {n : Nat} (κ : KeyedTargetEnv n) : KeyedEnv n :=
  fun name key => fromRaw (κ name key)

@[simp] theorem erase_liftKeyedEnv {n : Nat} (κ : KeyedTargetEnv n) :
    eraseKeyedEnv (liftKeyedEnv κ) = κ := by
  funext name key
  simp [eraseKeyedEnv, liftKeyedEnv, KeyedMemory.map]

/-- Address-valued read equality has both model directions. This theorem includes
no external metadata, frontend or A-PTRINT assumptions. -/
theorem KeyedExpr.read_sat_iff {n : Nat} (m : KeyedExpr n) (p : Term n .ptr)
    (bits : Term n (.bv n)) :
    (∃ ρ κ, (m.eval ρ κ (p.eval ρ).addr).addr = bits.eval ρ) ↔
      (∃ σ κ, (m.compileRead (pointerScalar p)).eval σ κ = (bitsScalar bits).eval σ) := by
  constructor
  · rintro ⟨ρ, κ, h⟩
    refine ⟨eraseEnv ρ, eraseKeyedEnv κ, ?_⟩
    rw [m.read_correct p ρ _ (eraseEnv_related ρ) κ,
      bitsScalar_correct bits ρ _ (eraseEnv_related ρ)]
    exact h
  · rintro ⟨σ, κ, h⟩
    refine ⟨liftEnv σ, liftKeyedEnv κ, ?_⟩
    have hc := m.read_correct p (liftEnv σ) σ (liftEnv_related σ) (liftKeyedEnv κ)
    rw [erase_liftKeyedEnv] at hc
    rw [hc, bitsScalar_correct bits _ σ (liftEnv_related σ)] at h
    exact h

/-- A conditional whole-cell rewrite transports to every compiled read.
The predicate belongs to source environments and is not inferred by compilation. -/
theorem KeyedExpr.rewrite_read {n : Nat} {P : Environment n → KeyedEnv n → Prop}
    (a b : KeyedExpr n)
    (h : ∀ ρ κ, P ρ κ → ∀ key, (a.eval ρ κ key).addr = (b.eval ρ κ key).addr)
    (key : Target n (.bv n)) (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ)
    (κ : KeyedEnv n) (hp : P ρ κ) :
    (a.compileRead key).eval σ (eraseKeyedEnv κ) =
      (b.compileRead key).eval σ (eraseKeyedEnv κ) := by
  rw [a.compileRead_correct key ρ σ hρ κ, b.compileRead_correct key ρ σ hρ κ]
  exact h ρ κ hp _

/-- The one-load check-mode query: a path condition and a failed address guard.
The context is scalar-only; it imposes no extra constraints on keyed roots. -/
theorem KeyedExpr.read_violation_sat_iff {n : Nat} (g : Term n .bool)
    (m : KeyedExpr n) (p : Term n .ptr) (bits : Term n (.bv n)) :
    (∃ ρ κ, g.eval ρ = true ∧ (m.eval ρ κ (p.eval ρ).addr).addr ≠ bits.eval ρ) ↔
      (∃ σ κ, (booleanScalar g).eval σ = true ∧
        (m.compileRead (pointerScalar p)).eval σ κ ≠ (bitsScalar bits).eval σ) := by
  constructor
  · rintro ⟨ρ, κ, hg, h⟩
    refine ⟨eraseEnv ρ, eraseKeyedEnv κ, ?_, ?_⟩
    · rwa [booleanScalar_correct g ρ _ (eraseEnv_related ρ)]
    · rwa [m.read_correct p ρ _ (eraseEnv_related ρ) κ,
        bitsScalar_correct bits ρ _ (eraseEnv_related ρ)]
  · rintro ⟨σ, κ, hg, h⟩
    refine ⟨liftEnv σ, liftKeyedEnv κ, ?_, ?_⟩
    · rwa [booleanScalar_correct g _ σ (liftEnv_related σ)] at hg
    · have hc := m.read_correct p (liftEnv σ) σ (liftEnv_related σ) (liftKeyedEnv κ)
      rw [erase_liftKeyedEnv] at hc
      rwa [hc, bitsScalar_correct bits _ σ (liftEnv_related σ)] at h

end SeaM.Pointer
