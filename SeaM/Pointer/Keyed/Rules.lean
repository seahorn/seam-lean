-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Keyed.Syntax

namespace SeaM.Pointer

/-- A decided copy hit reads the source snapshot at the translated byte key. -/
theorem KeyedMemory.copy_hit {n : Nat} {α : Type} (md ms : KeyedMemory n α)
    (d s len q : Address n) (h : inRange d len q) :
    copy md ms d s len q = ms (s + (q-d)) := by simp [copy, h]

theorem KeyedMemory.copy_skip {n : Nat} {α : Type} (md ms : KeyedMemory n α)
    (d s len q : Address n) (h : ¬ inRange d len q) :
    copy md ms d s len q = md q := by simp [copy, h]

theorem KeyedMemory.copy_zero {n : Nat} {α : Type} (md ms : KeyedMemory n α)
    (d s : Address n) : copy md ms d s 0 = md := by
  funext q
  simp [copy]

/-- Whole-cell stores at the same key retain only the newest value. -/
theorem KeyedMemory.store_absorb {n : Nat} {α : Type} (m : KeyedMemory n α)
    (p : Address n) (v w : α) : store (store m p v) p w = store m p w := by
  funext q
  by_cases h : q = p <;> simp [store, h]

theorem KeyedMemory.join_same {n : Nat} {α : Type} (m : KeyedMemory n α)
    (c : Bool) : join c m m = m := by
  funext q
  cases c <;> rfl

/-- Compiled hit under an explicit source-level membership fact. No decision
procedure, A-INB premise extraction or metadata conclusion is implied. -/
theorem KeyedExpr.copy_hit_compiled {n : Nat} (md ms : KeyedExpr n)
    (d s : Term n .ptr) (len : Term n (.bv n)) (key : Target n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (h : inRange (d.eval ρ).addr (len.eval ρ) (key.eval σ)) :
    ((KeyedExpr.copy md ms d s len).compileRead key).eval σ (eraseKeyedEnv κ) =
      (ms.compileRead (.add (pointerScalar s) (.sub key (pointerScalar d)))).eval σ
        (eraseKeyedEnv κ) := by
  rw [KeyedExpr.compileRead_correct _ _ ρ σ hρ κ,
    KeyedExpr.compileRead_correct _ _ ρ σ hρ κ]
  simp only [KeyedExpr.eval, KeyedMemory.copy_hit _ _ _ _ _ _ h,
    Target.eval, pointerScalar_correct _ ρ σ hρ]

theorem KeyedExpr.copy_skip_compiled {n : Nat} (md ms : KeyedExpr n)
    (d s : Term n .ptr) (len : Term n (.bv n)) (key : Target n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (h : ¬ inRange (d.eval ρ).addr (len.eval ρ) (key.eval σ)) :
    ((KeyedExpr.copy md ms d s len).compileRead key).eval σ (eraseKeyedEnv κ) =
      (md.compileRead key).eval σ (eraseKeyedEnv κ) := by
  rw [KeyedExpr.compileRead_correct _ _ ρ σ hρ κ,
    KeyedExpr.compileRead_correct _ _ ρ σ hρ κ]
  simp only [KeyedExpr.eval, KeyedMemory.copy_skip _ _ _ _ _ _ h]

theorem KeyedExpr.copy_zero_compiled {n : Nat} (md ms : KeyedExpr n)
    (d s : Term n .ptr) (key : Target n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    ((KeyedExpr.copy md ms d s (.bv 0)).compileRead key).eval σ (eraseKeyedEnv κ) =
      (md.compileRead key).eval σ (eraseKeyedEnv κ) := by
  apply KeyedExpr.rewrite_read (P := fun _ _ => True) _ _ _ key ρ σ hρ κ trivial
  intro ρ κ _ q
  simp [KeyedExpr.eval, Term.eval, KeyedMemory.copy, inRange]

theorem KeyedExpr.store_absorb_compiled {n : Nat} (m : KeyedExpr n)
    (p v w : Term n .ptr) (key : Target n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    ((KeyedExpr.store (.store m p v) p w).compileRead key).eval σ (eraseKeyedEnv κ) =
      ((KeyedExpr.store m p w).compileRead key).eval σ (eraseKeyedEnv κ) := by
  apply KeyedExpr.rewrite_read (P := fun _ _ => True) _ _ _ key ρ σ hρ κ trivial
  intro ρ κ _ q
  simp only [KeyedExpr.eval, KeyedMemory.store_absorb]

theorem KeyedExpr.join_same_compiled {n : Nat} (m : KeyedExpr n)
    (c : Term n .bool) (key : Target n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    ((KeyedExpr.ite c m m).compileRead key).eval σ (eraseKeyedEnv κ) =
      (m.compileRead key).eval σ (eraseKeyedEnv κ) := by
  apply KeyedExpr.rewrite_read (P := fun _ _ => True) _ _ _ key ρ σ hρ κ trivial
  intro ρ κ _ q
  simp only [KeyedExpr.eval, KeyedMemory.join_same]

end SeaM.Pointer
