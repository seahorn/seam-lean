-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Load

namespace SeaM.Pointer.CompanionExpr

/-- Push comparison through the exact-mode guard without assuming it passes. -/
theorem ptrEq_exactLoad_ite {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (CompanionExpr.ptrEq (exactLoad m key bits) q).eval ρ κ =
      (CompanionExpr.ite (guard m key bits) (.ptrEq (.read m key) q)
        (.ptrEq (.fromBits (.bvTerm bits)) q)).eval ρ κ := by
  cases hg : (guard m key bits).eval ρ κ <;> simp [exactLoad, eval, hg]

theorem diff_exactLoad_ite {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (CompanionExpr.diff (exactLoad m key bits) q).eval ρ κ =
      (CompanionExpr.ite (guard m key bits) (.diff (.read m key) q)
        (.diff (.fromBits (.bvTerm bits)) q)).eval ρ κ := by
  cases hg : (guard m key bits).eval ρ κ <;> simp [exactLoad, eval, hg]

/-- The guard changes available structure, never the comparison's address value. -/
theorem ptrEq_exactLoad_is_bits {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (CompanionExpr.ptrEq (exactLoad m key bits) q).compile.eval σ (eraseKeyedEnv κ) =
      ((bitsScalar bits).eval σ == q.compile.eval σ (eraseKeyedEnv κ)) := by
  change ((exactLoad m key bits).compile.eval σ (eraseKeyedEnv κ) == _) = _
  rw [exact_compiled m key bits ρ σ hρ κ]

theorem diff_exactLoad_is_bits {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (CompanionExpr.diff (exactLoad m key bits) q).compile.eval σ (eraseKeyedEnv κ) =
      (bitsScalar bits).eval σ - q.compile.eval σ (eraseKeyedEnv κ) := by
  change (exactLoad m key bits).compile.eval σ (eraseKeyedEnv κ) - _ = _
  rw [exact_compiled m key bits ρ σ hρ κ]

/-- A passing guard allows the loaded record to be replaced by its cell in a
program comparison. No provenance premise is manufactured by this step. -/
theorem exact_ptrEq_cell {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (κ : KeyedEnv n) (hg : (guard m key bits).eval ρ κ = true) :
    (CompanionExpr.ptrEq (exactLoad m key bits) q).eval ρ κ =
      (CompanionExpr.ptrEq (.read m key) q).eval ρ κ := by
  change Pointer.ptrEq ((exactLoad m key bits).eval ρ κ) (q.eval ρ κ) = _
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

theorem exact_diff_cell {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (κ : KeyedEnv n) (hg : (guard m key bits).eval ρ κ = true) :
    (CompanionExpr.diff (exactLoad m key bits) q).eval ρ κ =
      (CompanionExpr.diff (.read m key) q).eval ρ κ := by
  change ((exactLoad m key bits).eval ρ κ).addr - (q.eval ρ κ).addr = _
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

theorem exact_ptrEq_cell_compiled {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (hg : (guard m key bits).eval ρ κ = true) :
    (CompanionExpr.ptrEq (exactLoad m key bits) q).compile.eval σ (eraseKeyedEnv κ) =
      (CompanionExpr.ptrEq (.read m key) q).compile.eval σ (eraseKeyedEnv κ) := by
  rw [compile_correct _ ρ σ hρ κ, compile_correct _ ρ σ hρ κ]
  exact exact_ptrEq_cell m key bits q ρ κ hg

theorem exact_diff_cell_compiled {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (hg : (guard m key bits).eval ρ κ = true) :
    (CompanionExpr.diff (exactLoad m key bits) q).compile.eval σ (eraseKeyedEnv κ) =
      (CompanionExpr.diff (.read m key) q).compile.eval σ (eraseKeyedEnv κ) := by
  rw [compile_correct _ ρ σ hρ κ, compile_correct _ ρ σ hρ κ]
  exact exact_diff_cell m key bits q ρ κ hg

/-- Object separation is supplied by the registry and actual cell bounds,
not inferred from a pointer record's base or metadata. -/
theorem ptrEq_objects {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (p q : CompanionExpr n .ptr) (ρ : Environment n) (κ : KeyedEnv n)
    (hp : rangeCond A.base (p.eval ρ κ).addr A.size 1)
    (hq : rangeCond B.base (q.eval ρ κ).addr B.size 1) :
    (CompanionExpr.ptrEq p q).eval ρ κ = false := by
  have hs := separate_of_rangeCond A B (p.eval ρ κ).addr (q.eval ρ κ).addr
    (Width.one n) (Width.one n) hreg hp hq
  have hn : (p.eval ρ κ).addr ≠ (q.eval ρ κ).addr := by
    intro he
    have hx := hs 0 (by simp [Width.one])
    simp [Width.one, distance, he] at hx
  exact beq_eq_false_iff_ne.mpr hn

/-- A future access-address consumer instance, requiring both access bounds.
Production restricts cmp.diff-base to access comparisons; this is not an
unrestricted program-comparison rule. -/
theorem exact_ptrEq_objects_compiled {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (q : CompanionExpr n .ptr) (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ)
    (κ : KeyedEnv n) (hg : (guard m key bits).eval ρ κ = true)
    (hp : rangeCond A.base (m.eval ρ κ (key.eval ρ).addr).addr A.size 1)
    (hq : rangeCond B.base (q.eval ρ κ).addr B.size 1) :
    (CompanionExpr.ptrEq (exactLoad m key bits) q).compile.eval σ (eraseKeyedEnv κ) = false := by
  rw [compile_correct _ ρ σ hρ κ]
  change (CompanionExpr.ptrEq (exactLoad m key bits) q).eval ρ κ = false
  rw [exact_ptrEq_cell m key bits q ρ κ hg]
  exact ptrEq_objects A B hreg (.read m key) q ρ κ hp hq

end SeaM.Pointer.CompanionExpr
