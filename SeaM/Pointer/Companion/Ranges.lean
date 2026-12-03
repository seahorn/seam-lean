-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Wide

namespace SeaM.Pointer

/-- Logical builders used by range compilation depend on an address's value,
not its spelling. This property is not true of every memoryBuild argument. -/
def CompanionTarget.Substitutive {n : Nat}
    (r : Target n (.bv n) → CompanionTarget n (.bv 8)) (σ : Env n) (κ : KeyedTargetEnv n) : Prop :=
  ∀ j, (r j).eval σ κ = (memoryBuild r).eval σ κ (j.eval σ)

theorem CompanionTarget.setRead_substitutive {n : Nat} (m : CompanionTarget n .memory)
    (d l : CompanionTarget n (.bv n)) (v : CompanionTarget n (.bv 8))
    (σ : Env n) (κ : KeyedTargetEnv n) : Substitutive (setRead m d l v) σ κ := by
  intro j
  simp only [eval, setRead_eval, Target.eval]

theorem CompanionTarget.copyRead_substitutive {n : Nat} (md ms : CompanionTarget n .memory)
    (d s l : CompanionTarget n (.bv n)) (σ : Env n) (κ : KeyedTargetEnv n) :
    Substitutive (copyRead md ms d s l) σ κ := by
  intro j
  simp only [eval, copyRead_eval, Target.eval]

theorem CompanionTarget.havocRead_substitutive {n : Nat} (m h : CompanionTarget n .memory)
    (d l : CompanionTarget n (.bv n)) (σ : Env n) (κ : KeyedTargetEnv n) :
    Substitutive (havocRead m h d l) σ κ := by
  intro j
  simp only [eval, havocRead_eval, Target.eval]

namespace CompanionExpr

theorem set_read {n : Nat} (m : CompanionExpr n .memory) (d a : CompanionExpr n .ptr)
    (l : CompanionExpr n (.bv n)) (v : CompanionExpr n (.bv 8)) (ρ : Environment n) (κ : KeyedEnv n) :
    (select (mset m d l v) a).eval ρ κ =
      if inRange (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr
      then v.eval ρ κ else (select m a).eval ρ κ := rfl

theorem copy_read {n : Nat} (md ms : CompanionExpr n .memory) (d s a : CompanionExpr n .ptr)
    (l : CompanionExpr n (.bv n)) (ρ : Environment n) (κ : KeyedEnv n) :
    (select (mcopy md ms d s l) a).eval ρ κ =
      if inRange (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr
      then ms.eval ρ κ ((s.eval ρ κ).addr + ((a.eval ρ κ).addr - (d.eval ρ κ).addr))
      else (select md a).eval ρ κ := rfl

theorem havoc_read {n : Nat} (m h : CompanionExpr n .memory) (d a : CompanionExpr n .ptr)
    (l : CompanionExpr n (.bv n)) (ρ : Environment n) (κ : KeyedEnv n) :
    (select (mhavoc m h d l) a).eval ρ κ =
      if inRange (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr
      then (select h a).eval ρ κ else (select m a).eval ρ κ := rfl

/-- An exact-mode destination uses the loaded data bits, even for a stale candidate. -/
theorem copy_exact_destination {n : Nat} (md ms : CompanionExpr n .memory)
    (km : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (src : CompanionExpr n .ptr) (len : CompanionExpr n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) :
    (mcopy md ms (exactLoad km key bits) src len).eval ρ κ =
      rangeCopy (md.eval ρ κ) (ms.eval ρ κ) (bits.eval ρ) (src.eval ρ κ).addr (len.eval ρ κ) := by
  simp only [eval, exact_address]

theorem copy_exact_source {n : Nat} (md ms : CompanionExpr n .memory)
    (km : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (dst : CompanionExpr n .ptr) (len : CompanionExpr n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) :
    (mcopy md ms dst (exactLoad km key bits) len).eval ρ κ =
      rangeCopy (md.eval ρ κ) (ms.eval ρ κ) (dst.eval ρ κ).addr (bits.eval ρ) (len.eval ρ κ) := by
  simp only [eval, exact_address]

theorem set_wide_hit {n : Nat} (r : Width n) (m : CompanionExpr n .memory)
    (d a : CompanionExpr n .ptr) (l : CompanionExpr n (.bv n))
    (v : CompanionExpr n (.bv 8)) (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (h : RangeContains (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr r.bytes) :
    (wselect r (mset m d l v) a al).eval ρ κ = packLE (fun _ => v.eval ρ κ) r.bytes :=
  wide_set_hit _ _ _ _ _ _ h

theorem copy_wide_hit {n : Nat} (r : Width n) (md ms : CompanionExpr n .memory)
    (d s a : CompanionExpr n .ptr) (l : CompanionExpr n (.bv n))
    (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (h : RangeContains (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr r.bytes) :
    (wselect r (mcopy md ms d s l) a al).eval ρ κ =
      readWide (ms.eval ρ κ) ((s.eval ρ κ).addr + ((a.eval ρ κ).addr - (d.eval ρ κ).addr)) r.bytes :=
  wide_copy_hit _ _ _ _ _ _ _ h

theorem havoc_wide_hit {n : Nat} (r : Width n) (m hmem : CompanionExpr n .memory)
    (d a : CompanionExpr n .ptr) (l : CompanionExpr n (.bv n))
    (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (h : RangeContains (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr r.bytes) :
    (wselect r (mhavoc m hmem d l) a al).eval ρ κ = (wselect r hmem a al).eval ρ κ :=
  wide_havoc_hit _ _ _ _ _ _ h

theorem set_wide_skip {n : Nat} (r : Width n) (m : CompanionExpr n .memory)
    (d a : CompanionExpr n .ptr) (l : CompanionExpr n (.bv n))
    (v : CompanionExpr n (.bv 8)) (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (h : RangeDisjoint (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr r.bytes) :
    (wselect r (mset m d l v) a al).eval ρ κ = (wselect r m a al).eval ρ κ :=
  wide_set_skip _ _ _ _ _ _ h

theorem copy_wide_skip {n : Nat} (r : Width n) (md ms : CompanionExpr n .memory)
    (d s a : CompanionExpr n .ptr) (l : CompanionExpr n (.bv n))
    (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (h : RangeDisjoint (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr r.bytes) :
    (wselect r (mcopy md ms d s l) a al).eval ρ κ = (wselect r md a al).eval ρ κ :=
  wide_copy_skip _ _ _ _ _ _ _ h

theorem havoc_wide_skip {n : Nat} (r : Width n) (m hmem : CompanionExpr n .memory)
    (d a : CompanionExpr n .ptr) (l : CompanionExpr n (.bv n))
    (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (h : RangeDisjoint (d.eval ρ κ).addr (l.eval ρ κ) (a.eval ρ κ).addr r.bytes) :
    (wselect r (mhavoc m hmem d l) a al).eval ρ κ = (wselect r m a al).eval ρ κ :=
  wide_havoc_skip _ _ _ _ _ _ h

end CompanionExpr
end SeaM.Pointer
