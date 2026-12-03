-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Keyed.Syntax

namespace SeaM.Pointer.KeyedExamples

/-- Root arrays and scalar source variables have separate environments. -/
def scalarEnv : Environment 8
  | .bool, _ => true
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def cells : KeyedEnv 8 := fun _ key => ⟨key, 0, some key.toNat⟩
def addr (k : Nat) : Term 8 .ptr := .fromBits (.bv (BitVec.ofNat 8 k))

theorem store_hit_compiled {n : Nat} (m : KeyedExpr n) (p v : Term n .ptr)
    (ρ : Environment n) (κ : KeyedEnv n) :
    ((KeyedExpr.store m p v).compileRead (pointerScalar p)).eval (eraseEnv ρ) (eraseKeyedEnv κ) =
      (v.eval ρ).addr := by
  rw [KeyedExpr.read_correct _ _ ρ _ (eraseEnv_related ρ)]
  simp [KeyedExpr.eval, KeyedMemory.store]

/-- A root array is copied as a snapshot, not modified in place during the copy. -/
def overlapCopy : KeyedExpr 8 :=
  .copy (.var 0) (.var 0) (addr 1) (addr 0) (.bv 2)

theorem overlap_copy_source :
    (overlapCopy.eval scalarEnv cells 2).addr = 1 := by decide

theorem overlap_copy_compiled :
    (overlapCopy.compileRead (pointerScalar (addr 2))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 1 := by
  rw [KeyedExpr.read_correct _ _ scalarEnv _ (eraseEnv_related scalarEnv)]
  exact overlap_copy_source

/-- Adjacent full pointer cells stay independent after compilation. -/
theorem adjacent_cell_compiled :
    ((KeyedExpr.store (.var 0) (addr 0) (addr 99)).compileRead (pointerScalar (addr 1))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 1 := by
  rw [KeyedExpr.read_correct _ _ scalarEnv _ (eraseEnv_related scalarEnv)]
  decide

/-- Joins select an entire keyed memory using the existing Boolean expression. -/
theorem joined_store_compiled (c : Term 8 .bool) (ρ : Environment 8) :
    ((KeyedExpr.ite c (.store (.var 0) (addr 0) (addr 7))
      (.store (.var 0) (addr 0) (addr 9))).compileRead (pointerScalar (addr 0))).eval
      (eraseEnv ρ) (eraseKeyedEnv cells) = if c.eval ρ then 7 else 9 := by
  rw [KeyedExpr.read_correct _ _ ρ _ (eraseEnv_related ρ)]
  cases hc : c.eval ρ <;>
    simp [KeyedExpr.eval, KeyedMemory.join, KeyedMemory.store, addr, Term.eval, hc]

/-- Lifting a target model preserves addresses but does not recover stored metadata. -/
theorem lifted_metadata_differs :
    (liftKeyedEnv (eraseKeyedEnv cells) 0 2).metadata ≠ (cells 0 2).metadata := by decide

theorem lifted_address_matches :
    (liftKeyedEnv (eraseKeyedEnv cells) 0 2).addr = (cells 0 2).addr := by decide

/-- Deliberately wrong forward in-place reading of the two-cell copy. -/
def forwardInPlace : KeyedMemory 8 (Value 8) :=
  let first := KeyedMemory.store (cells 0) 1 (cells 0 0)
  KeyedMemory.store first 2 (first 1)

theorem snapshot_differs_from_in_place :
    (overlapCopy.eval scalarEnv cells 2).addr ≠ (forwardInPlace 2).addr := by decide

def namedCells : KeyedEnv 8 := fun name key => fromRaw (key + BitVec.ofNat 8 (100*name))
def wrapCopy : KeyedExpr 8 := .copy (.var 0) (.var 1) (addr 255) (addr 10) (.bv 2)

theorem wrap_copy_hits_zero : (wrapCopy.eval scalarEnv namedCells 0).addr = 111 := by decide
theorem wrap_copy_skips_one : (wrapCopy.eval scalarEnv namedCells 1).addr = 1 := by decide

theorem wrap_copy_compiled :
    (wrapCopy.compileRead (pointerScalar (addr 0))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv namedCells) = 111 := by
  rw [KeyedExpr.read_correct _ _ scalarEnv _ (eraseEnv_related scalarEnv)]
  exact wrap_copy_hits_zero

theorem self_copy_identity {n : Nat} (m : KeyedMemory n (Value n)) (d len : Address n) :
    KeyedMemory.copy m m d d len = m := by
  funext q
  simp [KeyedMemory.copy, BitVec.add_comm d, BitVec.sub_add_cancel]

theorem self_copy_compiled {n : Nat} (m : KeyedExpr n) (d : Term n .ptr)
    (len : Term n (.bv n)) (key : Target n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    ((KeyedExpr.copy m m d d len).compileRead key).eval σ (eraseKeyedEnv κ) =
      (m.compileRead key).eval σ (eraseKeyedEnv κ) := by
  apply KeyedExpr.rewrite_read (P := fun _ _ => True) _ _ _ key ρ σ hρ κ trivial
  intro ρ κ _ q
  simp only [KeyedExpr.eval, self_copy_identity]

end SeaM.Pointer.KeyedExamples
