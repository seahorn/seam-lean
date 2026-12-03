-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Keyed.Memory

namespace SeaM.Pointer.CompanionExamples

def env : Environment 8
  | .bool, _ => false
  | .bv w, _ => BitVec.ofNat w 7
  | .ptr, _ => ⟨3, 4, some 9⟩
  | .memory, _ => fun _ => 0

theorem exact_compiled {n : Nat} (p : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) :
    (Term.ite (.eq (.toBits p) bits) p (.fromBits bits)).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.fromBits bits).erase.expand.lower.eval (eraseEnv ρ) :=
  (Term.companion_exact p bits).compiled _ _ rfl rfl ρ (eraseEnv ρ)
    (eraseEnv_related ρ) trivial

theorem assumed_compiled {n : Nat} (p : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (h : PtrIntAgreement p bits ρ) :
    p.erase.expand.lower.eval (eraseEnv ρ) =
      (Term.fromBits bits).erase.expand.lower.eval (eraseEnv ρ) :=
  (Term.companion_assume p bits).compiled _ _ rfl rfl ρ (eraseEnv ρ)
    (eraseEnv_related ρ) h

/-- Passing the guard does not establish agreement of pointer metadata. -/
theorem matching_address_not_metadata :
    PtrIntAgreement (.var .ptr 0) (.bv 7) env ∧
    (Term.var .ptr 0 : Term 8 .ptr).eval env ≠
      (Term.fromBits (.bv 7) : Term 8 .ptr).eval env := by
  constructor
  · rfl
  · decide

/-- Dropping the guard without A-PTRINT changes the address for stale cells. -/
theorem stale_candidate :
    ((Term.var .ptr 0 : Term 8 .ptr).eval env).addr ≠
      ((Term.fromBits (.bv 8) : Term 8 .ptr).eval env).addr := by decide

/-- Whole 16-bit keyed cells at adjacent addresses remain independent. -/
theorem adjacent_cells (m : KeyedMemory 8 (BitVec 16)) :
    KeyedMemory.store m 0 0x1234 1 = m 1 :=
  KeyedMemory.store_skip m 0 1 0x1234 (by decide)

/-- Copy reads the source snapshot even when source and destination overlap. -/
theorem copy_snapshot :
    KeyedMemory.copy (fun a : Address 8 => a) (fun a : Address 8 => a) 1 0 2 2 = 1 := by
  decide

/-- Observing pointer addresses commutes with a complete keyed copy. -/
theorem copy_erases (md ms : KeyedMemory 8 (Value 8)) (d s len : Address 8) :
    KeyedMemory.map Value.addr (KeyedMemory.copy md ms d s len) =
      KeyedMemory.copy (KeyedMemory.map Value.addr md) (KeyedMemory.map Value.addr ms) d s len :=
  KeyedMemory.map_copy _ _ _ _ _ _

end SeaM.Pointer.CompanionExamples
