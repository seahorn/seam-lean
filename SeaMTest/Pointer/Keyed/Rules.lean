-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Keyed.Rules
import SeaMTest.Pointer.Keyed.Syntax

namespace SeaM.Pointer.KeyedRuleExamples
open KeyedExamples

/-- The hit rule handles a range crossing the address-space boundary. -/
theorem wrapping_hit :
    (wrapCopy.compileRead (pointerScalar (addr 0))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv namedCells) =
    ((KeyedExpr.var 1).compileRead
      (.add (pointerScalar (addr 10)) (.sub (pointerScalar (addr 0)) (pointerScalar (addr 255))))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv namedCells) := by
  exact KeyedExpr.copy_hit_compiled _ _ _ _ _ _ scalarEnv _ (eraseEnv_related scalarEnv)
    namedCells (by decide)

/-- The endpoint immediately after a wrapping range uses the destination. -/
theorem wrapping_skip :
    (wrapCopy.compileRead (pointerScalar (addr 1))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv namedCells) =
    ((KeyedExpr.var 0).compileRead (pointerScalar (addr 1))).eval
      (eraseEnv scalarEnv) (eraseKeyedEnv namedCells) := by
  exact KeyedExpr.copy_skip_compiled _ _ _ _ _ _ scalarEnv _ (eraseEnv_related scalarEnv)
    namedCells (by decide)

/-- A hit without membership would copy even when length is zero. -/
theorem no_unconditional_hit :
    ¬ (∀ (md ms : KeyedMemory 8 Nat) (d s len q : Address 8),
      KeyedMemory.copy md ms d s len q = ms (s + (q-d))) := by
  intro h
  have he := h (fun _ => 0) (fun _ => 1) 0 0 0 0
  exact absurd he (by decide)

/-- A skip without nonmembership would ignore an overwritten cell. -/
theorem no_unconditional_skip :
    ¬ (∀ (md ms : KeyedMemory 8 Nat) (d s len q : Address 8),
      KeyedMemory.copy md ms d s len q = md q) := by
  intro h
  have he := h (fun _ => 0) (fun _ => 1) 0 0 1 0
  exact absurd he (by decide)

/-- Store absorption keeps the newest whole record, even when addresses agree. -/
theorem newest_metadata_survives :
    (KeyedMemory.store
      (KeyedMemory.store (fun (_ : Address 8) => fromRaw (0 : Address 8)) 2 ⟨7, 0, some 1⟩)
      2 ⟨7, 0, some 9⟩ 2).metadata = some 9 := by decide

theorem store_absorb_needs_same_key :
    ¬ (∀ (m : KeyedMemory 8 Nat) (p q : Address 8) (v w : Nat),
      KeyedMemory.store (KeyedMemory.store m p v) q w = KeyedMemory.store m q w) := by
  intro h
  have he := congrFun (h (fun _ => 0) 0 1 7 9) 0
  exact absurd he (by decide)

theorem copy_hit_preserves_metadata :
    (KeyedMemory.copy (fun (_ : Address 8) => fromRaw (0 : Address 8))
      (fun _ => (⟨7, 0, some 42⟩ : Value 8)) 0 9 1 0).metadata = some 42 := by decide

end SeaM.Pointer.KeyedRuleExamples
