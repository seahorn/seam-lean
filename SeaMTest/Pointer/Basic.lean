-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Syntax

namespace SeaM.Pointer.Examples

/-- Deliberately different pointer and bitvector bindings with the same name. -/
def env : Environment 8
  | .bool, _ => true
  | .bv bits, _ => BitVec.ofNat bits 99
  | .ptr, name => ⟨3, 0, some name⟩
  | .memory, _ => fun _ => 17

theorem equal_addresses_different_pointers :
    (env .ptr 0).addr = (env .ptr 1).addr ∧ env .ptr 0 ≠ env .ptr 1 := by decide

theorem raw_roundtrip_loses_metadata :
    (fromRaw (env .ptr 0).addr).addr = (env .ptr 0).addr ∧
    fromRaw (env .ptr 0).addr ≠ env .ptr 0 := by decide

theorem variable_separation :
    ((Term.var .ptr 0 : Term 8 .ptr).erase.eval (eraseEnv env)) = 3 ∧
    ((Term.var (.bv 8) 0 : Term 8 (.bv 8)).erase.eval (eraseEnv env)) = 99 := by decide

/-- Reading stored pointer bits, then using that pointer to read data. -/
def loadedAddress : Term 8 .ptr :=
  .fromBits (.select
    (.store (.constMem (.bv 0)) (.fromInt (.bv 2)) (.toBits (.fromInt (.bv 9))))
    (.fromInt (.bv 2)))

def dependentLoad : Term 8 (.bv 8) :=
  .select (.store (.constMem (.bv 17)) (.fromInt (.bv 9)) (.bv 42)) loadedAddress

theorem load_used_as_address : dependentLoad.eval env = 42 := by decide

def indexExample (flag : IndexFlag) : Term 8 .ptr :=
  .index (.var .ptr 0)
    (.cons (.var (.bv 8) 0) (-2) (.cons (.bv 3) 4 .nil)) 1 (-1) flag

theorem negative_stride_and_K : ((indexExample .plain).eval env).addr = 73 := by decide

theorem flag_does_not_change_value :
    (indexExample .nusw).eval env = (indexExample .plain).eval env := rfl

/-- A flag is not a proof: the signed product 99 * -2 does not fit in 8 bits. -/
theorem example_product_overflows_signed_byte : ¬ (-128 ≤ (99 : Int) * (-2)) := by decide

/-- The compiler bridge is instantiated on a load through a loaded pointer. -/
theorem dependent_load_compiles (t : Target 8 (.bv 8))
    (h : dependentLoad.erase.compileObservation = some t) :
    t.eval (eraseEnv env) = 42 := by
  rw [Term.compile_correct dependentLoad t h env]
  exact load_used_as_address

/-- A concrete successful compilation, so the preceding example is not conditional
on an uninhabited compilation hypothesis. -/
def dependentTarget : Target 8 (.bv 8) := dependentLoad.erase.expand.lower

theorem compiled_dependent_load : dependentTarget.eval (eraseEnv env) = 42 :=
  dependent_load_compiles dependentTarget rfl

/-- Exact companion reconstruction preserves the address for every candidate.
This says nothing about whether the candidate has the right metadata. -/
theorem companion_exact_addr {n : Nat} (c : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) :
    ((Term.ite (.eq (.toBits c) bits) c (.fromBits bits)).eval ρ).addr = bits.eval ρ := by
  by_cases h : (c.eval ρ).addr = bits.eval ρ
  · simp [Term.eval, h]
  · simp [Term.eval, h]

/-- The pointer sort cannot accidentally be used by integer arithmetic. -/
example : True := by
  fail_if_success have bad := Term.add (Term.var .ptr 0 : Term 8 .ptr) (Term.bv (0 : BitVec 8))
  trivial

end SeaM.Pointer.Examples
