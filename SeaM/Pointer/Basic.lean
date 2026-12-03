-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Recursive

/-! Pointer values and the observation relation used at the solver boundary.
Metadata is intentionally abstract. No theorem here recovers metadata from bits. -/
namespace SeaM.Pointer

/-- Two values may have the same address and different metadata or decomposition. -/
structure Value (n : Nat) where
  /-- Address from which displacement is measured; not an object identity. -/
  base : Address n
  displacement : Address n
  metadata : Option Nat
  deriving DecidableEq

def Value.addr {n : Nat} (p : Value n) : Address n := p.base + p.displacement

/-- Raw bits supply an address, but no provenance. -/
def fromRaw {n : Nat} (bits : Address n) : Value n := ⟨bits, 0, none⟩

def Value.add {n : Nat} (p : Value n) (offset : Address n) : Value n :=
  { p with displacement := p.displacement + offset }

@[simp] theorem addr_fromRaw {n : Nat} (bits : Address n) :
    (fromRaw bits).addr = bits := by simp [fromRaw, Value.addr]

@[simp] theorem Value.addr_add {n : Nat} (p : Value n) (offset : Address n) :
    (p.add offset).addr = p.addr + offset := by
  simp [Value.add, Value.addr, BitVec.add_assoc]

inductive PTy where
  | bool
  | bv (bits : Nat)
  | ptr
  | memory
  deriving DecidableEq

abbrev PTy.erase (n : Nat) : PTy → Ty
  | .bool => .bool
  | .bv bits => .bv bits
  | .ptr => .bv n
  | .memory => .memory

abbrev PTy.Value (n : Nat) : PTy → Type
  | .bool => Bool
  | .bv bits => BitVec bits
  | .ptr => Pointer.Value n
  | .memory => Memory n

/-- Data memory is addressed by physical addresses, independent of metadata. -/
def observe {n : Nat} : (s : PTy) → s.Value n → (s.erase n).Value n
  | .bool, v => v
  | .bv _, v => v
  | .ptr, p => p.addr
  | .memory, m => m

theorem observe_ite {n : Nat} (s : PTy) (c : Bool) (t e : s.Value n) :
    observe s (if c then t else e) = if c then observe s t else observe s e := by
  cases c <;> rfl

abbrev Environment (n : Nat) := (s : PTy) → Nat → s.Value n

/-- Pointer and scalar variables occupy disjoint slots after sort erasure. -/
def variableName : PTy → Nat → Nat
  | .ptr, name => 2 * name + 1
  | _, name => 2 * name

theorem variableName_injective {n : Nat} (s s' : PTy) (a b : Nat)
    (hs : s.erase n = s'.erase n) (hn : variableName s a = variableName s' b) :
    s = s' ∧ a = b := by
  cases s <;> cases s' <;> simp_all [PTy.erase, variableName] <;> omega

/-- Relation between source bindings and a target environment, including renaming. -/
def EnvRel {n : Nat} (ρ : Environment n) (σ : Env n) : Prop :=
  ∀ s name, σ (s.erase n) (variableName s name) = observe s (ρ s name)

/-- A total extension: unused slots may have arbitrary values. -/
def eraseEnv {n : Nat} (ρ : Environment n) : Env n
  | .bool, name => ρ .bool (name / 2)
  | .memory, name => ρ .memory (name / 2)
  | .bv bits, name =>
      if bits = n ∧ name % 2 = 1 then
        BitVec.ofNat bits (ρ .ptr (name / 2)).addr.toNat
      else ρ (.bv bits) (name / 2)

theorem eraseEnv_related {n : Nat} (ρ : Environment n) : EnvRel ρ (eraseEnv ρ) := by
  intro s name
  have evenDiv : 2 * name / 2 = name := by omega
  have oddDiv : (2 * name + 1) / 2 = name := by omega
  have evenMod : 2 * name % 2 = 0 := by omega
  have oddMod : (2 * name + 1) % 2 = 1 := by omega
  cases s <;> simp [eraseEnv, PTy.erase, variableName, observe,
    evenDiv, oddDiv, evenMod, oddMod] <;> rfl

/-- Lift an arbitrary solver environment to metadata-free source pointers.
Unused target slots need not be recovered by re-erasing this environment. -/
def liftEnv {n : Nat} (σ : Env n) : Environment n
  | .bool, name => σ .bool (2 * name)
  | .memory, name => σ .memory (2 * name)
  | .bv bits, name => σ (.bv bits) (2 * name)
  | .ptr, name => fromRaw (σ (.bv n) (2 * name + 1))

theorem liftEnv_related {n : Nat} (σ : Env n) : EnvRel (liftEnv σ) σ := by
  intro s name
  cases s <;> simp [liftEnv, PTy.erase, variableName, observe]

/-- Pointer comparison is an address observation, not equality of Value records. -/
def ptrEq {n : Nat} (p q : Value n) : Bool := p.addr == q.addr

theorem same_address_same_read {n : Nat} (m : Memory n) (p q : Value n)
    (h : p.addr = q.addr) : m p.addr = m q.addr := congrArg m h

end SeaM.Pointer
