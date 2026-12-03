-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Wide

namespace SeaM.Pointer

/-- A concat tree represents consecutive slices of one bit-vector. The offset
counts from the least significant bit; concat places its first child above its
second. This is a logical certificate, independent of a flattening algorithm. -/
inductive CompanionSliceAssembly {n bits : Nat} (v : CompanionExpr n (.bv bits)) :
    (start len : Nat) → CompanionExpr n (.bv len) → Prop where
  | slice (start len) : CompanionSliceAssembly v start len (.extract start len v)
  | whole : CompanionSliceAssembly v 0 bits v
  | join {start hi lo a b} :
      CompanionSliceAssembly v (start + lo) hi a → CompanionSliceAssembly v start lo b →
      CompanionSliceAssembly v start (hi + lo) (.concat a b)
  | cast {start len len' t} (h : len = len') :
      CompanionSliceAssembly v start len t → CompanionSliceAssembly v start len' (.cast h t)

/-- Adjacent slices reconstruct the represented interval, for every tree shape. -/
theorem CompanionSliceAssembly.sound {n bits start len : Nat} {v : CompanionExpr n (.bv bits)}
    {t : CompanionExpr n (.bv len)} (h : CompanionSliceAssembly v start len t) (ρ : Environment n) (κ : KeyedEnv n) :
    t.eval ρ κ = (v.eval ρ κ).extractLsb' start len := by
  induction h with
  | slice => rfl
  | whole => exact BitVec.extractLsb'_eq_self.symm
  | join ha hb iha ihb =>
      simp only [CompanionExpr.eval, iha, ihb]
      exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl
  | cast he h ih =>
      subst he
      exact ih

/-- Full-width reconstruction recovers the address, not the pointer record. -/
theorem CompanionSliceAssembly.resolve {n : Nat} {p : CompanionExpr n .ptr}
    {t : CompanionExpr n (.bv n)} (h : CompanionSliceAssembly (.toBits p) 0 n t)
    (ρ : Environment n) (κ : KeyedEnv n) :
    ((CompanionExpr.fromBits t).eval ρ κ).addr = (p.eval ρ κ).addr := by
  simp only [CompanionExpr.eval, addr_fromRaw, h.sound ρ κ, BitVec.extractLsb'_eq_self]

theorem CompanionSliceAssembly.compiled {n : Nat} {p : CompanionExpr n .ptr}
    {t : CompanionExpr n (.bv n)} (h : CompanionSliceAssembly (.toBits p) 0 n t)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (CompanionExpr.fromBits t).compile.eval σ (eraseKeyedEnv κ) =
      p.compile.eval σ (eraseKeyedEnv κ) :=
  CompanionExpr.consumer_compiled _ _ ρ σ hρ κ (h.resolve ρ κ)

/-- Branch evidence uses both scalar and keyed environments. Nested splits
retain the caller's premise, including previous branch conditions. -/
theorem CompanionExpr.resolve_cases {n : Nat} {P : Environment n → KeyedEnv n → Prop}
    (c : CompanionExpr n .bool) (x : CompanionExpr n (.bv n)) (p q : CompanionExpr n .ptr)
    (ht : ∀ ρ κ, P ρ κ ∧ c.eval ρ κ = true →
      ((fromBits x).eval ρ κ).addr = (p.eval ρ κ).addr)
    (hf : ∀ ρ κ, P ρ κ ∧ c.eval ρ κ = false →
      ((fromBits x).eval ρ κ).addr = (q.eval ρ κ).addr)
    (ρ : Environment n) (κ : KeyedEnv n) (hp : P ρ κ) :
    ((fromBits x).eval ρ κ).addr = ((ite c p q).eval ρ κ).addr := by
  cases hc : c.eval ρ κ with
  | false => simpa only [eval, hc, Bool.false_eq_true, ↓reduceIte] using hf ρ κ ⟨hp, hc⟩
  | true => simpa only [eval, hc, ↓reduceIte] using ht ρ κ ⟨hp, hc⟩

end SeaM.Pointer
