-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer

/-- A concat tree represents consecutive slices of one bit-vector. The offset
counts from the least significant bit; concat places its first child above its
second. This is a logical certificate, independent of a flattening algorithm. -/
inductive SliceAssembly {n bits : Nat} (v : Term n (.bv bits)) :
    (start len : Nat) → Term n (.bv len) → Prop where
  | slice (start len) : SliceAssembly v start len (.extract start len v)
  | whole : SliceAssembly v 0 bits v
  | join {start hi lo a b} :
      SliceAssembly v (start + lo) hi a → SliceAssembly v start lo b →
      SliceAssembly v start (hi + lo) (.concat a b)
  | cast {start len len' t} (h : len = len') :
      SliceAssembly v start len t → SliceAssembly v start len' (.cast h t)

/-- Adjacent slices reconstruct the represented interval, for every tree shape. -/
theorem SliceAssembly.sound {n bits start len : Nat} {v : Term n (.bv bits)}
    {t : Term n (.bv len)} (h : SliceAssembly v start len t) (ρ : Environment n) :
    t.eval ρ = (v.eval ρ).extractLsb' start len := by
  induction h with
  | slice => rfl
  | whole => exact BitVec.extractLsb'_eq_self.symm
  | join ha hb iha ihb =>
      simp only [Term.eval, iha, ihb]
      exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl
  | cast he h ih =>
      subst he
      exact ih

/-- Covering exactly the full pointer width gives address resolution. -/
theorem SliceAssembly.resolve {n : Nat} {p : Term n .ptr} {t : Term n (.bv n)}
    (h : SliceAssembly (.toBits p) 0 n t) :
    Term.ObsEquiv (fun _ => True) (.fromBits t) p := by
  intro ρ _
  simp only [observe, Term.eval, addr_fromRaw, h.sound ρ, BitVec.extractLsb'_eq_self]

/-- Conditional resolution is a case split on a Boolean value. Each branch may
use the condition to simplify all its repeated occurrences before reconstruction.
No traversal or syntactic condition recognizer is part of this rule. -/
theorem Term.resolve_cases {n : Nat} {P : Environment n → Prop}
    (c : Term n .bool) (x : Term n (.bv n)) (p q : Term n .ptr)
    (ht : Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = true) (.fromBits x) p)
    (hf : Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = false) (.fromBits x) q) :
    Term.ObsEquiv P (.fromBits x) (.ite c p q) := by
  intro ρ hp
  cases hc : c.eval ρ with
  | false => simpa only [Term.eval, hc, Bool.false_eq_true, ↓reduceIte] using hf ρ ⟨hp, hc⟩
  | true => simpa only [Term.eval, hc, ↓reduceIte] using ht ρ ⟨hp, hc⟩

end SeaM.Pointer
