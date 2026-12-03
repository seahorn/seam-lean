-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Grouping

namespace SeaM.Pointer

/-- A StoreMap entry is tested by its modular address, not its raw integer offset. -/
theorem entry_address_iff {n : Nat} (b q : Term n .ptr) (k : Int)
    (ρ : Environment n) :
    (q.eval ρ).addr - (b.eval ρ).addr = BitVec.ofInt n k ↔
      (q.eval ρ).addr = (b.eval ρ).addr + BitVec.ofInt n k := by
  rw [BitVec.sub_eq_iff_eq_add]
  constructor <;> intro h <;> simpa [BitVec.add_comm] using h

/-- The newest matching entry wins, even if an older raw offset normalizes to it. -/
theorem Term.smap_entry_hit {n : Nat} (m : Term n .memory) (b q : Term n .ptr)
    (k : Int) (v : Term n (.bv 8)) (tail : Entries n) :
    Term.ObsEquiv (fun ρ => (q.eval ρ).addr = (b.eval ρ).addr + BitVec.ofInt n k)
      (.select (.smap m b (.cons k v tail)) q) v := by
  intro ρ h
  have hk := (entry_address_iff b q k ρ).mpr h
  simp [observe, Term.eval, Entries.lookup, hk]

/-- Pruning one entry needs an address inequality under the recorded premise. -/
theorem Term.smap_entry_skip {n : Nat} (m : Term n .memory) (b q : Term n .ptr)
    (k : Int) (v : Term n (.bv 8)) (tail : Entries n) :
    Term.ObsEquiv (fun ρ => (q.eval ρ).addr ≠ (b.eval ρ).addr + BitVec.ofInt n k)
      (.select (.smap m b (.cons k v tail)) q) (.select (.smap m b tail) q) := by
  intro ρ h
  have hk : (q.eval ρ).addr - (b.eval ρ).addr ≠ BitVec.ofInt n k :=
    fun he => h ((entry_address_iff b q k ρ).mp he)
  simp [observe, Term.eval, Entries.lookup, hk]

/-- A retained entry may use any guard with the right meaning under P. -/
theorem Term.smap_entry_guard {n : Nat} (P : Environment n → Prop)
    (m : Term n .memory) (b q : Term n .ptr) (k : Int)
    (v : Term n (.bv 8)) (tail : Entries n) (c : Term n .bool)
    (hc : ∀ ρ, P ρ → (c.eval ρ = true ↔
      (q.eval ρ).addr = (b.eval ρ).addr + BitVec.ofInt n k)) :
    Term.ObsEquiv P (.select (.smap m b (.cons k v tail)) q)
      (.ite c v (.select (.smap m b tail) q)) := by
  intro ρ hp
  cases he : c.eval ρ with
  | true =>
      have h := smap_entry_hit m b q k v tail ρ ((hc ρ hp).mp he)
      simpa [observe, Term.eval, he] using h
  | false =>
      have hne : (q.eval ρ).addr ≠ (b.eval ρ).addr + BitVec.ofInt n k := by
        intro h
        have := (hc ρ hp).mpr h
        simp_all
      have h := smap_entry_skip m b q k v tail ρ hne
      simpa [observe, Term.eval, he] using h

/-- The nonzero-offset guard shape for a non-index base: a plain index. -/
theorem Term.smap_entry_guard_overlap {n : Nat} (m : Term n .memory)
    (b q : Term n .ptr) (k : Int) (v : Term n (.bv 8)) (tail : Entries n) :
    Term.ObsEquiv (fun _ => True) (.select (.smap m b (.cons k v tail)) q)
      (.ite (.unitOverlap (.index b .nil k 0 .plain) q) v (.select (.smap m b tail) q)) := by
  apply smap_entry_guard
  intro ρ _
  simp [Term.eval, Indices.eval, Value.addr_add, Pointer.ptrEq]
  exact eq_comm

/-- At offset zero, production uses the base directly. -/
theorem Term.smap_entry_guard_zero {n : Nat} (m : Term n .memory)
    (b q : Term n .ptr) (v : Term n (.bv 8)) (tail : Entries n) :
    Term.ObsEquiv (fun _ => True) (.select (.smap m b (.cons 0 v tail)) q)
      (.ite (.unitOverlap b q) v (.select (.smap m b tail) q)) := by
  apply smap_entry_guard
  intro ρ _
  simp [Term.eval, Pointer.ptrEq]
  exact eq_comm

end SeaM.Pointer
