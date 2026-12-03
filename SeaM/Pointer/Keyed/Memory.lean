-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer

/-- One complete cell per address key. Adjacent keys do not overlap, whatever
size a cell's eventual representation has. This is not SeaM byte Memory. -/
abbrev KeyedMemory (n : Nat) (α : Type) := Address n → α

namespace KeyedMemory

def store {n : Nat} {α : Type} (m : KeyedMemory n α) (p : Address n) (v : α) :
    KeyedMemory n α := fun q => if q = p then v else m q

def copy {n : Nat} {α : Type} (md ms : KeyedMemory n α) (d s len : Address n) :
    KeyedMemory n α := fun q => if inRange d len q then ms (s+(q-d)) else md q

def join {n : Nat} {α : Type} (c : Bool) (mt me : KeyedMemory n α) :
    KeyedMemory n α := fun q => if c then mt q else me q

def map {n : Nat} {α β : Type} (f : α → β) (m : KeyedMemory n α) :
    KeyedMemory n β := fun q => f (m q)

theorem store_hit {n : Nat} {α : Type} (m : KeyedMemory n α) (p : Address n) (v : α) :
    store m p v p = v := by simp [store]

theorem store_skip {n : Nat} {α : Type} (m : KeyedMemory n α) (p q : Address n) (v : α)
    (h : q ≠ p) : store m p v q = m q := by simp [store, h]

/-- Value observation commutes with every keyed-memory operation. In particular
f can erase a pointer value to its address without changing address keys. -/
theorem map_store {n : Nat} {α β : Type} (f : α → β) (m : KeyedMemory n α)
    (p : Address n) (v : α) : map f (store m p v) = store (map f m) p (f v) := by
  funext q
  by_cases h : q = p <;> simp [map, store, h]

theorem map_copy {n : Nat} {α β : Type} (f : α → β) (md ms : KeyedMemory n α)
    (d s len : Address n) : map f (copy md ms d s len) = copy (map f md) (map f ms) d s len := by
  funext q
  by_cases h : inRange d len q <;> simp [map, copy, h]

theorem map_join {n : Nat} {α β : Type} (f : α → β) (c : Bool) (mt me : KeyedMemory n α) :
    map f (join c mt me) = join c (map f mt) (map f me) := by
  funext q
  cases c <;> rfl

end KeyedMemory

/-- Exact companion reconstruction remains address-exact for every candidate,
including fresh, stale, or copied cells. It does not validate candidate metadata. -/
theorem Term.companion_exact {n : Nat} (candidate : Term n .ptr) (bits : Term n (.bv n)) :
    Term.ObsEquiv (fun _ => True)
      (.ite (.eq (.toBits candidate) bits) candidate (.fromBits bits)) (.fromBits bits) := by
  intro ρ _
  by_cases h : (candidate.eval ρ).addr = bits.eval ρ
  · simp [observe, Term.eval, h]
  · simp [observe, Term.eval, h]

/-- A-PTRINT at the affected load: the candidate address agrees with the data
bits. This is exactly the guard checked by the production check mode. -/
def PtrIntAgreement {n : Nat} (candidate : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) : Prop := (candidate.eval ρ).addr = bits.eval ρ

theorem Term.companion_assume {n : Nat} (candidate : Term n .ptr) (bits : Term n (.bv n)) :
    Term.ObsEquiv (PtrIntAgreement candidate bits) candidate (.fromBits bits) := by
  intro ρ h
  simpa [observe, Term.eval, PtrIntAgreement] using h

theorem Term.companion_guard_iff {n : Nat} (candidate : Term n .ptr)
    (bits : Term n (.bv n)) (ρ : Environment n) :
    (.eq (.toBits candidate) bits : Term n .bool).eval ρ = true ↔
      PtrIntAgreement candidate bits ρ := by
  simp [Term.eval, PtrIntAgreement]

/-- A mirrored keyed access inherits its one-unit bound from a positive-width
program access at the same address, under the same path predicate. -/
theorem companion_mirror_bound {n : Nat} (o : Obj n) (w : Width n)
    (hf : o.fits) (a : Address n) (h : rangeCond o.base a o.size w.bytes) :
    rangeCond o.base a o.size 1 := by
  simpa [offset] using fallback_byte_bound o a w hf h 0 w.positive

/-- No fresh companion A-INB premise is needed when this implication is supplied
for the mirrored access. The implication does not relate different path guards. -/
theorem companion_mirror_on_path {n : Nat} (P : Environment n → Prop)
    (o : Obj n) (w : Width n) (hf : o.fits) (a : Term n .ptr)
    (h : ∀ ρ, P ρ → rangeCond o.base (a.eval ρ).addr o.size w.bytes) :
    ∀ ρ, P ρ → rangeCond o.base (a.eval ρ).addr o.size 1 := by
  intro ρ hp
  exact companion_mirror_bound o w hf _ (h ρ hp)

end SeaM.Pointer
