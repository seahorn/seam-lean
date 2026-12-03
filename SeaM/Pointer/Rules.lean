-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Congruence

/-! Typed alias queries and memory equations. These rules observe addresses only;
no object fact is inferred from Pointer.Value.base or metadata. -/
namespace SeaM.Pointer

/-- Footprint intersection, with lengths measured in byte-address units.
This relation is not yet a lowering for general-width IS_OVERLAP terms. -/
def AccessOverlap {n : Nat} (p : Value n) (w : Nat) (q : Value n) (r : Nat) : Prop :=
  ∃ x, Span p.addr w x ∧ Span q.addr r x

theorem span_one_iff {n : Nat} (a x : Address n) : Span a 1 x ↔ x = a := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h : k = 0 := by omega
    subst k
    simp [offset]
  · rintro rfl
    exact ⟨0, by decide, by simp [offset]⟩

theorem unit_overlap_iff {n : Nat} (p q : Value n) :
    AccessOverlap p 1 q 1 ↔ p.addr = q.addr := by
  simp [AccessOverlap, span_one_iff]

/-- The Boolean alias term agrees with independently defined footprint overlap. -/
theorem Term.unitOverlap_correct {n : Nat} (p q : Term n .ptr) (ρ : Environment n) :
    (Term.unitOverlap p q).eval ρ = true ↔ AccessOverlap (p.eval ρ) 1 (q.eval ρ) 1 := by
  simp [Term.eval, Pointer.ptrEq, unit_overlap_iff]

/-- Insertion of the alias marker changes the role of the question, not its value. -/
theorem Term.mark_unit_alias {n : Nat} (p q : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.ptrEq p q) (.unitOverlap p q) := by
  intro ρ _
  rfl

theorem Term.unit_alias_symmetric {n : Nat} (p q : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap p q) (.unitOverlap q p) := by
  intro ρ _
  exact Bool.beq_comm

/-- Concrete ROW expansion using the typed alias query. -/
theorem Term.row {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) :
    Term.ObsEquiv (fun _ => True)
      (.select (.store m p v) q) (.ite (.unitOverlap p q) v (.select m q)) := by
  intro ρ _
  by_cases h : (p.eval ρ).addr = (q.eval ρ).addr
  · simp [observe, Term.eval, storeByte, Pointer.ptrEq, h]
  · simp [observe, Term.eval, storeByte, Pointer.ptrEq, h, Ne.symm h]

/-- A hit requires equality of addresses, not equality of pointer records. -/
theorem Term.row_hit {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = (q.eval ρ).addr)
      (.select (.store m p v) q) v := by
  intro ρ h
  simp [observe, Term.eval, storeByte, h]

theorem Term.row_skip {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr ≠ (q.eval ρ).addr)
      (.select (.store m p v) q) (.select m q) := by
  intro ρ h
  simp [observe, Term.eval, storeByte, Ne.symm h]

/-! ## Reads of a constant array

sea-mlir 2563aae, `Rules::constRead` (`include/sea/Expr/SeaMRules.hh:6712-6740`): a read of
`const-array(I, v)` is `v` (`row.const-array`), and a wide read of a byte memory is `v`
repeated once per byte (`wide.const-array`). No premise. The C++ refuses both when `v` has a
pointer marker below it (`seam::constArrayCell`, :318-325); the value equations below hold
for every `v`, the refusal is about the provenance a later `ptr.load-resolve` would read
off the result. -/

/-- The r-byte repetition of a byte (C++ concat(v, ..., v); here with a
zero-width end, the same value). -/
def Term.repeatByte {n : Nat} (v : Term n (.bv 8)) : (r : Nat) → Term n (.bv (8 * r))
  | 0 => .bv 0
  | r + 1 => .cast (by omega) (.concat v (repeatByte v r))

theorem Term.eval_repeatByte {n : Nat} (ρ : Environment n) (v : Term n (.bv 8)) (r : Nat) :
    (Term.repeatByte v r).eval ρ = packLE (fun _ => v.eval ρ) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Term.repeatByte, Term.eval, ih, packLE]

/-- **`row.const-array`**: a byte read of a constant memory is its value, at any address. -/
theorem Term.select_constMem {n : Nat} (v : Term n (.bv 8)) (a : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.select (.constMem v) a) v := by
  intro ρ _
  rfl

/-- **`wide.const-array`**: a wide read of a constant byte memory is the byte repeated once
per byte of the access, at any address and alignment. -/
theorem Term.wselect_constMem {n : Nat} (w : Width n) (v : Term n (.bv 8)) (a : Term n .ptr)
    (al : Nat) :
    Term.ObsEquiv (fun _ => True) (.wselect w (.constMem v) a al) (Term.repeatByte v w.bytes) := by
  intro ρ _
  simp only [observe, Term.eval, readWide, Term.eval_repeatByte]

/-- Bounds use explicit placed objects; neither pointer.base nor metadata is a
registry lookup. Writer and reader retain their own complete access widths. -/
theorem Term.wide_skip_objects {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (w r : Width n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size w.bytes ∧
                rangeCond B.base (q.eval ρ).addr B.size r.bytes)
      (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral) := by
  intro ρ h
  exact read_write_separate (m.eval ρ) (p.eval ρ).addr (q.eval ρ).addr (v.eval ρ)
    (separate_of_rangeCond A B _ _ w r hreg h.1 h.2)

/-- Byte counterpart of wide object separation, used by ordinary ROW. -/
theorem Term.row_skip_objects {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size 1 ∧
                rangeCond B.base (q.eval ρ).addr B.size 1)
      (.select (.store m p v) q) (.select m q) := by
  intro ρ h
  have hs := separate_of_rangeCond A B (p.eval ρ).addr (q.eval ρ).addr
    (Width.one n) (Width.one n) hreg h.1 h.2
  have hne : (p.eval ρ).addr ≠ (q.eval ρ).addr := by
    intro heq
    have := hs 0 (by simp [Width.one])
    simp [Width.one, distance, heq] at this
  exact Term.row_skip m p q v ρ hne

/-- Divisibility of the modular pointer difference implies equal start residues
when the width divides the address space. This is the evidence produced by
congruentStarts; the linear-form recognizer itself is not verified here. -/
theorem congruent_of_diff_dvd {n : Nat} (a b : Address n) (w : Nat)
    (hd : w ∣ 2 ^ n) (h : w ∣ (a - b).toNat) : a.toNat % w = b.toNat % w := by
  have he : b + (a - b) = a := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have ht := congrArg (fun x : Address n => x.toNat % w) he
  simp only [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod] at ht
  exact ht.symm

/-- Equal-width wide accesses use a unit marker only after proving the starts
are congruent modulo their width. The marker alone does not test wide overlap. -/
theorem Term.wide_row_congruent {n : Nat} (w : Width n) (hd : w.bytes ∣ 2 ^ n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (wal ral : Nat) :
    Term.ObsEquiv
      (fun ρ => (p.eval ρ).addr.toNat % w.bytes = (q.eval ρ).addr.toNat % w.bytes)
      (.wselect w (.wstore w m p v wal) q ral)
      (.ite (.unitOverlap p q) v (.wselect w m q ral)) := by
  intro ρ h
  simpa only [observe, Term.eval, Pointer.ptrEq, beq_iff_eq] using
    read_write_congruent (m.eval ρ) (p.eval ρ).addr (q.eval ρ).addr (v.eval ρ)
      w.positive w.bounded hd h

/-- Production-facing form of W-ROW-CONGRUENT: the modular difference is
width-divisible. This transports that fact to the residue-based memory rule. -/
theorem Term.wide_row_diff_dvd {n : Nat} (w : Width n) (hd : w.bytes ∣ 2 ^ n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (wal ral : Nat) :
    Term.ObsEquiv
      (fun ρ => w.bytes ∣ ((p.eval ρ).addr - (q.eval ρ).addr).toNat)
      (.wselect w (.wstore w m p v wal) q ral)
      (.ite (.unitOverlap p q) v (.wselect w m q ral)) := by
  intro ρ h
  exact Term.wide_row_congruent w hd m p q v wal ral ρ
    (congruent_of_diff_dvd _ _ w.bytes hd h)

/-- Trusted annotations must actually hold. Divisibility permits annotations
stronger than the access width without inferring their truth from syntax. -/
theorem Term.wide_row_aligned {n : Nat} (w : Width n) (hd : w.bytes ∣ 2 ^ n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (wal ral : Nat) (hw : w.bytes ∣ wal) (hr : w.bytes ∣ ral) :
    Term.ObsEquiv
      (fun ρ => Aligned (p.eval ρ).addr wal ∧ Aligned (q.eval ρ).addr ral)
      (.wselect w (.wstore w m p v wal) q ral)
      (.ite (.unitOverlap p q) v (.wselect w m q ral)) := by
  intro ρ h
  exact Term.wide_row_congruent w hd m p q v wal ral ρ
    ((aligned_of_dvd _ _ _ hw h.1).trans (aligned_of_dvd _ _ _ hr h.2).symm)

/-! ## Width-one bridges (`rowWide` with `r = 1` or `w = 1`)

C++ `rowWide` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:2696-2757`)
fires on a byte `select` over a `wstore` (`r = 1`) and on a `wselect` over a
byte `store` (`w = 1`) with the same W-HIT / W-SUB / W-SPLICE / W-SKIP steps.
These equations put such a term in the `wselect`-over-`wstore` form of the
`Term.wide_*` theorems; the promise of the added wide access is arbitrary and
used by no step. -/

/-- A byte read is the wide read of width one (`r = 1`). -/
theorem Term.select_as_wide {n : Nat} (m : Term n .memory) (a : Term n .ptr) (al : Nat) :
    Term.ObsEquiv (fun _ => True) (.select m a) (.wselect (Width.one n) m a al) := by
  intro ρ _
  simp only [observe, Term.eval]
  exact (readWide_one _ _).symm

/-- A byte write is the wide write of width one (`w = 1`). -/
theorem Term.store_as_wide {n : Nat} (m : Term n .memory) (a : Term n .ptr)
    (v : Term n (.bv 8)) (al : Nat) :
    Term.ObsEquiv (fun _ => True) (.store m a v) (.wstore (Width.one n) m a v al) := by
  intro ρ _
  exact (writeWide_one _ _ _).symm

/-- A wide read over a byte write is a wide read over the width-one wide write
(`w = 1`, the write bridge under the read). -/
theorem Term.wselect_store_as_wide {n : Nat} (r : Width n) (m : Term n .memory)
    (p q : Term n .ptr) (v : Term n (.bv 8)) (al ral : Nat) :
    Term.ObsEquiv (fun _ => True) (.wselect r (.store m p v) q ral)
      (.wselect r (.wstore (Width.one n) m p v al) q ral) := by
  intro ρ _
  have h := Term.store_as_wide m p v al ρ trivial
  simp only [observe, Term.eval] at h ⊢
  rw [h]

/-- An actual typed ROW rule composed with compilation, with no assumed erased
rewrite derivation. This is the connection that the first increment lacked. -/
theorem Term.row_compiled {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) (ta tb : Target n (.bv 8))
    (ha : (Term.select (.store m p v) q).erase.compileObservation = some ta)
    (hb : (Term.ite (.unitOverlap p q) v (.select m q)).erase.compileObservation = some tb)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) : ta.eval σ = tb.eval σ :=
  (Term.row m p q v).compiled ta tb ha hb ρ σ hρ trivial

end SeaM.Pointer
