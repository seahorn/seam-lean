-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Bridge

/-! # Cross-object rules on wide, range and store-map accesses (object semantics)

Each theorem is an equality of the object semantics, in every O model and
for every owner map, under one hypothesis: the pointers of the two accesses
have provenances (`provO`) on two different objects. As for `row_skip_O`,
this holds because every byte of a wide access, a range operation or a
store-map write through provenance `k` uses a cell of key `some k`
(`keyAt`), and a write changes only the cells of its own key (`patchO`).

* Skips (a read below a write through another object): `wide_skip_O`
  (`wide.skip`), `select_wstore_skip_O`, `wselect_store_skip_O`,
  `smap_skip_O` (`row.smap-skip`), `wselect_smap_skip_O`
  (`wide.smap-skip`), `mfill_skip_O` (`row.mfill-skip-disjoint`, cross
  object), `wselect_mfill_skip_O` (`wide.mfill-skip-disjoint`, cross
  object), `mset_skip_O`, `mcopy_skip_O`, `mhavoc_skip_O` (`row.mset-skip`,
  `row.mcopy-skip`, `row.mhavoc-skip`, cross object) and their wide forms
  (`wide.memop-skip`, cross object).
* Commutes (two writes through two objects): `wow_commute_O`
  (`wow.commute`), `smap_commute_O` (`smap.commute`: a store moves below a
  store-map), `wstore_commute_O`, `wstore_store_commute_O`.

The A-INB theorems these recover through the bridge are in
`SeaM.Object.RecoverWide`. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

/-! ## Keys and patches -/

/-- Every byte of an access through a pointer with provenance `k` uses key
`some k`. -/
theorem keyAt_of_prov {n : Nat} (own : Address n → Key) (p : Pointer.Value n × Prov) (k : Nat)
    (h : p.2 = some k) (X : Address n) : keyAt own p X = some k := by
  simp [keyAt, h]

theorem keyAt_evalO {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) (p : Term n .ptr)
    (k : Nat) (h : provO B p = some k) (X : Address n) :
    keyAt own (evalO B own ρ p) X = some k :=
  keyAt_of_prov own _ k (evalO_prov_of_provO B own ρ p k h) X

theorem keyO_evalO {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) (p : Term n .ptr)
    (k : Nat) (h : provO B p = some k) : keyO own (evalO B own ρ p) = some k := by
  rw [keyO_eq_keyAt]
  exact keyAt_evalO B own ρ p k h _

/-- A patch leaves the cells of every other key. -/
theorem patchO_apply_ne {n : Nat} (M : MemoryO n) (key : Address n → Key)
    (f : Address n → Option Byte) (K : Key) (X : Address n) (h : K ≠ key X) :
    patchO M key f K X = M K X := by
  simp only [patchO]
  cases f X with
  | none => rfl
  | some b => simp [h]

/-- A patch through provenance `kp` leaves the memory of key `some kq`,
`kq ≠ kp`. -/
theorem patchO_other {n : Nat} (M : MemoryO n) (key : Address n → Key)
    (f : Address n → Option Byte) (kp kq : Nat) (hkey : ∀ X, key X = some kp) (hne : kp ≠ kq) :
    patchO M key f (some kq) = M (some kq) := by
  funext X
  apply patchO_apply_ne
  rw [hkey X]
  simpa using Ne.symm hne

/-- Two patches whose keys differ at every address commute. -/
theorem patchO_comm {n : Nat} (M : MemoryO n) (k1 k2 : Address n → Key)
    (f1 f2 : Address n → Option Byte) (h : ∀ X, k1 X ≠ k2 X) :
    patchO (patchO M k1 f1) k2 f2 = patchO (patchO M k2 f2) k1 f1 := by
  funext K X
  simp only [patchO]
  have hX := h X
  cases f1 X <;> cases f2 X <;> simp only
  by_cases h1 : K = k1 X
  · subst h1
    simp [hX]
  · simp [h1]

/-- A byte store is a one-cell patch. -/
theorem storeO_eq_patchO {n : Nat} (M : MemoryO n) (K : Key) (A : Address n) (b : Byte) :
    storeO M K A b = patchO M (fun _ => K) (fun X => if X = A then some b else none) := by
  funext k X
  simp only [storeO, patchO]
  by_cases hX : X = A
  · by_cases hk : k = K <;> simp [hX, hk, storeByte]
  · by_cases hk : k = K <;> simp [hX, hk, storeByte]

/-- A wide read of key `some kq` sees only the memory of that key. -/
theorem readWideO_of_key {n : Nat} (M M' : MemoryO n) (key : Address n → Key) (kq : Nat)
    (hkey : ∀ X, key X = some kq) (hM : M (some kq) = M' (some kq)) (A : Address n) (w : Nat) :
    readWideO M key A w = readWideO M' key A w := by
  simp only [readWideO, hkey, hM]

/-! ## Skips -/

/-- **`wide.skip` across objects, in the object semantics.** A wide read skips
a wide store when their pointers have provenances on two different objects,
whatever their widths, addresses and alignments. No premise. -/
theorem wide_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (w r : Width n) (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (wal ral : Nat) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.wselect r (.wstore w m p v wal) q ral) =
      evalO B own ρ (.wselect r m q ral) := by
  simp only [evalO]
  exact readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq)
    (patchO_other _ _ _ kp kq (keyAt_evalO B own ρ p kp hp) hpq) _ _

/-- A byte read skips a wide store through another object. -/
theorem select_wstore_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (w : Width n) (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (wal : Nat) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.select (.wstore w m p v wal) q) = evalO B own ρ (.select m q) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq]
  rw [patchO_other _ _ _ kp kq (keyAt_evalO B own ρ p kp hp) hpq]

/-- A wide read skips a byte store through another object. -/
theorem wselect_store_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (r : Width n) (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8))
    (ral : Nat) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.wselect r (.store m p v) q ral) = evalO B own ρ (.wselect r m q ral) := by
  simp only [evalO, keyO_evalO B own ρ p kp hp]
  refine readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq) ?_ _ _
  funext X
  simp [storeO, Ne.symm hpq]

/-- **`row.smap-skip` across objects.** A read skips a store-map whose base
has a provenance on another object, whatever its entries. No premise. -/
theorem smap_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (b q : Term n .ptr) (es : Entries n) (kb kq : Nat)
    (hb : provO B b = some kb) (hq : provO B q = some kq) (hbq : kb ≠ kq) :
    evalO B own ρ (.select (.smap m b es) q) = evalO B own ρ (.select m q) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq]
  rw [patchO_other _ _ _ kb kq (keyAt_evalO B own ρ b kb hb) hbq]

/-- `wide.smap-skip` across objects. -/
theorem wselect_smap_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (r : Width n) (m : Term n .memory) (b q : Term n .ptr) (es : Entries n) (ral : Nat)
    (kb kq : Nat) (hb : provO B b = some kb) (hq : provO B q = some kq) (hbq : kb ≠ kq) :
    evalO B own ρ (.wselect r (.smap m b es) q ral) = evalO B own ρ (.wselect r m q ral) := by
  simp only [evalO]
  exact readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq)
    (patchO_other _ _ _ kb kq (keyAt_evalO B own ρ b kb hb) hbq) _ _

/-- **`row.mfill-skip-disjoint` across objects.** A read skips a fill through
another object, whatever the data and the addresses. No premise. -/
theorem mfill_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (d q : Term n .ptr) (data : List Byte) (kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.select (.mfill m d data) q) = evalO B own ρ (.select m q) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq]
  rw [patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq]

/-- `wide.mfill-skip-disjoint` across objects. -/
theorem wselect_mfill_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (r : Width n) (m : Term n .memory) (d q : Term n .ptr) (data : List Byte) (ral : Nat)
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.wselect r (.mfill m d data) q ral) = evalO B own ρ (.wselect r m q ral) := by
  simp only [evalO]
  exact readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq)
    (patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq) _ _

/-- `row.mset-skip` across objects. -/
theorem mset_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n)) (v : Term n (.bv 8))
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.select (.mset m d l v) q) = evalO B own ρ (.select m q) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq]
  rw [patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq]

/-- `row.mcopy-skip` across objects: the destination's provenance decides,
whatever the source. -/
theorem mcopy_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (md ms : Term n .memory) (d src q : Term n .ptr) (l : Term n (.bv n))
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.select (.mcopy md ms d src l) q) = evalO B own ρ (.select md q) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq]
  rw [patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq]

/-- `row.mhavoc-skip` across objects. -/
theorem mhavoc_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m h : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n))
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.select (.mhavoc m h d l) q) = evalO B own ρ (.select m q) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq]
  rw [patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq]

/-- `wide.memop-skip` across objects, for a set. -/
theorem wselect_mset_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (r : Width n) (m : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n))
    (v : Term n (.bv 8)) (ral : Nat)
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.wselect r (.mset m d l v) q ral) = evalO B own ρ (.wselect r m q ral) := by
  simp only [evalO]
  exact readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq)
    (patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq) _ _

/-- `wide.memop-skip` across objects, for a copy. -/
theorem wselect_mcopy_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (r : Width n) (md ms : Term n .memory) (d src q : Term n .ptr) (l : Term n (.bv n))
    (ral : Nat)
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.wselect r (.mcopy md ms d src l) q ral) =
      evalO B own ρ (.wselect r md q ral) := by
  simp only [evalO]
  exact readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq)
    (patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq) _ _

/-- `wide.memop-skip` across objects, for a havoc. -/
theorem wselect_mhavoc_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (r : Width n) (m h : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n)) (ral : Nat)
    (kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    evalO B own ρ (.wselect r (.mhavoc m h d l) q ral) = evalO B own ρ (.wselect r m q ral) := by
  simp only [evalO]
  exact readWideO_of_key _ _ _ kq (keyAt_evalO B own ρ q kq hq)
    (patchO_other _ _ _ kd kq (keyAt_evalO B own ρ d kd hd) hdq) _ _

/-! ## Commutes -/

/-- **`wow.commute` across objects, in the object semantics.** Two byte stores
whose addresses have provenances on two different objects commute, whatever
their addresses. No premise. -/
theorem wow_commute_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (p q : Term n .ptr) (v w : Term n (.bv 8)) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.store (.store m q w) p v) = evalO B own ρ (.store (.store m p v) q w) := by
  simp only [evalO, keyO_evalO B own ρ p kp hp, keyO_evalO B own ρ q kq hq, storeO_eq_patchO]
  exact patchO_comm _ _ _ _ _ (fun _ => by simpa using Ne.symm hpq)

/-- **`smap.commute` across objects.** A store moves below a store-map whose
base has a provenance on another object, whatever the entries. No premise.
(The entries' values are evaluated off memory, so they do not see the moved
store.) -/
theorem smap_commute_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (b p : Term n .ptr) (es : Entries n) (v : Term n (.bv 8))
    (kb kp : Nat) (hb : provO B b = some kb) (hp : provO B p = some kp) (hbp : kb ≠ kp) :
    evalO B own ρ (.store (.smap m b es) p v) = evalO B own ρ (.smap (.store m p v) b es) := by
  simp only [evalO, keyO_evalO B own ρ p kp hp, storeO_eq_patchO]
  refine patchO_comm _ _ _ _ _ (fun X => ?_)
  rw [keyAt_evalO B own ρ b kb hb]
  simpa using hbp

/-- Two wide stores through two different objects commute. -/
theorem wstore_commute_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (w r : Width n) (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (u : Term n (.bv (8*r.bytes))) (wal ral : Nat) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.wstore w (.wstore r m q u ral) p v wal) =
      evalO B own ρ (.wstore r (.wstore w m p v wal) q u ral) := by
  simp only [evalO]
  refine patchO_comm _ _ _ _ _ (fun X => ?_)
  rw [keyAt_evalO B own ρ p kp hp, keyAt_evalO B own ρ q kq hq]
  simpa using Ne.symm hpq

/-- A wide store and a byte store through two different objects commute. -/
theorem wstore_store_commute_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (w : Width n) (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8*w.bytes)))
    (u : Term n (.bv 8)) (wal : Nat) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.wstore w (.store m q u) p v wal) =
      evalO B own ρ (.store (.wstore w m p v wal) q u) := by
  simp only [evalO, keyO_evalO B own ρ q kq hq, storeO_eq_patchO]
  refine patchO_comm _ _ _ _ _ (fun X => ?_)
  rw [keyAt_evalO B own ρ p kp hp]
  simpa using Ne.symm hpq

/-! ## Reads of a constant array -/

/-- `repeatByte` in the object semantics: the packing of a constant byte. -/
theorem evalO_repeatByte {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (v : Term n (.bv 8)) : ∀ k, evalO B own ρ (Term.repeatByte v k) =
      packLE (fun _ => evalO B own ρ v) k
  | 0 => rfl
  | k + 1 => by
    simp only [Term.repeatByte, evalO, packLE, evalO_repeatByte B own ρ v k]

/-- **`row.const-array` in the object semantics**: every cell of every key of a constant
memory holds its value, so the read is the value whatever the key of the access pointer.
No provenance is read and none is created. -/
theorem select_constMem_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (v : Term n (.bv 8)) (a : Term n .ptr) :
    evalO B own ρ (.select (.constMem v) a) = evalO B own ρ v := rfl

/-- **`wide.const-array` in the object semantics.** -/
theorem wselect_constMem_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (w : Width n) (v : Term n (.bv 8)) (a : Term n .ptr) (al : Nat) :
    evalO B own ρ (.wselect w (.constMem v) a al) =
      evalO B own ρ (Term.repeatByte v w.bytes) := by
  simp only [evalO, readWideO, evalO_repeatByte]

end SeaM.Pointer.Object
