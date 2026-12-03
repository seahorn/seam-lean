-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideCollector
import SeaM.Pointer.Index.Guards
import SeaM.Pointer.ViewRewrites

/-! # Promises are guard-relative: the promise reading of a term

A `ptr.index` flag is syntax. The promise it stands for (`IndexPromise`,
P1-P3) is a fact only on the paths where the program executes that node. The
C++ rules that use a promise do not consult the program. They read the
promise off the current term: `Rules::accessPtrIndexPremise` (sea-mlir
cfe9cc3, `include/sea/Expr/SeaMRules.hh:1047-1084`) walks the ite spine of a
read's address and takes, at each leaf, the leaf's promise if it is flagged
and `true` otherwise, each under the ite conditions that select it.

`Term.promiseHolds` is that reading. A rewrite `t → u` keeps it faithful when
`u` reads no promise that `t` did not read on the same path:
`PromisePreserving t u`. This file states the obligation and proves it for
the rules that move ites and nodes around a read:

* `ptrindex.pull-ite`, `ptrindex.pull-ite-index`, `row.leaf-split`,
  `row.leaf-split-node`, `wide.ite` and the open leaf of `wide.ite-split`
  preserve the reading in both directions;
* `ptrindex.fold` and `ptrindex.fold-dropped-flags` preserve it, and
  `ptrindex.merge` reads no promise on either side;
* `ite.same` preserves it only when the dropped branch promises at least what
  the kept branch promises (`ite_same_index_promise`: same base, indices,
  constant and flag). At sea-mlir cfe9cc3 the C++ rule keeps a branch only
  when `samePromise` agrees (`SamePromise`, `ite_same_samePromise`); at
  5d4c546 it fired without that check, and
  `SeaMTest.Pointer.IteSameExamples.ite_same_not_preserving` is such a firing
  that breaks it;
* `ptrindex.absorb-k` does not preserve it: the kept node is the inner
  flagged node, whose promise the original read did not read
  (`absorbK_promiseHolds`; control
  `SeaMTest.Pointer.PromiseReadingExamples.absorbK_not_preserving`).

The reading is local: it covers the read at the top of the term and the
reads that value ites select, not reads nested in subterms. The alignment a
wide read carries is the second term-level promise; `Term.alignHolds` reads
it the same way. -/
namespace SeaM.Pointer
open SeaM.Premises

/-- The promise reading of a term, as the C++ consumer reads it
(`accessPtrIndexPremise`). An ite reads the branch its condition selects.
A flagged node reads its promise P1-P3; the promise does not mention `K`. An
unflagged node and any other leaf read nothing. A read (`select`,
`wselect`) reads its address. -/
def Term.promiseHolds {n : Nat} : {s : PTy} → Term n s → Environment n → Prop
  | _, .ite c t e, ρ => if c.eval ρ then t.promiseHolds ρ else e.promiseHolds ρ
  | _, .index b xs c _ f, ρ => f ≠ .plain → IndexPromise b xs c f ρ
  | _, .select _ a, ρ => a.promiseHolds ρ
  | _, .wselect _ _ a _, ρ => a.promiseHolds ρ
  | _, _, _ => True

/-- The obligation of a rewrite `t → u` for the promise reading: on every
path, `u` reads only promises that `t` read. A rule that uses the promise of
`u` then uses a fact the program stated on that path. -/
def PromisePreserving {n : Nat} {s : PTy} (t u : Term n s) : Prop :=
  ∀ ρ, t.promiseHolds ρ → u.promiseHolds ρ

theorem PromisePreserving.refl {n : Nat} {s : PTy} (t : Term n s) : PromisePreserving t t :=
  fun _ h => h

theorem PromisePreserving.trans {n : Nat} {s : PTy} {t u v : Term n s}
    (h₁ : PromisePreserving t u) (h₂ : PromisePreserving u v) : PromisePreserving t v :=
  fun ρ h => h₂ ρ (h₁ ρ h)

@[simp] theorem Term.promiseHolds_ite {n : Nat} {s : PTy} (c : Term n .bool) (t e : Term n s)
    (ρ : Environment n) :
    (Term.ite c t e).promiseHolds ρ = if c.eval ρ then t.promiseHolds ρ else e.promiseHolds ρ := by
  simp only [Term.promiseHolds]

@[simp] theorem Term.promiseHolds_index {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) (ρ : Environment n) :
    (Term.index b xs c k f).promiseHolds ρ = (f ≠ .plain → IndexPromise b xs c f ρ) := by
  simp only [Term.promiseHolds]

@[simp] theorem Term.promiseHolds_select {n : Nat} (m : Term n .memory) (a : Term n .ptr)
    (ρ : Environment n) : (Term.select m a).promiseHolds ρ = a.promiseHolds ρ := by
  simp only [Term.promiseHolds]

@[simp] theorem Term.promiseHolds_wselect {n : Nat} (w : Width n) (m : Term n .memory)
    (a : Term n .ptr) (al : Nat) (ρ : Environment n) :
    (Term.wselect w m a al).promiseHolds ρ = a.promiseHolds ρ := by
  simp only [Term.promiseHolds]

/-- An unflagged node reads no promise, so every rewrite into one preserves
the reading (`ptrindex.fold-dropped-flags`, `ptrindex.merge`). -/
theorem PromisePreserving.to_plain {n : Nat} (t : Term n .ptr) (b : Term n .ptr)
    (xs : Indices n) (c k : Int) : PromisePreserving t (.index b xs c k .plain) := by
  intro ρ _
  simp

/-- A promise depends on its base only through the base's address. -/
theorem indexPromise_congr_base {n : Nat} {a a' : Term n .ptr} {ρ : Environment n}
    (h : a.eval ρ = a'.eval ρ) (xs : Indices n) (c : Int) (f : IndexFlag) :
    IndexPromise a xs c f ρ ↔ IndexPromise a' xs c f ρ := by
  constructor <;> intro hp
  · exact ⟨hp.positive_width, hp.products, hp.total, by rw [← h]; exact hp.address⟩
  · exact ⟨hp.positive_width, hp.products, hp.total, by rw [h]; exact hp.address⟩

/-! ## The reading agrees with the stride walk's path premise -/

/-- Through the ite spine, the reading is the reading of the selected leaf. -/
theorem ATree.promiseHolds_toTerm {n : Nat} (ρ : Environment n) (T : ATree n) :
    T.toTerm.promiseHolds ρ ↔ (T.sel ρ).promiseHolds ρ := by
  induction T with
  | leaf a => rfl
  | node c t e iht ihe =>
    simp only [ATree.toTerm, ATree.sel, Term.promiseHolds_ite]
    cases c.eval ρ <;> simp [iht, ihe]

/-- **The reading is the walk's premise.** When R-STRIDE's walk fires
(`strideApartEntry`), the reading of the read address is the promise part of
the path premise of `strideApartEntry_sound` and `Term.smap_stride_skip_walk`:
the selected leaf, a node over `b`, keeps its promise P1-P3. The walk
admits only flagged leaves over `b`, so the two agree on every path. -/
theorem strideApartEntry_promiseHolds_iff {n : Nat} {κ : Type} [DecidableEq κ]
    {key : Term n (.bv n) → κ} {beq : Term n .ptr → Term n .ptr → Bool}
    (hk : KeySound key) (hb : PtrEqSound beq) {maxLeaves : Nat} {ap : Bool}
    {b : Term n .ptr} {idx : ATree n} {bv size o : Int} {p : Bool}
    (h : strideApartEntry key beq maxLeaves ap b bv size o idx = some p) (ρ : Environment n) :
    idx.toTerm.promiseHolds ρ ↔
      ∀ xs c k f, idx.sel ρ = .index b xs c k f → IndexPromise b xs c f ρ := by
  have hsel : (strideLeaf key beq b o (bv + size - 2 ^ n) bv (idx.sel ρ)).isSome := by
    unfold strideApartEntry at h
    split at h
    · simp at h
    dsimp only at h
    split at h
    · simp at h
    split at h
    · rename_i hall
      exact List.all_eq_true.mp hall _ (List.mem_map_of_mem (ATree.sel_mem ρ idx))
    · simp at h
  obtain ⟨xs, c, k, f, _, hl, hf, _, _⟩ := strideLeaf_spec hk hb hsel
  rw [ATree.promiseHolds_toTerm, hl, Term.promiseHolds_index]
  constructor
  · intro hp xs' c' k' f' he
    cases he
    exact hp hf
  · intro hp _
    exact hp xs c k f rfl

/-- `row.smap-abort-stride` with the walk, its promise premise stated as the
promise reading of the read address. -/
theorem Term.smap_stride_skip_walk_reading {n : Nat} {κ : Type} [DecidableEq κ]
    {key : Term n (.bv n) → κ} {beq : Term n .ptr → Term n .ptr → Bool}
    (hk : KeySound key) (hb : PtrEqSound beq) {maxLeaves : Nat} {ap : Bool}
    (m : Term n .memory) (b : Term n .ptr) (idx : ATree n) {bv size o : Int} {p : Bool}
    (v : Term n (.bv 8)) (tail : Entries n)
    (h : strideApartEntry key beq maxLeaves ap b bv size o idx = some p) (ho : 0 ≤ o) :
    Term.ObsEquiv (fun ρ =>
      ((b.eval ρ).addr.toNat : Int) = bv ∧
      (Term.select (.smap m b (.cons o v tail)) idx.toTerm).promiseHolds ρ ∧
      ∀ xs c k f, idx.sel ρ = .index b xs c k f → k ≠ 0 →
        ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
          ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a)
      (.select (.smap m b (.cons o v tail)) idx.toTerm)
      (.select (.smap m b tail) idx.toTerm) := by
  intro ρ ⟨hl, hp, hnw⟩
  rw [Term.promiseHolds_select, strideApartEntry_promiseHolds_iff hk hb h ρ] at hp
  exact Term.smap_stride_skip_walk hk hb m b idx v tail h ho ρ
    ⟨hl, fun xs c k f he => ⟨hp xs c k f he, hnw xs c k f he⟩⟩

/-! ## ite.same -/

/-- `ite.same` keeps the then-branch `t`. It preserves the reading exactly
when, on every path that selects the else-branch `e`, the promise read at `e`
implies the promise read at `t`. -/
theorem ite_same_promise_iff {n : Nat} {s : PTy} (g : Term n .bool) (t e : Term n s) :
    PromisePreserving (.ite g t e) t ↔
      ∀ ρ, g.eval ρ = false → e.promiseHolds ρ → t.promiseHolds ρ := by
  constructor
  · intro h ρ hg he
    exact h ρ (by simpa [hg] using he)
  · intro h ρ hp
    cases hg : g.eval ρ
    · exact h ρ hg (by simpa [hg] using hp)
    · simpa [hg] using hp

/-- **ite.same with agreeing branches.** Two nodes over the same base and
indices, with the same constant `c` and the same flag, read the same promise,
so `ite.same` preserves the reading whatever their `K`: the promise does not
mention `K`. The C++ `sameAddr` does not check the flag
(`SeaMTest.Pointer.IteSameExamples.ite_same_not_preserving`); at sea-mlir
cfe9cc3 `samePromise` does (`ite_same_samePromise`). -/
theorem ite_same_index_promise {n : Nat} (g : Term n .bool) (b : Term n .ptr) (xs : Indices n)
    (c k k' : Int) (f : IndexFlag) :
    PromisePreserving (.ite g (.index b xs c k f) (.index b xs c k' f)) (.index b xs c k f) :=
  (ite_same_promise_iff _ _ _).mpr (fun _ _ h => by simpa using h)

/-- The term reads no promise on any path: every node of its ite / read spine
is unflagged. C++ `!holdsPromise(t)` (no flagged node at any depth,
`SeaMRules.hh:5068-5084`) implies it. -/
def Term.promiseFree {n : Nat} : {s : PTy} → Term n s → Bool
  | _, .ite _ t e => t.promiseFree && e.promiseFree
  | _, .index _ _ _ _ f => f == .plain
  | _, .select _ a => a.promiseFree
  | _, .wselect _ _ a _ => a.promiseFree
  | _, _ => true

/-- A promise-free term reads `True` on every path. -/
theorem Term.promiseHolds_of_promiseFree {n : Nat} {s : PTy} (t : Term n s)
    (h : t.promiseFree = true) (ρ : Environment n) : t.promiseHolds ρ := by
  fun_induction Term.promiseFree t with
  | case1 _ c t e iht ihe =>
    simp only [Bool.and_eq_true] at h
    rw [Term.promiseHolds_ite]
    split
    · exact iht h.1
    · exact ihe h.2
  | case2 b xs c k f =>
    simp only [beq_iff_eq] at h
    simp [h]
  | case3 m a ih => simpa using ih h
  | case4 w m a al ih => simpa using ih h
  | case5 =>
    unfold Term.promiseHolds
    split
    all_goals first
      | trivial
      | (exfalso; rename_i h1 h2 h3 h4
         first
          | exact h1 _ _ _ rfl
          | exact h2 _ _ _ _ _ rfl HEq.rfl
          | exact h3 _ _ rfl HEq.rfl
          | exact h4 _ _ _ _ rfl HEq.rfl)

/-- Two index lists with the same `(index, stride)` pairs in another order. -/
inductive Indices.Perm {n : Nat} : Indices n → Indices n → Prop
  | nil : Indices.Perm .nil .nil
  | cons (x : Term n (.bv n)) (s : Int) {xs ys : Indices n} :
      Indices.Perm xs ys → Indices.Perm (.cons x s xs) (.cons x s ys)
  | swap (x : Term n (.bv n)) (s : Int) (y : Term n (.bv n)) (t : Int) (xs : Indices n) :
      Indices.Perm (.cons x s (.cons y t xs)) (.cons y t (.cons x s xs))
  | trans {xs ys zs : Indices n} : Indices.Perm xs ys → Indices.Perm ys zs → Indices.Perm xs zs

theorem Indices.Perm.integerSum {n : Nat} {xs ys : Indices n} (h : Indices.Perm xs ys)
    (f : IndexFlag) (ρ : Environment n) : xs.integerSum f ρ = ys.integerSum f ρ := by
  induction h with
  | nil => rfl
  | cons x s _ ih => simp only [Indices.integerSum, ih]
  | swap x s y t xs => simp only [Indices.integerSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Indices.Perm.productsFit {n : Nat} {xs ys : Indices n} (h : Indices.Perm xs ys)
    (f : IndexFlag) (ρ : Environment n) : xs.productsFit f ρ ↔ ys.productsFit f ρ := by
  induction h with
  | nil => exact Iff.rfl
  | cons x s _ ih => simp only [Indices.productsFit, ih]
  | swap x s y t xs =>
    simp only [Indices.productsFit]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A promise does not depend on the order of the index pairs. -/
theorem Indices.Perm.indexPromise {n : Nat} {xs ys : Indices n} (h : Indices.Perm xs ys)
    (b : Term n .ptr) (c : Int) (f : IndexFlag) (ρ : Environment n) :
    IndexPromise b xs c f ρ ↔ IndexPromise b ys c f ρ := by
  have hs := h.integerSum f ρ
  constructor
  · intro hp
    exact ⟨hp.positive_width, (h.productsFit f ρ).mp hp.products, hs ▸ hp.total, hs ▸ hp.address⟩
  · intro hp
    exact ⟨hp.positive_width, (h.productsFit f ρ).mpr hp.products, hs ▸ hp.total, hs ▸ hp.address⟩

/-- C++ `samePromise(t, e)` (sea-mlir cfe9cc3, `SeaMRules.hh:5086-5120`), as a
relation: `SamePromise t e u` when `ite.same` may keep `u` for `ite(c, t, e)`.
The four cases of the C++: `t == e`; `t` without a promise (kept); `e`
without a promise (kept); two nodes of one operator (flag), base, constant
and byte offset whose `(index, stride)` pairs agree in any order. The C++
tests are at least as strong: `holdsPromise` looks at every depth (and gives
up to "has a promise" past 4096 nodes), and the nodes case also asks for
equal byte offsets, which `ite_same_index_promise` shows the reading does not
need. -/
inductive SamePromise {n : Nat} : {s : PTy} → Term n s → Term n s → Term n s → Prop
  | same {s : PTy} (t : Term n s) : SamePromise t t t
  | thenFree {s : PTy} {t : Term n s} (e : Term n s) : t.promiseFree = true → SamePromise t e t
  | elseFree {s : PTy} (t : Term n s) {e : Term n s} : e.promiseFree = true → SamePromise t e e
  | nodes (b : Term n .ptr) {xs ys : Indices n} (c k : Int) (f : IndexFlag) :
      Indices.Perm xs ys → SamePromise (.index b xs c k f) (.index b ys c k f) (.index b xs c k f)

/-- **`ite.same` at sea-mlir cfe9cc3 preserves the promise reading.** Every
branch `samePromise` keeps reads only promises the original read on the
same path. -/
theorem ite_same_samePromise {n : Nat} {s : PTy} (g : Term n .bool) {t e u : Term n s}
    (h : SamePromise t e u) : PromisePreserving (.ite g t e) u := by
  cases h with
  | same => exact (ite_same_promise_iff _ _ _).mpr (fun _ _ h => h)
  | thenFree _ ht =>
    exact (ite_same_promise_iff _ _ _).mpr (fun ρ _ _ => Term.promiseHolds_of_promiseFree _ ht ρ)
  | elseFree _ he => exact fun ρ _ => Term.promiseHolds_of_promiseFree _ he ρ
  | nodes b c k f hp =>
    refine (ite_same_promise_iff _ _ _).mpr (fun ρ _ hy => ?_)
    simp only [Term.promiseHolds_index] at hy ⊢
    exact fun hf => (hp.indexPromise b c f ρ).mpr (hy hf)


/-! ## ptrindex.pull-ite and ptrindex.pull-ite-index -/

/-- `ptrindex.pull-ite` pushes a node over an ite base into the branches with
its flag. Each branch node reads its promise under its guard, and that is the
promise the original node read on that path: the reading is unchanged. -/
theorem index_base_ite_promise_iff {n : Nat} (g : Term n .bool) (p q : Term n .ptr)
    (xs : Indices n) (c k : Int) (f : IndexFlag) (ρ : Environment n) :
    (Term.index (.ite g p q) xs c k f).promiseHolds ρ ↔
      (Term.ite g (.index p xs c k f) (.index q xs c k f)).promiseHolds ρ := by
  rw [Term.promiseHolds_index, indexPromise_ite_iff]
  cases hg : g.eval ρ <;> simp [hg]

theorem index_base_ite_promise {n : Nat} (g : Term n .bool) (p q : Term n .ptr)
    (xs : Indices n) (c k : Int) (f : IndexFlag) :
    PromisePreserving (.index (.ite g p q) xs c k f)
      (.ite g (.index p xs c k f) (.index q xs c k f)) :=
  fun ρ => (index_base_ite_promise_iff g p q xs c k f ρ).mp

/-- `ptrindex.pull-ite-index`, the ite at the first index: the reading is
unchanged, as for an ite base. -/
theorem index_index_ite_promise {n : Nat} (g : Term n .bool) (x y : Term n (.bv n))
    (s : Int) (xs : Indices n) (b : Term n .ptr) (c k : Int) (f : IndexFlag) :
    PromisePreserving (.index b (.cons (.ite g x y) s xs) c k f)
      (.ite g (.index b (.cons x s xs) c k f) (.index b (.cons y s xs) c k f)) := by
  intro ρ h
  rw [Term.promiseHolds_index, indexPromise_index_ite_iff] at h
  cases hg : g.eval ρ <;> simp_all

/-! ## ptrindex.fold -/

/-- `ptrindex.fold` keeping its flag: the folded node reads a promise implied
by the original's (the numeral read with the flag's own reading). When the
C++ drops the flag instead (`ptrindex.fold-dropped-flags`), the result is
unflagged and `PromisePreserving.to_plain` applies. -/
theorem index_fold_promise {n : Nat} (b : Term n .ptr) (pre post : Indices n)
    (v : BitVec n) (s c k : Int) (f : IndexFlag) :
    PromisePreserving
      (.index b (IndexNormalization.Indices.append pre (.cons (.bv v) s post)) c k f)
      (.index b (IndexNormalization.Indices.append pre post) (c + s * indexInteger f v) k f) := by
  intro ρ h hf
  exact IndexNormalization.indexPromise_fold b pre post v s c f ρ (h hf)

/-! ## ptrindex.absorb-k -/

/-- `ptrindex.absorb-k` replaces an unflagged constant-only node over a
flagged node by the flagged node with a new `K`. The result reads the inner
node's promise, which the original, an unflagged leaf, did not read. So
absorb-k is not `PromisePreserving` (control
`SeaMTest.Pointer.PromiseReadingExamples.absorbK_not_preserving`); its
obligation is that the inner node's promise is a program fact on the path.
The `K` it writes is reduced mod `2^n`, which the promise ignores but
R-STRIDE's integer reading of `K` does not
(`SeaM.Pointer.ViewRewrites.absorbK_int_iff`). -/
theorem absorbK_promiseHolds {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c' k' c k : Int) (f : IndexFlag) (r : Term n .ptr)
    (h : ViewRewrites.absorbK (.index (.index b xs c' k' f) .nil c k .plain) = some r)
    (ρ : Environment n) :
    r.promiseHolds ρ ↔ (Term.index b xs c' k' f).promiseHolds ρ := by
  simp only [ViewRewrites.absorbK] at h
  split at h
  · cases h
    simp
  · cases h

/-! ## Reads: row.leaf-split, row.leaf-split-node, wide.ite -/

/-- The split of a read evaluates the read at the selected leaf
(`ATree.eval_split`); its reading is likewise the reading of the read at the
selected leaf, given a residual that reads so on the paths that select an
undecided leaf. -/
theorem ATree.promiseHolds_split {n : Nat} {s : PTy} (u : Term n .ptr → Bool)
    (rd : Term n .ptr → Term n s) (res : Term n s) (ρ : Environment n) (T : ATree n)
    (hres : u (T.sel ρ) = true → (res.promiseHolds ρ ↔ (rd (T.sel ρ)).promiseHolds ρ)) :
    (T.split u rd res).promiseHolds ρ ↔ (rd (T.sel ρ)).promiseHolds ρ := by
  induction T with
  | leaf a =>
    simp only [ATree.split, ATree.sel] at hres ⊢
    cases hu : u a
    · rfl
    · exact hres hu
  | node c t e iht ihe =>
    by_cases hd : (ATree.node c t e).hasD u = true
    · simp only [ATree.sel] at hres
      simp only [ATree.split, hd, ↓reduceIte, Term.promiseHolds_ite, ATree.sel]
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact ihe hres
      · simp only [hc, ↓reduceIte] at hres ⊢; exact iht hres
    · have hd' : (ATree.node c t e).hasD u = false := by simpa using hd
      simp only [ATree.split, hd, Bool.false_eq_true, ↓reduceIte]
      exact hres (ATree.sel_undecided u ρ _ hd')

/-- A read context that reads its address: `select` and `wselect`. -/
def ReadsAddress {n : Nat} {s : PTy} (rd : Term n .ptr → Term n s) : Prop :=
  ∀ ρ a, (rd a).promiseHolds ρ ↔ a.promiseHolds ρ

theorem ReadsAddress.select {n : Nat} (m : Term n .memory) :
    ReadsAddress (fun a => Term.select m a) := fun _ _ => Iff.rfl

theorem ReadsAddress.wselect {n : Nat} (w : Width n) (m : Term n .memory) (al : Nat) :
    ReadsAddress (fun a => Term.wselect w m a al) := fun _ _ => Iff.rfl

/-- **`row.leaf-split`, `row.leaf-split-partial`**: the split read at an ite
address reads, on every path, the promise of the leaf that path selects,
which is what the read at the ite read. The residual read at the pruned ite
selects the same leaf (`ATree.sel_pruned`). -/
theorem ATree.split_promise_iff {n : Nat} {s : PTy} (u : Term n .ptr → Bool)
    (rd : Term n .ptr → Term n s) (hrd : ReadsAddress rd) (T : ATree n) (ρ : Environment n) :
    (rd T.toTerm).promiseHolds ρ ↔ (T.split u rd (rd (T.pruned u).toTerm)).promiseHolds ρ := by
  rw [ATree.promiseHolds_split u rd _ ρ T, hrd, hrd, ATree.promiseHolds_toTerm]
  intro hu
  rw [hrd, hrd, ATree.promiseHolds_toTerm, ATree.sel_pruned u ρ T hu]

theorem ATree.split_promise {n : Nat} {s : PTy} (u : Term n .ptr → Bool)
    (rd : Term n .ptr → Term n s) (hrd : ReadsAddress rd) (T : ATree n) :
    PromisePreserving (rd T.toTerm) (T.split u rd (rd (T.pruned u).toTerm)) :=
  fun ρ => (ATree.split_promise_iff u rd hrd T ρ).mp

/-- **`row.leaf-split-node`**: for an address `N(ite, x...)` the split pushes
the node, with its flag, into every leaf read (`leafAddr`). On each path the
pushed node reads the promise of the original node: its base differs only
by the ite the path resolves. -/
theorem ATree.split_node_promise_iff {n : Nat} {s : PTy} (u : Term n .ptr → Bool)
    (rd : Term n .ptr → Term n s) (hrd : ReadsAddress rd) (xs : Indices n) (c k : Int)
    (f : IndexFlag) (T : ATree n) (ρ : Environment n) :
    (rd (.index T.toTerm xs c k f)).promiseHolds ρ ↔
      (T.split u (fun a => rd (.index a xs c k f))
        (rd (.index (T.pruned u).toTerm xs c k f))).promiseHolds ρ := by
  rw [ATree.promiseHolds_split u _ _ ρ T, hrd, hrd, Term.promiseHolds_index,
    Term.promiseHolds_index, indexPromise_congr_base (ATree.eval_toTerm ρ T)]
  intro hu
  rw [hrd, hrd, Term.promiseHolds_index, Term.promiseHolds_index,
    indexPromise_congr_base (ATree.eval_toTerm ρ _), ATree.sel_pruned u ρ T hu]

theorem ATree.split_node_promise {n : Nat} {s : PTy} (u : Term n .ptr → Bool)
    (rd : Term n .ptr → Term n s) (hrd : ReadsAddress rd) (xs : Indices n) (c k : Int)
    (f : IndexFlag) (T : ATree n) :
    PromisePreserving (rd (.index T.toTerm xs c k f))
      (T.split u (fun a => rd (.index a xs c k f)) (rd (.index (T.pruned u).toTerm xs c k f))) :=
  fun ρ => (ATree.split_node_promise_iff u rd hrd xs c k f T ρ).mp

/-- `row.leaf-split-node` on one ite (the binary instance of
`Term.select_node_ite_base`): `N(ite(c, b1, b2), x)` with flag `f` becomes the
ite of the reads at `N(b1, x)` and `N(b2, x)`, both with `f`. -/
theorem select_node_ite_base_promise {n : Nat} (m : Term n .memory) (cnd : Term n .bool)
    (b1 b2 : Term n .ptr) (xs : Indices n) (c k : Int) (f : IndexFlag) :
    PromisePreserving (.select m (.index (.ite cnd b1 b2) xs c k f))
      (.ite cnd (.select m (.index b1 xs c k f)) (.select m (.index b2 xs c k f))) := by
  intro ρ h
  rw [Term.promiseHolds_select, index_base_ite_promise_iff] at h
  cases hc : cnd.eval ρ <;> simp_all

/-- The alignment reading of a term: a wide read with alignment `al ≥ 2`
reads that its address is `al`-aligned, through the value ites that select
it. This is the read part of the C++ `accessAligns` (`SeaMRules.hh:2256-2265`,
which tests `addr & (al - 1) = 0`, the same for a power of two). The C++
also reads the alignment of a `wstore` directly under the read; this reading
leaves that part out. -/
def Term.alignHolds {n : Nat} : {s : PTy} → Term n s → Environment n → Prop
  | _, .ite c t e, ρ => if c.eval ρ then t.alignHolds ρ else e.alignHolds ρ
  | _, .wselect _ _ a al, ρ => 2 ≤ al → Aligned (a.eval ρ).addr al
  | _, _, _ => True

/-- **`wide.ite`** (`SeaMRules.hh:3316-3322`): a wide read over a memory ite
becomes the ite of two reads with the read's alignment (`promisedAlign`) and
address. Both readings are unchanged: each branch reads the address and the
alignment of the original read. -/
theorem wselect_mem_ite_reading {n : Nat} (w : Width n) (c : Term n .bool)
    (m₁ m₂ : Term n .memory) (a : Term n .ptr) (al : Nat) (ρ : Environment n) :
    ((Term.wselect w (.ite c m₁ m₂) a al).promiseHolds ρ ↔
        (Term.ite c (.wselect w m₁ a al) (.wselect w m₂ a al)).promiseHolds ρ) ∧
      ((Term.wselect w (.ite c m₁ m₂) a al).alignHolds ρ ↔
        (Term.ite c (.wselect w m₁ a al) (.wselect w m₂ a al)).alignHolds ρ) := by
  cases c.eval ρ <;> simp [Term.promiseHolds, Term.alignHolds]

theorem wselect_mem_ite_promise {n : Nat} (w : Width n) (c : Term n .bool)
    (m₁ m₂ : Term n .memory) (a : Term n .ptr) (al : Nat) :
    PromisePreserving (.wselect w (.ite c m₁ m₂) a al)
      (.ite c (.wselect w m₁ a al) (.wselect w m₂ a al)) :=
  fun ρ => (wselect_mem_ite_reading w c m₁ m₂ a al ρ).1.mp

/-- `leafTree` pairs the read address `j` with its ite leaves: the reading of
`j` is the reading of the read leaf the path selects. -/
theorem Pairs.promiseHolds_sel {n : Nat} {i j : Term n .ptr} {T : PTree n} (h : Pairs i j T)
    (ρ : Environment n) : j.promiseHolds ρ ↔ (T.sel ρ).2.promiseHolds ρ := by
  induction h with
  | leaf => exact Iff.rfl
  | both c _ _ iht ihe =>
    simp only [PTree.sel, Term.promiseHolds_ite]
    cases c.eval ρ <;> simp [iht, ihe]
  | left c _ _ iht ihe =>
    simp only [PTree.sel]
    cases c.eval ρ
    · simpa using ihe
    · simpa using iht
  | right c _ _ iht ihe =>
    simp only [PTree.sel, Term.promiseHolds_ite]
    cases c.eval ρ <;> simp [iht, ihe]

/-- **The open leaf of `wide.ite-split`** (`SeaMRules.hh:2643-2646`) reads at
the read leaf `lj` with the read's alignment. On the path that selects the
pair, the open leaf reads the promise and the alignment the original read
read. -/
theorem wite_leaf_open_reading {n : Nat} {i j : Term n .ptr} {T : PTree n} (h : Pairs i j T)
    (r : Width n) (m : Term n .memory) (al : Nat) (ρ : Environment n) :
    ((Term.wselect r m j al).promiseHolds ρ ↔
        (Term.wselect r m (T.sel ρ).2 al).promiseHolds ρ) ∧
      ((Term.wselect r m j al).alignHolds ρ ↔
        (Term.wselect r m (T.sel ρ).2 al).alignHolds ρ) := by
  refine ⟨by simpa using h.promiseHolds_sel ρ, ?_⟩
  simp only [Term.alignHolds, (h.sel_eval ρ).2]

end SeaM.Pointer
