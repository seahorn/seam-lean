-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Passes.Program

/-! # sea-drop-fresh-memhavoc

C++: sea-mlir 5d4c546 `lib/Transforms/DropFreshMemHavoc.cpp` for `cppDrop`;
sea-mlir cfe9cc3 for `abDrop` (section 4). At 5d4c546 the pass
removes a `memhavoc` of an object whose memory chain, back to a
`sea.mem.nondet`, passes no update of that object (`fresh`, :162-211), in
forward order (:266-288). It reports A-SEP reliance (kDropFreshInbAttr) only
when the chain passed an update or the range is not provably in the object
(`hasUpdate || !rangeInObject`, :285-286).

1. `drop_havoc_iff` is the meaning-preservation condition: removing a
   `memhavoc` keeps `Fails` when no statement before it touches (reads or
   writes) one of its cells. The range need not lie in the object.
2. `cppDrop` models the C++ pass on straight-line code. Its freshness test
   looks at updates only, and its report skips drops with no update before
   them. `SeaMTest.Passes.DropFreshMemHavoc` has two controls where `cppDrop`
   changes `Fails` without a report: a read through the same object (the
   double havoc, `doubleHavoc_*`) and a read through another
   provenance (`xprov_*`; it breaks A-SEP, which the pass does not report).
3. `fixDrop` is the corrected pass: a havoc is dropped only if nothing
   before it accesses its object (reads included), and the drop counts as
   A-SEP reliance whenever anything at all was accessed before it.
   `fixDrop_sound`: `Fails` is preserved if the count is `0`, or under A-SEP
   of the original program's accesses.
4. `abDrop` models the pass at sea-mlir cfe9cc3 on straight-line code: it
   drops exactly what `fixDrop` drops and counts at least what `fixDrop`
   counts (`abDropAux_fix`), so `abDrop_sound` follows from `fixDrop_sound`. -/
namespace SeaM.Passes

open SeaM.Premises

/-! ## The meaning-preservation condition -/

/-- **Dropping a memhavoc.** If no statement of `pre` touches a cell of the
havoc's range and its site is used nowhere else, then the program fails with
the havoc iff it fails without it. -/
theorem drop_havoc_iff {n : Nat} (R : Registry n) (pre post : Prog) (p : Ptr)
    (len site : Nat)
    (hpre : ∀ s ∈ pre, ∀ x, s.Touches R x → ¬ distance (addr R p) x < len)
    (hsite : site ∉ sites (pre ++ post)) :
    Fails R (pre ++ Stmt.havoc p len site :: post) ↔ Fails R (pre ++ post) := by
  let C : Address n → Prop := fun x => distance (addr R p) x < len
  have hpre' : ∀ s ∈ pre, ∀ x, s.Touches R x → ¬ C x := hpre
  rw [sites_append] at hsite
  constructor
  · rintro ⟨m0, h, hf⟩
    -- the initial memory that already holds the havoc's values
    let m0' : Memory n := fun x => if C x then h site x else m0 x
    refine ⟨m0', h, ?_⟩
    rw [run_append] at hf ⊢
    simp only [run] at hf
    obtain ⟨hr, hok, hm⟩ := run_agree R h C pre hpre' (State.init m0) (State.init m0')
      rfl rfl (fun x hx => by simp [State.init, m0', C, hx])
    have hst : step R h (.havoc p len site) (run R h pre (State.init m0)) =
        run R h pre (State.init m0') := by
      apply State.ext'
      · funext x
        simp only [step, havocMem]
        by_cases hx : C x
        · simp only [show distance (addr R p) x < len from hx, ↓reduceIte]
          rw [run_frame R h C pre hpre' _ x hx]
          simp [State.init, m0', hx]
        · simp only [show ¬ distance (addr R p) x < len from hx, ↓reduceIte]
          exact hm x hx
      · exact hr
      · exact hok
    rw [hst] at hf
    exact hf
  · rintro ⟨m0, h, hf⟩
    -- the oracle that havocs to the current contents
    let h' : Oracle n := fun s => if s = site then m0 else h s
    have hs : ∀ s ∈ sites pre ++ sites post, h' s = h s := by
      intro s hm
      have : s ≠ site := fun he => hsite (he ▸ hm)
      simp [h', this]
    refine ⟨m0, h', ?_⟩
    rw [run_append] at hf ⊢
    simp only [run]
    have hpre_eq := run_oracle R h' h pre (fun s hm => hs s (List.mem_append_left _ hm))
      (State.init m0)
    have hid : step R h' (.havoc p len site) (run R h' pre (State.init m0)) =
        run R h' pre (State.init m0) := by
      refine State.ext' ?_ rfl rfl
      funext x
      simp only [step, havocMem, h', ↓reduceIte]
      split
      · next hx => exact (run_frame R h' C pre hpre' (State.init m0) x hx).symm
      · rfl
    rw [hid, hpre_eq, run_oracle R h' h post (fun s hm => hs s (List.mem_append_right _ hm))]
    exact hf

/-! ## The C++ pass, on straight-line code -/

/-- C++ `fresh` (:162-211): no update before the havoc writes its object. On
straight-line code every earlier kept statement is on the havoc's memory
chain, and an update writes `p.prov`'s object iff its pointer has that
provenance (`allocationOf`, :113-119). -/
def cppFresh (kept : Prog) (p : Ptr) : Bool :=
  kept.all fun s => s.isUpdate → (s.ptr?.map Ptr.prov) ≠ some p.prov

/-- C++ `rangeInObject` (:242-252): the address is the allocation itself
(offset 0) and the constant length is at most its size. -/
def rangeInObject {n : Nat} (R : Registry n) (p : Ptr) (len : Nat) : Bool :=
  p.off == 0 && decide (len ≤ (R p.prov).size)

/-- The C++ pass (:254-294): forward over the havocs, a dropped havoc is gone
for the later ones (it is replaced by its input memory, :287). The count is
kDropFreshInbAttr, the drops reported as A-SEP reliance. -/
def cppDropAux {n : Nat} (R : Registry n) : Prog → Prog → Nat → Prog × Nat
  | kept, [], c => (kept, c)
  | kept, .havoc p len site :: rest, c =>
    if cppFresh kept p then
      cppDropAux R kept rest
        (if kept.any Stmt.isUpdate || !rangeInObject R p len then c + 1 else c)
    else cppDropAux R (kept ++ [.havoc p len site]) rest c
  | kept, s :: rest, c => cppDropAux R (kept ++ [s]) rest c

def cppDrop {n : Nat} (R : Registry n) (P : Prog) : Prog × Nat := cppDropAux R [] P 0

/-! ## The corrected pass -/

/-- Corrected freshness: nothing before the havoc accesses its object, reads
included. -/
def fixFresh (kept : Prog) (p : Ptr) : Bool :=
  kept.all fun s => (s.ptr?.map Ptr.prov) ≠ some p.prov

/-- The corrected pass. A drop is premise-free only if nothing at all was
accessed before it; otherwise it counts as A-SEP reliance (an access through
another provenance may have touched the havoc's cells). `rangeInObject` is
not needed. -/
def fixDropAux : Prog → Prog → Nat → Prog × Nat
  | kept, [], c => (kept, c)
  | kept, .havoc p len site :: rest, c =>
    if fixFresh kept p then
      fixDropAux kept rest (if kept.any (fun s => s.ptr?.isSome) then c + 1 else c)
    else fixDropAux (kept ++ [.havoc p len site]) rest c
  | kept, s :: rest, c => fixDropAux (kept ++ [s]) rest c

def fixDrop (P : Prog) : Prog × Nat := fixDropAux [] P 0

theorem fixDropAux_count_le : ∀ (rest kept : Prog) (c : Nat), c ≤ (fixDropAux kept rest c).2
  | [], _, _ => Nat.le_refl _
  | .havoc p len site :: rest, kept, c => by
    simp only [fixDropAux]
    split
    · split
      · exact Nat.le_trans (Nat.le_succ c) (fixDropAux_count_le rest kept _)
      · exact fixDropAux_count_le rest kept _
    · exact fixDropAux_count_le rest _ _
  | .const .. :: rest, kept, c => fixDropAux_count_le rest _ _
  | .load .. :: rest, kept, c => fixDropAux_count_le rest _ _
  | .store .. :: rest, kept, c => fixDropAux_count_le rest _ _
  | .assertEq .. :: rest, kept, c => fixDropAux_count_le rest _ _

/-- The cells a havoc touches are its range. -/
theorem touches_havoc {n : Nat} (R : Registry n) (p : Ptr) (len site : Nat) (x : Address n) :
    (Stmt.havoc p len site).Touches R x ↔ distance (addr R p) x < len := by
  constructor
  · rintro ⟨a, ha, hx⟩
    simp only [Stmt.access, Option.some.injEq] at ha
    subst ha
    exact (span_iff_distance _ _ _).mp hx
  · intro hx
    exact ⟨_, rfl, (span_iff_distance _ _ _).mpr hx⟩

theorem access_prov {n : Nat} (R : Registry n) (s : Stmt) (a : Access n)
    (h : s.access R = some a) : s.ptr?.map Ptr.prov = some a.prov := by
  cases s <;> simp only [Stmt.access, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem access_isSome {n : Nat} (R : Registry n) (s : Stmt) (a : Access n)
    (h : s.access R = some a) : s.ptr?.isSome = true := by
  cases s <;> simp_all [Stmt.access, Stmt.ptr?]

/-- One step of the corrected pass: the prefix touches no cell of the havoc,
by the count case or by A-SEP. -/
theorem fix_prefix_untouched {n : Nat} (R : Registry n) (P0 kept rest : Prog) (p : Ptr)
    (len site : Nat)
    (hsub : ∀ s ∈ kept ++ Stmt.havoc p len site :: rest, s ∈ P0)
    (hfresh : fixFresh kept p = true)
    (hprem : kept.any (fun s => s.ptr?.isSome) = false ∨ ASep (accesses R P0)) :
    ∀ s ∈ kept, ∀ x, s.Touches R x → ¬ distance (addr R p) x < len := by
  intro s hs x ⟨a, ha, hx⟩ hc
  rcases hprem with hnone | hsep
  · have := List.any_eq_false.mp hnone s hs
    rw [access_isSome R s a ha] at this
    exact this rfl
  · have hfs := List.all_eq_true.mp hfresh s hs
    rw [access_prov R s a ha] at hfs
    have hne : a.prov ≠ p.prov := fun he => by simp [he] at hfs
    have hH : accesses R P0 ⟨p.prov, addr R p, len, .write, p.off⟩ :=
      ⟨_, hsub _ (List.mem_append_right _ (List.mem_cons_self ..)), rfl⟩
    have hA : accesses R P0 a := ⟨s, hsub _ (List.mem_append_left _ hs), ha⟩
    exact hsep a _ hA hH hne (Or.inr rfl) x hx ((span_iff_distance _ _ _).mpr hc)

theorem fixDropAux_sound {n : Nat} (R : Registry n) (P0 : Prog) :
    ∀ (rest kept : Prog) (c : Nat),
      (∀ s ∈ kept ++ rest, s ∈ P0) →
      (sites (kept ++ rest)).Nodup →
      ((fixDropAux kept rest c).2 = c ∨ ASep (accesses R P0)) →
      (Fails R (kept ++ rest) ↔ Fails R (fixDropAux kept rest c).1)
  | [], kept, c, _, _, _ => by simp [fixDropAux]
  | .havoc p len site :: rest, kept, c, hsub, hnd, hprem => by
    simp only [fixDropAux] at hprem ⊢
    by_cases hf : fixFresh kept p = true
    · simp only [hf, ↓reduceIte] at hprem ⊢
      have hsite : site ∉ sites (kept ++ rest) := by
        rw [sites_append] at hnd ⊢
        simp only [sites] at hnd
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact (List.nodup_append.mp hnd).2.2 site h1 site (List.mem_cons_self ..) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h2
      have hnd' : (sites (kept ++ rest)).Nodup := by
        rw [sites_append] at hnd ⊢
        simp only [sites] at hnd
        exact List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).1,
          (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2,
          fun a ha b hb => (List.nodup_append.mp hnd).2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      have hsub' : ∀ s ∈ kept ++ rest, s ∈ P0 := fun s hs => hsub s (by
        rcases List.mem_append.mp hs with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hpre : kept.any (fun s => s.ptr?.isSome) = false ∨ ASep (accesses R P0) := by
        rcases hprem with he | hs
        · by_cases hk : kept.any (fun s => s.ptr?.isSome) = true
          · simp only [hk, ↓reduceIte] at he
            have := fixDropAux_count_le rest kept (c + 1)
            omega
          · exact Or.inl (by simpa using hk)
        · exact Or.inr hs
      rw [drop_havoc_iff R kept rest p len site
        (fix_prefix_untouched R P0 kept rest p len site hsub hf hpre) hsite]
      refine fixDropAux_sound R P0 rest kept _ hsub' hnd' ?_
      rcases hprem with he | hs
      · by_cases hk : kept.any (fun s => s.ptr?.isSome) = true
        · simp only [hk, ↓reduceIte] at he
          have := fixDropAux_count_le rest kept (c + 1)
          omega
        · simp only [hk] at he ⊢
          exact Or.inl he
      · exact Or.inr hs
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hprem ⊢
      rw [show kept ++ Stmt.havoc p len site :: rest = (kept ++ [.havoc p len site]) ++ rest
        by simp] at hsub hnd ⊢
      exact fixDropAux_sound R P0 rest _ c hsub hnd hprem
  | .const r v :: rest, kept, c, hsub, hnd, hprem => by
    simp only [fixDropAux] at hprem ⊢
    rw [show kept ++ Stmt.const r v :: rest = (kept ++ [.const r v]) ++ rest by simp] at hsub hnd ⊢
    exact fixDropAux_sound R P0 rest _ c hsub hnd hprem
  | .load r q :: rest, kept, c, hsub, hnd, hprem => by
    simp only [fixDropAux] at hprem ⊢
    rw [show kept ++ Stmt.load r q :: rest = (kept ++ [.load r q]) ++ rest by simp] at hsub hnd ⊢
    exact fixDropAux_sound R P0 rest _ c hsub hnd hprem
  | .store q r :: rest, kept, c, hsub, hnd, hprem => by
    simp only [fixDropAux] at hprem ⊢
    rw [show kept ++ Stmt.store q r :: rest = (kept ++ [.store q r]) ++ rest by simp] at hsub hnd ⊢
    exact fixDropAux_sound R P0 rest _ c hsub hnd hprem
  | .assertEq r t :: rest, kept, c, hsub, hnd, hprem => by
    simp only [fixDropAux] at hprem ⊢
    rw [show kept ++ Stmt.assertEq r t :: rest = (kept ++ [.assertEq r t]) ++ rest by simp]
      at hsub hnd ⊢
    exact fixDropAux_sound R P0 rest _ c hsub hnd hprem

/-- **The corrected pass is sound.** With unique havoc sites, `fixDrop`
preserves `Fails` if it reports no reliance (count `0`), and under A-SEP of
the original program's accesses otherwise. -/
theorem fixDrop_sound {n : Nat} (R : Registry n) (P : Prog) (hnd : (sites P).Nodup)
    (hprem : (fixDrop P).2 = 0 ∨ ASep (accesses R P)) :
    Fails R P ↔ Fails R (fixDrop P).1 := by
  have := fixDropAux_sound R P P [] 0 (fun s hs => by simpa using hs) (by simpa using hnd) hprem
  simpa [fixDrop] using this

/-! ## The pass at sea-mlir cfe9cc3, on straight-line code

At cfe9cc3 (`lib/Transforms/DropFreshMemHavoc.cpp:473-546`) a havoc is dropped
when, for its allocation, no update on its memory chain may write the object
(`fresh`, :216-266) and no read of a version before it may read the object
(`priorAccesses`, :314-390: a load or a memmove source whose pointer may come
from that allocation). On straight-line code with every object allocated
before the program, every earlier kept statement is on the chain or reads a
version of it, and a pointer's allocation is its provenance: that is
`fixFresh`. The drop is counted as A-SEP reliance when any access precedes it
(`acc.any`) or its range is not provably in its object (`rangeInObject`,
:462-471), :520. Not modelled: allocations inside the program and the order
test against them (`HappensBefore`), branches and block arguments, the walk's
coarseness (a read of an earlier version after the havoc), a pointer whose
allocation is unknown (the pass keeps the havoc, or counts the read as reading
the object), `sea.mem.const` roots (kept), and null: under
`--memhavoc-null=noop` a havoc whose pointer may be null is dropped and
counted with the null guards, under `error` it is kept (:493), memset,
memmove and mem.fill (as updates, and a memmove source as a read); accesses wider than one
byte (`Stmt` has one-byte load and store); reset-modified, is-modified and
print ops; a pointer through a select over several allocations (`Ptr` has one
provenance). A havoc whose
block can reach itself is kept (:497), so a dropped havoc runs at most once
per execution, as the one site of `drop_havoc_iff` does. -/

/-- The pass at sea-mlir cfe9cc3 on straight-line code. -/
def abDropAux {n : Nat} (R : Registry n) : Prog → Prog → Nat → Prog × Nat
  | kept, [], c => (kept, c)
  | kept, .havoc p len site :: rest, c =>
    if fixFresh kept p then
      abDropAux R kept rest
        (if kept.any (fun s => s.ptr?.isSome) || !rangeInObject R p len then c + 1 else c)
    else abDropAux R (kept ++ [.havoc p len site]) rest c
  | kept, s :: rest, c => abDropAux R (kept ++ [s]) rest c

def abDrop {n : Nat} (R : Registry n) (P : Prog) : Prog × Nat := abDropAux R [] P 0

/-- `abDrop` drops what `fixDrop` drops and counts at least as much. -/
theorem abDropAux_fix {n : Nat} (R : Registry n) :
    ∀ (rest kept : Prog) (c c' : Nat), c' ≤ c →
      (abDropAux R kept rest c).1 = (fixDropAux kept rest c').1 ∧
        (fixDropAux kept rest c').2 ≤ (abDropAux R kept rest c).2
  | [], _, _, _, h => by simp [abDropAux, fixDropAux, h]
  | .havoc p len site :: rest, kept, c, c', h => by
    simp only [abDropAux, fixDropAux]
    split
    · apply abDropAux_fix R rest kept
      split <;> split <;> simp_all <;> omega
    · exact abDropAux_fix R rest _ c c' h
  | .const .. :: rest, kept, c, c', h => abDropAux_fix R rest _ c c' h
  | .load .. :: rest, kept, c, c', h => abDropAux_fix R rest _ c c' h
  | .store .. :: rest, kept, c, c', h => abDropAux_fix R rest _ c c' h
  | .assertEq .. :: rest, kept, c, c', h => abDropAux_fix R rest _ c c' h

/-- **The pass at sea-mlir cfe9cc3 is sound on straight-line code.** With
unique havoc sites, `abDrop` preserves `Fails` if it reports no reliance
(count `0`), and under A-SEP of the original program's accesses otherwise. -/
theorem abDrop_sound {n : Nat} (R : Registry n) (P : Prog) (hnd : (sites P).Nodup)
    (hprem : (abDrop R P).2 = 0 ∨ ASep (accesses R P)) :
    Fails R P ↔ Fails R (abDrop R P).1 := by
  obtain ⟨h1, h2⟩ := abDropAux_fix R P [] 0 0 (Nat.le_refl _)
  rw [abDrop, h1]
  refine fixDrop_sound R P hnd ?_
  rcases hprem with h | h
  · left; unfold abDrop at h; unfold fixDrop; omega
  · exact Or.inr h
end SeaM.Passes
