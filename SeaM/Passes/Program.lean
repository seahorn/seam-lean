-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Premises

/-! # A straight-line memory program (the pre-VC pass model)

The pre-VC passes of sea-mlir (`lib/Transforms/*.cpp` at 0997b89) rewrite
statements, not terms. This file gives them a small executable program model:
straight-line code over one placed byte memory, single-byte loads and stores
through registers, `memhavoc`, and an equality assertion.

* Pointers are an object (provenance) and a constant integer offset; the
  registry `R` places each object (`addr`). This is the placed memory the VC
  encodes (after sea-place-static all objects share one memory).
* `memhavoc p len site` takes its new contents from the oracle `h site`
  (`site` is the C++ replay key); the initial memory `m0` is arbitrary
  (`sea.mem.nondet`).
* A program fails if some initial memory and some oracle make an assertion
  false (`Fails`), the VC's sat.

Not modelled: branches, joins and loops (C++ block arguments and the
dominance / reachability test `HappensBefore`), allocation positions (every
object exists from the start), null, `sea.mem.const` roots, reads of an
earlier memory version after a later one exists (the model's memory is
linear), several memories. -/
namespace SeaM.Passes

open SeaM.Premises

/-- A pointer: object `prov`, constant integer offset `off`. -/
structure Ptr where
  prov : Nat
  off : Int
  deriving DecidableEq, Repr

/-- One statement. Registers hold bytes. -/
inductive Stmt where
  /-- `r := c` -/
  | const (r : Nat) (c : Byte)
  /-- `r := load m[p]` (one byte) -/
  | load (r : Nat) (p : Ptr)
  /-- `m := store m[p], r` (one byte) -/
  | store (p : Ptr) (r : Nat)
  /-- `m := memhavoc m[p], len [site]` -/
  | havoc (p : Ptr) (len : Nat) (site : Nat)
  /-- `assert r == s` -/
  | assertEq (r s : Nat)
  deriving DecidableEq, Repr

abbrev Prog := List Stmt

/-- The placed address of a pointer. -/
def addr {n : Nat} (R : Registry n) (p : Ptr) : Address n :=
  (R p.prov).base + BitVec.ofInt n p.off

/-- The havoc oracle: one memory per site. -/
abbrev Oracle (n : Nat) := Nat → Memory n

structure State (n : Nat) where
  mem : Memory n
  regs : Nat → Byte
  ok : Bool

def State.init {n : Nat} (m0 : Memory n) : State n := ⟨m0, fun _ => 0, true⟩

/-- `memhavoc`: the cells at circular distance `< len` from `a` take the
oracle's values. -/
def havocMem {n : Nat} (m hv : Memory n) (a : Address n) (len : Nat) : Memory n :=
  fun x => if distance a x < len then hv x else m x

/-- Register update. -/
def setReg (regs : Nat → Byte) (r : Nat) (v : Byte) : Nat → Byte :=
  fun q => if q = r then v else regs q

def step {n : Nat} (R : Registry n) (h : Oracle n) : Stmt → State n → State n
  | .const r c, st => { st with regs := setReg st.regs r c }
  | .load r p, st => { st with regs := setReg st.regs r (st.mem (addr R p)) }
  | .store p r, st => { st with mem := storeByte st.mem (addr R p) (st.regs r) }
  | .havoc p len site, st => { st with mem := havocMem st.mem (h site) (addr R p) len }
  | .assertEq r s, st => { st with ok := st.ok && decide (st.regs r = st.regs s) }

def run {n : Nat} (R : Registry n) (h : Oracle n) : Prog → State n → State n
  | [], st => st
  | s :: P, st => run R h P (step R h s st)

/-- Some execution violates an assertion (the VC is sat). -/
def Fails {n : Nat} (R : Registry n) (P : Prog) : Prop :=
  ∃ (m0 : Memory n) (h : Oracle n), (run R h P (State.init m0)).ok = false

/-- The memory access a statement makes, as a premise `Access`. -/
def Stmt.access {n : Nat} (R : Registry n) : Stmt → Option (Access n)
  | .load _ p => some ⟨p.prov, addr R p, 1, .read, p.off⟩
  | .store p _ => some ⟨p.prov, addr R p, 1, .write, p.off⟩
  | .havoc p len _ => some ⟨p.prov, addr R p, len, .write, p.off⟩
  | _ => none

/-- The access set of a program (addresses are static in this model, so it
is the same for every execution). -/
def accesses {n : Nat} (R : Registry n) (P : Prog) : AccessSet n :=
  fun a => ∃ s ∈ P, s.access R = some a

/-- The pointer a statement accesses memory through, if any. -/
def Stmt.ptr? : Stmt → Option Ptr
  | .load _ p => some p
  | .store p _ => some p
  | .havoc p _ _ => some p
  | _ => none

/-- Does the statement update memory (store, memhavoc)? -/
def Stmt.isUpdate : Stmt → Bool
  | .store .. => true
  | .havoc .. => true
  | _ => false

/-- The havoc sites of a program. -/
def sites : Prog → List Nat
  | [] => []
  | .havoc _ _ s :: P => s :: sites P
  | _ :: P => sites P

/-- A statement touches cell `x` (reads or writes it). -/
def Stmt.Touches {n : Nat} (R : Registry n) (s : Stmt) (x : Address n) : Prop :=
  ∃ a, s.access R = some a ∧ a.cell x

/-! ## Basic facts -/

theorem span_iff_distance {n : Nat} (a x : Address n) (w : Nat) :
    Span a w x ↔ distance a x < w := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [distance_offset]
    simp only [distance, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hk
  · intro h
    exact ⟨distance a x, h, (offset_distance a x).symm⟩

theorem accesses_mono {n : Nat} (R : Registry n) {P Q : Prog} (h : ∀ s ∈ P, s ∈ Q) :
    ∀ a, accesses R P a → accesses R Q a := by
  rintro a ⟨s, hs, ha⟩
  exact ⟨s, h s hs, ha⟩

theorem ASep.mono {n : Nat} {S T : AccessSet n} (h : ∀ a, S a → T a) (hT : ASep T) :
    ASep S := fun a b ha hb => hT a b (h a ha) (h b hb)

theorem sites_append (P Q : Prog) : sites (P ++ Q) = sites P ++ sites Q := by
  induction P with
  | nil => rfl
  | cons s P ih => cases s <;> simp [sites, ih]

theorem run_append {n : Nat} (R : Registry n) (h : Oracle n) (P Q : Prog) (st : State n) :
    run R h (P ++ Q) st = run R h Q (run R h P st) := by
  induction P generalizing st with
  | nil => rfl
  | cons s P ih => exact ih _

/-- The oracle matters only at the program's sites. -/
theorem run_oracle {n : Nat} (R : Registry n) (h h' : Oracle n) (P : Prog)
    (hs : ∀ s ∈ sites P, h s = h' s) (st : State n) : run R h P st = run R h' P st := by
  induction P generalizing st with
  | nil => rfl
  | cons s P ih =>
    cases s with
    | havoc p len site =>
      simp only [sites, List.mem_cons] at hs
      simp only [run, step, hs site (Or.inl rfl)]
      exact ih (fun s hm => hs s (Or.inr hm)) _
    | _ => exact ih (by simpa [sites] using hs) _

/-! ## Frame lemmas: a prefix that does not touch a set of cells -/

/-- A statement that touches no cell of `C` leaves `C` unchanged. -/
theorem step_frame {n : Nat} (R : Registry n) (h : Oracle n) (C : Address n → Prop)
    (s : Stmt) (hs : ∀ x, s.Touches R x → ¬ C x) (st : State n) :
    ∀ x, C x → (step R h s st).mem x = st.mem x := by
  intro x hx
  cases s with
  | store p r =>
    simp only [step, storeByte]
    split
    · next he =>
      exact absurd hx (hs x ⟨_, rfl, (span_iff_distance _ _ _).mpr (by
        subst he; simp [distance])⟩)
    · rfl
  | havoc p len site =>
    simp only [step, havocMem]
    split
    · next hd => exact absurd hx (hs x ⟨_, rfl, (span_iff_distance _ _ _).mpr hd⟩)
    · rfl
  | _ => rfl

/-- Two states that agree except on the memory cells of `C` stay so through a
statement that touches no cell of `C`. -/
theorem step_agree {n : Nat} (R : Registry n) (h : Oracle n) (C : Address n → Prop)
    (s : Stmt) (hs : ∀ x, s.Touches R x → ¬ C x) (st st' : State n)
    (hr : st.regs = st'.regs) (hok : st.ok = st'.ok)
    (hm : ∀ x, ¬ C x → st.mem x = st'.mem x) :
    (step R h s st).regs = (step R h s st').regs ∧ (step R h s st).ok = (step R h s st').ok ∧
      ∀ x, ¬ C x → (step R h s st).mem x = (step R h s st').mem x := by
  cases s with
  | const r c => exact ⟨by simp [step, hr], hok, hm⟩
  | load r p =>
    have hn : ¬ C (addr R p) := hs _ ⟨_, rfl, (span_iff_distance _ _ _).mpr (by simp [distance])⟩
    exact ⟨by simp [step, hr, hm _ hn], hok, hm⟩
  | store p r =>
    refine ⟨hr, hok, fun x hx => ?_⟩
    simp only [step, storeByte, hr]
    split
    · rfl
    · exact hm x hx
  | havoc p len site =>
    refine ⟨hr, hok, fun x hx => ?_⟩
    simp only [step, havocMem]
    split
    · rfl
    · exact hm x hx
  | assertEq r s => exact ⟨hr, by simp [step, hok, hr], hm⟩

theorem run_frame {n : Nat} (R : Registry n) (h : Oracle n) (C : Address n → Prop)
    (P : Prog) (hP : ∀ s ∈ P, ∀ x, s.Touches R x → ¬ C x) (st : State n) :
    ∀ x, C x → (run R h P st).mem x = st.mem x := by
  induction P generalizing st with
  | nil => intro x _; rfl
  | cons s P ih =>
    intro x hx
    simp only [run]
    rw [ih (fun s' hm => hP s' (List.mem_cons_of_mem _ hm)) _ x hx]
    exact step_frame R h C s (hP s (List.mem_cons_self ..)) st x hx

theorem run_agree {n : Nat} (R : Registry n) (h : Oracle n) (C : Address n → Prop)
    (P : Prog) (hP : ∀ s ∈ P, ∀ x, s.Touches R x → ¬ C x) (st st' : State n)
    (hr : st.regs = st'.regs) (hok : st.ok = st'.ok)
    (hm : ∀ x, ¬ C x → st.mem x = st'.mem x) :
    (run R h P st).regs = (run R h P st').regs ∧ (run R h P st).ok = (run R h P st').ok ∧
      ∀ x, ¬ C x → (run R h P st).mem x = (run R h P st').mem x := by
  induction P generalizing st st' with
  | nil => exact ⟨hr, hok, hm⟩
  | cons s P ih =>
    obtain ⟨hr', hok', hm'⟩ := step_agree R h C s (hP s (List.mem_cons_self ..)) st st' hr hok hm
    exact ih (fun s' hm => hP s' (List.mem_cons_of_mem _ hm)) _ _ hr' hok' hm'

theorem State.ext' {n : Nat} {a b : State n} (hm : a.mem = b.mem) (hr : a.regs = b.regs)
    (hok : a.ok = b.ok) : a = b := by
  cases a; cases b; simp_all

end SeaM.Passes
