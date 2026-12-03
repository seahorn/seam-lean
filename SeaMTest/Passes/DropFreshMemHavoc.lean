-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Passes.DropFreshMemHavoc

/-! Controls for the sea-drop-fresh-memhavoc model
(`SeaM.Passes.DropFreshMemHavoc`). Addresses are 8 bits; object 0 (`a`) is
placed at 4, object 1 (`b`) at 8, both of size 4, so `b - 4` is `a`'s first
cell (the compact layout sea-place-static gives two 4-byte mallocs). -/
namespace SeaMTest.Passes.DropFreshMemHavoc

open SeaM SeaM.Premises SeaM.Passes

def R8 : Registry 8 := fun k => if k = 0 then ⟨4, 4⟩ else ⟨8, 4⟩
def a : Ptr := ⟨0, 0⟩
def bm4 : Ptr := ⟨1, -4⟩

theorem bm4_is_a : addr R8 bm4 = addr R8 a := by decide

/-! ## A read through another provenance

`x = load(b - 4); memhavoc(a, 4); y = load(a); assert x == y`. Nothing before
the havoc updates `a` and the range is `a` itself, so the C++ pass drops it
and reports no reliance (count 0). The read through `b` saw the havoc's
cell, so the program fails (the havoc gives another value) but the dropped
one never does. The original program breaks A-SEP (the havoc writes the
cell the read through `b` reads); the drop rests on A-SEP and the C++ pass
does not say so. -/

def xprov : Prog := [.load 0 bm4, .havoc a 4 2, .load 1 a, .assertEq 0 1]
def xprovDropped : Prog := [.load 0 bm4, .load 1 a, .assertEq 0 1]

theorem xprov_cpp : cppDrop R8 xprov = (xprovDropped, 0) := by decide

theorem xprov_fails : Fails R8 xprov := ⟨fun _ => 0, fun _ _ => 1, by decide⟩

theorem xprov_dropped_safe : ¬ Fails R8 xprovDropped := by
  rintro ⟨m0, h, hf⟩
  simp [xprovDropped, run, step, setReg, State.init, bm4_is_a] at hf

theorem xprov_cpp_wrong : Fails R8 xprov ∧ ¬ Fails R8 (cppDrop R8 xprov).1 :=
  ⟨xprov_fails, by rw [xprov_cpp]; exact xprov_dropped_safe⟩

theorem xprov_not_ASep : ¬ ASep (accesses R8 xprov) := by
  intro h
  exact h ⟨1, addr R8 bm4, 1, .read, -4⟩ ⟨0, addr R8 a, 4, .write, 0⟩
    ⟨.load 0 bm4, by simp [xprov], rfl⟩ ⟨.havoc a 4 2, by simp [xprov], rfl⟩ (by decide)
    (Or.inr rfl)
    (addr R8 a) ((span_iff_distance _ _ _).mpr (by decide))
    ((span_iff_distance _ _ _).mpr (by decide))

/-- The corrected pass drops the havoc too, but reports the A-SEP reliance. -/
theorem xprov_fix : fixDrop xprov = (xprovDropped, 1) := by decide

/-! ## The double havoc: a read through the same object

`memhavoc(a,1); x = load(a); memhavoc(a,1); y = load(a); assert x == y`.
`cppFresh` looks at updates only, so after the first drop the second havoc
also looks fresh. -/

def doubleHavoc : Prog := [.havoc a 1 2, .load 0 a, .havoc a 1 3, .load 1 a, .assertEq 0 1]
def doubleHavocDropped : Prog := [.load 0 a, .load 1 a, .assertEq 0 1]

theorem doubleHavoc_cpp : cppDrop R8 doubleHavoc = (doubleHavocDropped, 0) := by decide

theorem doubleHavoc_fails : Fails R8 doubleHavoc := ⟨fun _ => 0, fun s _ => if s = 3 then 1 else 0, by decide⟩

theorem doubleHavoc_dropped_safe : ¬ Fails R8 doubleHavocDropped := by
  rintro ⟨m0, h, hf⟩
  simp [doubleHavocDropped, run, step, setReg, State.init] at hf

/-- The corrected pass keeps the second havoc (the load read `a`) and needs
no premise here. -/
theorem doubleHavoc_fix : fixDrop doubleHavoc = ([.load 0 a, .havoc a 1 3, .load 1 a, .assertEq 0 1], 0) := by
  decide

theorem doubleHavoc_fix_sound : Fails R8 doubleHavoc ↔ Fails R8 (fixDrop doubleHavoc).1 :=
  fixDrop_sound R8 doubleHavoc (by decide) (Or.inl (by decide))

/-! ## Incompleteness only: the range need not be in the object

With nothing before it, a havoc that leaves its object is still a no-op;
C++ counts it (`!rangeInObject`), the corrected pass does not. -/

def wide : Prog := [.havoc a 8 2, .load 0 a, .assertEq 0 0]

theorem wide_cpp_counts : (cppDrop R8 wide).2 = 1 := by decide
theorem wide_fix_free : (fixDrop wide).2 = 0 := by decide

/-! ## The pass at sea-mlir cfe9cc3

`abDrop` keeps the second havoc of `doubleHavoc` (a read of `a` precedes it)
and reports the A-SEP reliance of `xprov` (a read precedes it), as `fixDrop`
does; it still counts `wide` (the range leaves the object). The `cppDrop`
controls above are the record of the pass at sea-mlir 5d4c546. -/

theorem xprov_ab : abDrop R8 xprov = (xprovDropped, 1) := by decide

theorem doubleHavoc_ab :
    abDrop R8 doubleHavoc = ([.load 0 a, .havoc a 1 3, .load 1 a, .assertEq 0 1], 0) := by
  decide

theorem doubleHavoc_ab_sound : Fails R8 doubleHavoc ↔ Fails R8 (abDrop R8 doubleHavoc).1 :=
  abDrop_sound R8 doubleHavoc (by decide) (Or.inl (by decide))

theorem wide_ab_counts : (abDrop R8 wide).2 = 1 := by decide

end SeaMTest.Passes.DropFreshMemHavoc
