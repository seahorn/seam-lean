-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.PremiseRules
import SeaM.Pointer.Index.StrideNoWrap
import SeaM.Pointer.Index.Normalization

/-! # The pointer view and the access set from syntax

The C++ rewriter reads the provenance of an access from the *view* of its
address (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:1284-1501`,
`view` / `viewOnce`): an address is a pointer into object `k` when it is
`obj.k`, or a sum of exactly one registered base and other summands, none of
which mentions a registered base (`viewSum`, `mentionsBase` :1232-1267; a
value read from memory is data). A node chain `PTR_INDEX(b, ...)` over a
registered base `b` that the sum form does not read is `b` plus the chain's
offsets, whatever its indices mention (`viewNode`, :1362-1416, counter
`view.node`); over an ite whose leaves all view one object it is that object
plus the ite of the leaves' offsets (`view.node-ite`). `view` below has the
node case (any operand with a view) and the ite case (both branches view one
object), so a node over an ite is viewed as in the C++, also inside a
conversion or a sum.

`SeaM.Core.Premises` takes `Access.prov` and `Access.off` as given. This file
builds them from syntax:

* `View.view`: the view of a `Pointer.Term` (base registry index, offset term,
  integer reading of the offset). `View.view_addr`: the address is the base
  plus the offset term (mod `2^n`) in every environment where the registered
  bases are placed (`Placed`). `View.view_int`: the offset term is the
  integer reading reduced mod `2^n`. So every access built here is
  `Decomposed` (`View.accessAt_decomposed`).
* `View.view_node_ite`: the C++ view of a node over an ite (`view.node-ite`).
  `View.view_sel`: in every execution the selected leaf's view has the
  same base, its offset evaluates to the view's offset, and it has the same
  integer reading.
* `View.sel`: the leaf an execution selects, through ite and through the
  base of a node (an access at `ite(c, p, q) + k` is an access at `p + k`
  when `c` holds).
* `View.accesses`: the access set of a straight-line term in one execution:
  every load, store and memory-operation range whose selected leaf has a
  view, with `prov` the view base and `off` its integer reading. An access
  whose selected leaf has no view is not in the set: no premise speaks about
  it, and no C++ rule decides it by a premise.
* The `Covered` and `IndexAccess` facts the rule theorems assume, derived
  from this set for the rule shapes: a byte of a wide access, an ite leaf on
  its path, an mcopy source byte, a node over a base.

The integer reading follows the convention on `Access.off`: a node's index
products are read as `Indices.integerSum` (the flag's reading), `c` and `K`
as the integers stored, and a scalar summand of the offset as a signed
`n`-bit value. `SeaM.Pointer.ViewRewrites` checks which C++ rewrites keep
this reading. -/
namespace SeaM.Pointer.View
open SeaM.Premises

/-- The registered object bases (C++ `BaseRegistry`): a pointer variable name
that names an object base, with its registry index. -/
abbrev Bases := Nat → Option Nat

/-- The environment places every registered base at its object's base (C++
`LAYOUT`: the VC's placement equations `obj.k = <numeral>`). -/
def Placed {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n) : Prop :=
  ∀ name k, B name = some k → (ρ .ptr name).addr = (R k).base

mutual
/-- C++ `mentionsBase` (SeaMRules.hh:1231-1267): the term holds a registered
base outside a memory read. A value read from memory is data. -/
def mentionsBase {n : Nat} (B : Bases) : {s : PTy} → Term n s → Bool
  | _, .var s name => match s with
      | .ptr => (B name).isSome
      | _ => false
  | _, .bool _ => false
  | _, .bv _ => false
  | _, .ite c t e => mentionsBase B c || mentionsBase B t || mentionsBase B e
  | _, .eq a b => mentionsBase B a || mentionsBase B b
  | _, .ult a b => mentionsBase B a || mentionsBase B b
  | _, .add a b => mentionsBase B a || mentionsBase B b
  | _, .sub a b => mentionsBase B a || mentionsBase B b
  | _, .mul a b => mentionsBase B a || mentionsBase B b
  | _, .udiv a b => mentionsBase B a || mentionsBase B b
  | _, .sdiv a b => mentionsBase B a || mentionsBase B b
  | _, .urem a b => mentionsBase B a || mentionsBase B b
  | _, .srem a b => mentionsBase B a || mentionsBase B b
  | _, .bvAnd a b => mentionsBase B a || mentionsBase B b
  | _, .bvOr a b => mentionsBase B a || mentionsBase B b
  | _, .bvXor a b => mentionsBase B a || mentionsBase B b
  | _, .shl a b => mentionsBase B a || mentionsBase B b
  | _, .lshr a b => mentionsBase B a || mentionsBase B b
  | _, .ashr a b => mentionsBase B a || mentionsBase B b
  | _, .sext _ v => mentionsBase B v
  | _, .zext _ v => mentionsBase B v
  | _, .ne a b => mentionsBase B a || mentionsBase B b
  | _, .ule a b => mentionsBase B a || mentionsBase B b
  | _, .ugt a b => mentionsBase B a || mentionsBase B b
  | _, .uge a b => mentionsBase B a || mentionsBase B b
  | _, .slt a b => mentionsBase B a || mentionsBase B b
  | _, .sle a b => mentionsBase B a || mentionsBase B b
  | _, .sgt a b => mentionsBase B a || mentionsBase B b
  | _, .sge a b => mentionsBase B a || mentionsBase B b
  | _, .umulNoOverflow a b => mentionsBase B a || mentionsBase B b
  | _, .smulNoOverflow a b => mentionsBase B a || mentionsBase B b
  | _, .smulNoUnderflow a b => mentionsBase B a || mentionsBase B b
  | _, .boolNot a => mentionsBase B a
  | _, .boolAnd a b => mentionsBase B a || mentionsBase B b
  | _, .boolOr a b => mentionsBase B a || mentionsBase B b
  | _, .boolImpl a b => mentionsBase B a || mentionsBase B b
  | _, .boolEq a b => mentionsBase B a || mentionsBase B b
  | _, .boolNe a b => mentionsBase B a || mentionsBase B b
  | _, .extract _ _ v => mentionsBase B v
  | _, .concat a b => mentionsBase B a || mentionsBase B b
  | _, .cast _ v => mentionsBase B v
  | _, .addr p => mentionsBase B p
  | _, .toInt p => mentionsBase B p
  | _, .toBits p => mentionsBase B p
  | _, .fromInt v => mentionsBase B v
  | _, .fromBits v => mentionsBase B v
  | _, .ptrEq p q => mentionsBase B p || mentionsBase B q
  | _, .unitOverlap p q => mentionsBase B p || mentionsBase B q
  | _, .diff p q => mentionsBase B p || mentionsBase B q
  | _, .index b xs _ _ _ => mentionsBase B b || mentionsBaseIdx B xs
  | _, .offset xs _ _ => mentionsBaseIdx B xs
  | _, .constMem _ => false
  | _, .select _ _ => false
  | _, .store _ _ _ => false
  | _, .mset _ _ _ _ => false
  | _, .mcopy _ _ _ _ _ => false
  | _, .mhavoc _ _ _ _ => false
  | _, .mfill _ _ _ => false
  | _, .smap _ _ _ => false
  | _, .wselect _ _ _ _ => false
  | _, .wstore _ _ _ _ _ => false
def mentionsBaseIdx {n : Nat} (B : Bases) : Indices n → Bool
  | .nil => false
  | .cons x _ xs => mentionsBase B x || mentionsBaseIdx B xs
end

/-- A view: the registry index of the base, the offset term (C++
`PtrView::off`), and the integer reading of the offset in an environment. -/
structure PView (n : Nat) where
  prov : Nat
  off : Term n (.bv n)
  int : Environment n → Int

/-- The address carried by a value of sort `s`: a pointer's address, an
`n`-bit word itself, `0` otherwise (no view is built at other sorts). -/
def addrVal {n : Nat} : (s : PTy) → s.Value n → Address n
  | .ptr, p => p.addr
  | .bv bits, v => if h : bits = n then v.cast h else 0
  | .bool, _ => 0
  | .memory, _ => 0

/-- The signed reading of an `n`-bit scalar summand (`0` at other sorts). -/
def intVal {n : Nat} : (s : PTy) → s.Value n → Int
  | .bv bits, v => if bits = n then v.toInt else 0
  | _, _ => 0

/-- Add a scalar summand to a view, on the right. -/
def PView.addRight {n : Nat} (v : PView n) (b : Term n (.bv n)) : PView n :=
  ⟨v.prov, .add v.off b, fun ρ => v.int ρ + (b.eval ρ).toInt⟩

/-- Add a scalar summand to a view, on the left. -/
def PView.addLeft {n : Nat} (a : Term n (.bv n)) (v : PView n) : PView n :=
  ⟨v.prov, .add a v.off, fun ρ => (a.eval ρ).toInt + v.int ρ⟩

/-- Add a node's offset (indices, `c`, `K`, read with the node's flag). -/
def PView.addNode {n : Nat} (v : PView n) (xs : Indices n) (c k : Int) (f : IndexFlag) :
    PView n :=
  ⟨v.prov, .add v.off (.offset xs c k), fun ρ => v.int ρ + (xs.integerSum f ρ + c + k)⟩

/-- The ite of two views on one base: the condition selects the offset term
and its integer reading. -/
def PView.ite {n : Nat} (c : Term n .bool) (vt ve : PView n) : PView n :=
  ⟨vt.prov, .ite c vt.off ve.off, fun ρ => if c.eval ρ then vt.int ρ else ve.int ρ⟩

/-- C++ `view` (SeaMRules.hh:1284-1501 at sea-mlir a8ea692; `valueView`, :1500-1718, at 2563aae,
where `view` is the object view, the value view only when its base is the metadata provenance) on
`Pointer.Term`. A registered base
is its own view at offset `0`; a node adds its offset to its base's view; a
pointer ite has a view when both branches have views on one base, the ite of
their offsets (`view.node-ite`, `iteLeafOffsets` :1304-1348); a
pointer/integer conversion is read through (`ptr.to-int-view`); a sum has a
view when exactly one side has one and the other side mentions no base. A
summand is not split further: the offset keeps it whole (its integer reading
is its signed value). The C++ reads an ite only as the operand of a node
chain (:1372); here a bare ite has a view too (see `view_node_ite`). -/
def view {n : Nat} (B : Bases) : {s : PTy} → Term n s → Option (PView n)
  | _, .var s name => match s with
      | .ptr => (B name).map fun k => ⟨k, .bv 0, fun _ => 0⟩
      | _ => none
  | _, @Term.ite _ s c t e => match s, t, e with
      | .ptr, t, e =>
          match view B t, view B e with
          | some vt, some ve => if vt.prov = ve.prov then some (PView.ite c vt ve) else none
          | _, _ => none
      | _, _, _ => none
  | _, .index b xs c k f => (view B b).map fun v => v.addNode xs c k f
  | _, .fromInt v => view B v
  | _, .fromBits v => view B v
  | _, .addr p => view B p
  | _, .toInt p => view B p
  | _, .toBits p => view B p
  | _, @Term.add _ bits a b =>
      if h : bits = n then
        match view B a, view B b with
        | some v, none => if mentionsBase B b then none else some (v.addRight (.cast h b))
        | none, some v => if mentionsBase B a then none else some (PView.addLeft (.cast h a) v)
        | _, _ => none
      else none
  | _, _ => none

/-- **The address part of the view.** In an environment that places the
registered bases, a term with a view evaluates to its base plus its offset
term, mod `2^n`. -/
theorem view_addr {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n)
    (hB : Placed B R ρ) :
    ∀ {s : PTy} (t : Term n s) (v : PView n), view B t = some v →
      addrVal s (t.eval ρ) = (R v.prov).base + v.off.eval ρ
  | _, .var s name, v, h => by
      cases s <;> simp only [view, reduceCtorEq] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      simp [addrVal, Term.eval, hB name k hk]
  | _, .index b xs c k f, v, h => by
      simp only [view, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      have := view_addr B R ρ hB b w hw
      simp only [addrVal] at this
      simp [addrVal, Term.eval, PView.addNode, Value.addr_add, this, BitVec.add_assoc]
  | _, .fromInt v', v, h => by
      simp only [view] at h
      have := view_addr B R ρ hB v' v h
      simpa [addrVal, Term.eval] using this
  | _, .fromBits v', v, h => by
      simp only [view] at h
      have := view_addr B R ρ hB v' v h
      simpa [addrVal, Term.eval] using this
  | _, .addr p, v, h => by
      simp only [view] at h
      have := view_addr B R ρ hB p v h
      simpa [addrVal, Term.eval] using this
  | _, .toInt p, v, h => by
      simp only [view] at h
      have := view_addr B R ρ hB p v h
      simpa [addrVal, Term.eval] using this
  | _, .toBits p, v, h => by
      simp only [view] at h
      have := view_addr B R ρ hB p v h
      simpa [addrVal, Term.eval] using this
  | _, @Term.add _ bits a b, v, h => by
      have iha := fun w hw => view_addr B R ρ hB a w hw
      have ihb := fun w hw => view_addr B R ρ hB b w hw
      simp only [view] at h
      by_cases hbits : bits = n
      · subst bits
        simp only [dite_true] at h
        simp only [addrVal, dite_true, BitVec.cast_eq] at iha ihb
        cases hva : view B a <;> cases hvb : view B b <;> simp only [hva, hvb] at h
        · cases h
        · rename_i vb
          split at h
          · cases h
          · cases h
            simp only [addrVal, dite_true, BitVec.cast_eq, Term.eval, PView.addLeft, ihb vb hvb]
            rw [← BitVec.add_assoc, BitVec.add_comm (a.eval ρ), BitVec.add_assoc]
        · rename_i va
          split at h
          · cases h
          · cases h
            simp [addrVal, Term.eval, PView.addRight, iha va hva, BitVec.add_assoc]
        · cases h
      · simp [hbits] at h
  | _, @Term.ite _ s c t e, v, h => by
      have iht := fun w hw => view_addr B R ρ hB t w hw
      have ihe := fun w hw => view_addr B R ρ hB e w hw
      cases s
      case ptr =>
        simp only [view] at h
        cases ht : view B t <;> cases he : view B e <;> simp only [ht, he, reduceCtorEq] at h
        rename_i vt ve
        split at h
        · rename_i hprov
          cases h
          cases hc : c.eval ρ
          · simpa [addrVal, Term.eval, hc, PView.ite, hprov] using ihe ve he
          · simpa [addrVal, Term.eval, hc, PView.ite] using iht vt ht
        · cases h
      all_goals simp [view] at h
  | _, .bool _, v, h => by simp [view] at h
  | _, .bv _, v, h => by simp [view] at h
  | _, .eq _ _, v, h => by simp [view] at h
  | _, .ult _ _, v, h => by simp [view] at h
  | _, .sub _ _, v, h => by simp [view] at h
  | _, .mul _ _, v, h => by simp [view] at h
  | _, .extract _ _ _, v, h => by simp [view] at h
  | _, .concat _ _, v, h => by simp [view] at h
  | _, .cast _ _, v, h => by simp [view] at h
  | _, .ptrEq _ _, v, h => by simp [view] at h
  | _, .unitOverlap _ _, v, h => by simp [view] at h
  | _, .diff _ _, v, h => by simp [view] at h
  | _, .offset _ _ _, v, h => by simp [view] at h
  | _, .constMem _, v, h => by simp [view] at h
  | _, .select _ _, v, h => by simp [view] at h
  | _, .store _ _ _, v, h => by simp [view] at h
  | _, .mset _ _ _ _, v, h => by simp [view] at h
  | _, .mcopy _ _ _ _ _, v, h => by simp [view] at h
  | _, .mhavoc _ _ _ _, v, h => by simp [view] at h
  | _, .mfill _ _ _, v, h => by simp [view] at h
  | _, .smap _ _ _, v, h => by simp [view] at h
  | _, .wselect _ _ _ _, v, h => by simp [view] at h
  | _, .wstore _ _ _ _ _, v, h => by simp [view] at h
termination_by structural _ t => t

/-- **The integer reading of a view reduces to its offset term.** -/
theorem view_int {n : Nat} (B : Bases) (ρ : Environment n) :
    ∀ {s : PTy} (t : Term n s) (v : PView n), view B t = some v →
      BitVec.ofInt n (v.int ρ) = v.off.eval ρ
  | _, .var s name, v, h => by
      cases s <;> simp only [view, reduceCtorEq] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, _, rfl⟩ := h
      simp [Term.eval]
  | _, .index b xs c k f, v, h => by
      have ih := fun w hw => view_int B ρ b w hw
      simp only [view, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      simp only [PView.addNode, Term.eval, BitVec.ofInt_add, ih w hw,
        Indices.integerSum_bits, BitVec.add_assoc]
  | _, .fromInt v', v, h => by simp only [view] at h; exact view_int B ρ v' v h
  | _, .fromBits v', v, h => by simp only [view] at h; exact view_int B ρ v' v h
  | _, .addr p, v, h => by simp only [view] at h; exact view_int B ρ p v h
  | _, .toInt p, v, h => by simp only [view] at h; exact view_int B ρ p v h
  | _, .toBits p, v, h => by simp only [view] at h; exact view_int B ρ p v h
  | _, @Term.add _ bits a b, v, h => by
      have iha := fun w hw => view_int B ρ a w hw
      have ihb := fun w hw => view_int B ρ b w hw
      simp only [view] at h
      by_cases hbits : bits = n
      · subst bits
        simp only [dite_true] at h
        cases hva : view B a <;> cases hvb : view B b <;> simp only [hva, hvb] at h
        · cases h
        · rename_i vb
          split at h
          · cases h
          · cases h
            simp [PView.addLeft, Term.eval, BitVec.ofInt_add, ihb vb hvb]
        · rename_i va
          split at h
          · cases h
          · cases h
            simp [PView.addRight, Term.eval, BitVec.ofInt_add, iha va hva]
        · cases h
      · simp [hbits] at h
  | _, @Term.ite _ s c t e, v, h => by
      have iht := fun w hw => view_int B ρ t w hw
      have ihe := fun w hw => view_int B ρ e w hw
      cases s
      case ptr =>
        simp only [view] at h
        cases ht : view B t <;> cases he : view B e <;> simp only [ht, he, reduceCtorEq] at h
        rename_i vt ve
        split at h
        · cases h
          cases hc : c.eval ρ
          · simpa [Term.eval, hc, PView.ite] using ihe ve he
          · simpa [Term.eval, hc, PView.ite] using iht vt ht
        · cases h
      all_goals simp [view] at h
  | _, .bool _, v, h => by simp [view] at h
  | _, .bv _, v, h => by simp [view] at h
  | _, .eq _ _, v, h => by simp [view] at h
  | _, .ult _ _, v, h => by simp [view] at h
  | _, .sub _ _, v, h => by simp [view] at h
  | _, .mul _ _, v, h => by simp [view] at h
  | _, .extract _ _ _, v, h => by simp [view] at h
  | _, .concat _ _, v, h => by simp [view] at h
  | _, .cast _ _, v, h => by simp [view] at h
  | _, .ptrEq _ _, v, h => by simp [view] at h
  | _, .unitOverlap _ _, v, h => by simp [view] at h
  | _, .diff _ _, v, h => by simp [view] at h
  | _, .offset _ _ _, v, h => by simp [view] at h
  | _, .constMem _, v, h => by simp [view] at h
  | _, .select _ _, v, h => by simp [view] at h
  | _, .store _ _ _, v, h => by simp [view] at h
  | _, .mset _ _ _ _, v, h => by simp [view] at h
  | _, .mcopy _ _ _ _ _, v, h => by simp [view] at h
  | _, .mhavoc _ _ _ _, v, h => by simp [view] at h
  | _, .mfill _ _ _, v, h => by simp [view] at h
  | _, .smap _ _ _, v, h => by simp [view] at h
  | _, .wselect _ _ _ _, v, h => by simp [view] at h
  | _, .wstore _ _ _ _ _, v, h => by simp [view] at h
termination_by structural _ t => t

/-- A pointer with a view is its base plus its integer offset, mod `2^n`. -/
theorem view_decomposed {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n)
    (hB : Placed B R ρ) (p : Term n .ptr) (v : PView n) (h : view B p = some v) :
    (p.eval ρ).addr = (R v.prov).base + BitVec.ofInt n (v.int ρ) := by
  have := view_addr B R ρ hB p v h
  rw [view_int B ρ p v h]
  simpa [addrVal] using this

/-! ## Same-base cancellation without `Placed` -/

/-- One name per registered object. The C++ view's base is the object's base
term itself (`PtrView::base`), so `pl->base == pr->base` compares objects by
one term; here a registry index stands for that term only when no two names
share it. -/
def BasesInjective (B : Bases) : Prop :=
  ∀ x y k, B x = some k → B y = some k → x = y

open Classical in
/-- The registry an environment induces on injective bases: object `k` is
placed where its (unique) name points. -/
noncomputable def placedRegistry {n : Nat} (B : Bases) (ρ : Environment n) : Registry n :=
  fun k => ⟨if h : ∃ x, B x = some k then (ρ .ptr (Classical.choose h)).addr else 0, 0⟩

theorem placed_placedRegistry {n : Nat} {B : Bases} (hinj : BasesInjective B)
    (ρ : Environment n) : Placed B (placedRegistry B ρ) ρ := by
  intro name k hk
  have h : ∃ x, B x = some k := ⟨name, hk⟩
  simp only [placedRegistry, h, ↓reduceDIte]
  rw [hinj _ _ _ (Classical.choose_spec h) hk]

/-- **Same-base cancellation needs no placement** (`cmp.same-base`,
`diff.same-base`; sea-mlir cfe9cc3 `include/sea/Expr/SeaMRules.hh:4051-4056`,
`:4530-4534`: `view(l)`, `view(r)` with `pl->base == pr->base`, no premise
recorded). Two views on one base differ by their offset terms in every
environment: the base's address cancels whatever it is. -/
theorem view_same_base_sub {n : Nat} {B : Bases} (hinj : BasesInjective B)
    {sa sb : PTy} (a : Term n sa) (b : Term n sb) (va vb : PView n)
    (ha : view B a = some va) (hb : view B b = some vb) (hprov : va.prov = vb.prov)
    (ρ : Environment n) :
    addrVal sa (a.eval ρ) - addrVal sb (b.eval ρ) = va.off.eval ρ - vb.off.eval ρ := by
  have hP := placed_placedRegistry hinj ρ
  rw [view_addr B _ ρ hP a va ha, view_addr B _ ρ hP b vb hb, hprov]
  generalize (placedRegistry B ρ vb.prov).base = c
  generalize va.off.eval ρ = x
  generalize vb.off.eval ρ = y
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    c + x = c + ((x - y) + y) := by rw [BitVec.sub_add_cancel]
    _ = (x - y) + (c + y) := by ac_rfl

theorem eq_of_same_base {n : Nat} {B : Bases} (hinj : BasesInjective B)
    {sa sb : PTy} (a : Term n sa) (b : Term n sb) (va vb : PView n)
    (ha : view B a = some va) (hb : view B b = some vb) (hprov : va.prov = vb.prov)
    (ρ : Environment n) :
    (addrVal sa (a.eval ρ) == addrVal sb (b.eval ρ)) = (va.off.eval ρ == vb.off.eval ρ) := by
  have h := view_same_base_sub hinj a b va vb ha hb hprov ρ
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro he
    rw [he, BitVec.sub_self] at h
    simpa using (BitVec.sub_eq_iff_eq_add.mp h.symm)
  · intro he
    rw [he, BitVec.sub_self] at h
    simpa using (BitVec.sub_eq_iff_eq_add.mp h)

/-- `diff.same-base` on views, no placement premise. -/
theorem Term.diff_same_view {n : Nat} {B : Bases} (hinj : BasesInjective B)
    (p q : Term n .ptr) (vp vq : PView n) (hp : view B p = some vp)
    (hq : view B q = some vq) (hprov : vp.prov = vq.prov) :
    Term.ObsEquiv (fun _ => True) (.diff p q) (.sub vp.off vq.off) := by
  intro ρ _
  exact view_same_base_sub hinj p q vp vq hp hq hprov ρ

/-- `cmp.same-base` on pointer equality, no placement premise. -/
theorem Term.ptrEq_same_view {n : Nat} {B : Bases} (hinj : BasesInjective B)
    (p q : Term n .ptr) (vp vq : PView n) (hp : view B p = some vp)
    (hq : view B q = some vq) (hprov : vp.prov = vq.prov) :
    Term.ObsEquiv (fun _ => True) (.ptrEq p q) (.eq vp.off vq.off) := by
  intro ρ _
  exact eq_of_same_base hinj p q vp vq hp hq hprov ρ

/-- `cmp.same-base` on the alias marker (`unitOverlap` reads as address
equality), no placement premise. -/
theorem Term.unitOverlap_same_view {n : Nat} {B : Bases} (hinj : BasesInjective B)
    (p q : Term n .ptr) (vp vq : PView n) (hp : view B p = some vp)
    (hq : view B q = some vq) (hprov : vp.prov = vq.prov) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap p q) (.eq vp.off vq.off) := by
  intro ρ _
  exact eq_of_same_base hinj p q vp vq hp hq hprov ρ

/-- `cmp.same-base` on an `n`-bit equality of two viewed words, no placement
premise. -/
theorem Term.eq_same_view {n : Nat} {B : Bases} (hinj : BasesInjective B)
    (a b : Term n (.bv n)) (va vb : PView n) (ha : view B a = some va)
    (hb : view B b = some vb) (hprov : va.prov = vb.prov) :
    Term.ObsEquiv (fun _ => True) (.eq a b) (.eq va.off vb.off) := by
  intro ρ _
  have h := eq_of_same_base hinj a b va vb ha hb hprov ρ
  simpa [addrVal, observe, Term.eval] using h

/-! ## The selected leaf -/

/-- The leaf an execution selects: through the ite spine and through the base
of a node (an access at `ite(c, p, q) + k` is, when `c` holds, an access at
`p + k`; C++ pushes the node into the ite, `ptrindex.pull-ite`, and reads
each leaf's view). -/
def sel {n : Nat} : Term n .ptr → Environment n → Term n .ptr
  | .ite c t e, ρ => if c.eval ρ then sel t ρ else sel e ρ
  | .index b xs c k f, ρ => .index (sel b ρ) xs c k f
  | p, _ => p

/-- The selected leaf has the address of the term. -/
theorem sel_addr {n : Nat} (ρ : Environment n) :
    ∀ (p : Term n .ptr), ((sel p ρ).eval ρ).addr = (p.eval ρ).addr
  | .ite c t e => by
      have ht := sel_addr ρ t
      have he := sel_addr ρ e
      cases hc : c.eval ρ <;> simp [sel, Term.eval, hc, ht, he]
  | .index b xs c k f => by
      have hb := sel_addr ρ b
      simp [sel, Term.eval, Value.addr_add, hb]
  | .var _ _ => by simp [sel]
  | .fromInt _ => by simp [sel]
  | .fromBits _ => by simp [sel]

/-- `sel` refines the ite-spine leaf of `Prune.leafAt`. -/
theorem sel_leafAt {n : Nat} (ρ : Environment n) :
    ∀ (p : Term n .ptr), sel (Prune.leafAt p ρ) ρ = sel p ρ
  | .ite c t e => by
      have ht := sel_leafAt ρ t
      have he := sel_leafAt ρ e
      cases hc : c.eval ρ <;> simp [Prune.leafAt, sel, hc, ht, he]
  | .index _ _ _ _ _ => by simp [Prune.leafAt]
  | .var _ _ => by simp [sel, Prune.leafAt]
  | .fromInt _ => by simp [sel, Prune.leafAt]
  | .fromBits _ => by simp [sel, Prune.leafAt]

theorem sel_ite_true {n : Nat} {ρ : Environment n} {c : Term n .bool} (p q : Term n .ptr)
    (hc : c.eval ρ = true) : sel (.ite c p q) ρ = sel p ρ := by simp [sel, hc]

theorem sel_ite_false {n : Nat} {ρ : Environment n} {c : Term n .bool} (p q : Term n .ptr)
    (hc : c.eval ρ = false) : sel (.ite c p q) ρ = sel q ρ := by simp [sel, hc]

/-! ## A node over an ite (`view.node-ite`)

C++ `viewNode` (sea-mlir a8ea692, `include/sea/Expr/SeaMRules.hh:1350-1416`)
also views a node chain whose pointer operand is an ite that is not a
registered base (:1372): `iteLeafOffsets` (:1304-1348) views every leaf of the
ite tree with the full `view()` (:1341), requires one base for all of them
(:1342), and builds the ite of the leaves' offsets with the tree's conditions
(:1334). `view` has this as its ite case, so a leaf whose own view needs a node
over an ite inside a conversion or a sum is read too, and a view composes under
`to_int`, sums and further nodes as in the C++.

Where the C++ and `view` differ, `view` has a view and the C++ none: `view`
also reads a bare ite and an ite under a conversion or a sum that is not
below a node (the C++ reads an ite only as the operand of a node chain), and
it has no leaf cap (`view.node-ite-cap`, `maxDecideLeaves`: no C++ view). The
C++ writes `t` instead of `ite(c, t, t)` when both leaves' offsets are one
term (:1334), which evaluates the same. The integer reading of an ite view is
the selected leaf's (`PView.ite`), never re-read from the offset term: two
leaves with one offset term can read it differently (a node's flag is not in
its offset term). -/

/-- **The C++ view of a node over an ite.** When the views of `p` and `q`
share a base, the node `PTR_INDEX(ite(c, p, q), ...)` has that base, and its
offset is the ite of the two offsets plus the node's offset. -/
theorem view_node_ite {n : Nat} (B : Bases) (c : Term n .bool) (p q : Term n .ptr)
    (vp vq : PView n) (hp : view B p = some vp) (hq : view B q = some vq)
    (hprov : vp.prov = vq.prov) (xs : Indices n) (k K : Int) (f : IndexFlag) :
    view B (.index (.ite c p q) xs k K f) = some ((PView.ite c vp vq).addNode xs k K f) := by
  simp [view, hp, hq, hprov]

/-- **A view agrees with the selected leaf's.** If a pointer has a view, then
in every execution the leaf it selects (`sel`) has a view with the same base;
its offset term evaluates to the pointer's offset, and its integer reading is
the same. (Before the ite case a view never passed an ite and the selected
leaf of a pointer with a view was the pointer itself.) -/
theorem view_sel {n : Nat} (B : Bases) (ρ : Environment n) :
    ∀ (p : Term n .ptr) (v : PView n), view B p = some v →
      ∃ w, view B (sel p ρ) = some w ∧ w.prov = v.prov ∧
        w.off.eval ρ = v.off.eval ρ ∧ w.int ρ = v.int ρ
  | .ite c t e, v, h => by
      have iht := view_sel B ρ t
      have ihe := view_sel B ρ e
      simp only [view] at h
      cases ht : view B t <;> cases he : view B e <;> simp only [ht, he, reduceCtorEq] at h
      rename_i vt ve
      split at h
      · cases h
        rename_i hprov
        cases hc : c.eval ρ
        · obtain ⟨w, hw, hp, ho, hi⟩ := ihe ve he
          exact ⟨w, by simp [sel, hc, hw], by simp [PView.ite, hp, hprov],
            by simp [PView.ite, Term.eval, hc, ho], by simp [PView.ite, hc, hi]⟩
        · obtain ⟨w, hw, hp, ho, hi⟩ := iht vt ht
          exact ⟨w, by simp [sel, hc, hw], by simp [PView.ite, hp],
            by simp [PView.ite, Term.eval, hc, ho], by simp [PView.ite, hc, hi]⟩
      · cases h
  | .index b xs c k f, v, h => by
      simp only [view, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨w, hw, hp, ho, hi⟩ := view_sel B ρ b u hu
      exact ⟨w.addNode xs c k f, by simp [sel, view, hw], by simp [PView.addNode, hp],
        by simp [PView.addNode, Term.eval, ho], by simp [PView.addNode, hi]⟩
  | .var _ _, v, h => ⟨v, by simpa [sel] using h, rfl, rfl, rfl⟩
  | .fromInt _, v, h => ⟨v, by simpa [sel] using h, rfl, rfl, rfl⟩
  | .fromBits _, v, h => ⟨v, by simpa [sel] using h, rfl, rfl, rfl⟩

/-- The base of a view is the base of the selected leaf's view. -/
theorem view_sel_prov {n : Nat} {B : Bases} {ρ : Environment n} {p : Term n .ptr}
    {v : PView n} (h : view B p = some v) :
    ∃ w, view B (sel p ρ) = some w ∧ w.prov = v.prov :=
  (view_sel B ρ p v h).imp fun _ ⟨hw, hp, _⟩ => ⟨hw, hp⟩

/-! ## The access set of a term -/

/-- The access at address `a` of width `w` and kind `k`, when its selected
leaf has a view: provenance the view base, offset its integer reading. -/
def accessAt {n : Nat} (B : Bases) (a : Term n .ptr) (w : Nat) (k : AccessKind)
    (ρ : Environment n) : AccessSet n :=
  fun x => ∃ v, view B (sel a ρ) = some v ∧
    x = ⟨v.prov, (a.eval ρ).addr, w, k, v.int ρ⟩

/-- The write of a store-map entry at `b + off` (one byte). -/
def entryAt {n : Nat} (B : Bases) (b : Term n .ptr) (off : Int) (ρ : Environment n) :
    AccessSet n :=
  fun x => ∃ v, view B (sel b ρ) = some v ∧
    x = ⟨v.prov, (b.eval ρ).addr + BitVec.ofInt n off, 1, .write, v.int ρ + off⟩

mutual
/-- The accesses one execution of a straight-line term makes: every access of
every evaluated subterm (both sides of a non-ite, the selected branch of an
ite). -/
def accesses {n : Nat} (B : Bases) (ρ : Environment n) : {s : PTy} → Term n s → AccessSet n
  | _, .var _ _ => fun _ => False
  | _, .bool _ => fun _ => False
  | _, .bv _ => fun _ => False
  | _, .ite c t e => fun x => accesses B ρ c x ∨
      (if c.eval ρ then accesses B ρ t x else accesses B ρ e x)
  | _, .eq a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .ult a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .add a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .sub a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .mul a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .udiv a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .sdiv a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .urem a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .srem a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .bvAnd a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .bvOr a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .bvXor a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .shl a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .lshr a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .ashr a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .sext _ v => fun x => accesses B ρ v x
  | _, .zext _ v => fun x => accesses B ρ v x
  | _, .ne a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .ule a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .ugt a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .uge a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .slt a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .sle a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .sgt a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .sge a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .umulNoOverflow a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .smulNoOverflow a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .smulNoUnderflow a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .boolNot a => fun x => accesses B ρ a x
  | _, .boolAnd a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .boolOr a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .boolImpl a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .boolEq a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .boolNe a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .extract _ _ v => accesses B ρ v
  | _, .concat a b => fun x => accesses B ρ a x ∨ accesses B ρ b x
  | _, .cast _ v => accesses B ρ v
  | _, .addr p => accesses B ρ p
  | _, .toInt p => accesses B ρ p
  | _, .toBits p => accesses B ρ p
  | _, .fromInt v => accesses B ρ v
  | _, .fromBits v => accesses B ρ v
  | _, .ptrEq p q => fun x => accesses B ρ p x ∨ accesses B ρ q x
  | _, .unitOverlap p q => fun x => accesses B ρ p x ∨ accesses B ρ q x
  | _, .diff p q => fun x => accesses B ρ p x ∨ accesses B ρ q x
  | _, .index b xs _ _ _ => fun x => accesses B ρ b x ∨ accessesIdx B ρ xs x
  | _, .offset xs _ _ => accessesIdx B ρ xs
  | _, .constMem v => accesses B ρ v
  | _, .select m a => fun x => accessAt B a 1 .read ρ x ∨ accesses B ρ m x ∨ accesses B ρ a x
  | _, .store m a v => fun x => accessAt B a 1 .write ρ x ∨ accesses B ρ m x ∨
      accesses B ρ a x ∨ accesses B ρ v x
  | _, .mset m d l v => fun x => accessAt B d (l.eval ρ).toNat .write ρ x ∨
      accesses B ρ m x ∨ accesses B ρ d x ∨ accesses B ρ l x ∨ accesses B ρ v x
  | _, .mcopy md ms d s l => fun x => accessAt B d (l.eval ρ).toNat .write ρ x ∨
      accessAt B s (l.eval ρ).toNat .read ρ x ∨ accesses B ρ md x ∨ accesses B ρ ms x ∨
      accesses B ρ d x ∨ accesses B ρ s x ∨ accesses B ρ l x
  | _, .mhavoc m h d l => fun x => accessAt B d (l.eval ρ).toNat .write ρ x ∨
      accesses B ρ m x ∨ accesses B ρ h x ∨ accesses B ρ d x ∨ accesses B ρ l x
  | _, .mfill m d data => fun x => accessAt B d data.length .write ρ x ∨
      accesses B ρ m x ∨ accesses B ρ d x
  | _, .smap m b es => fun x => accesses B ρ m x ∨ accesses B ρ b x ∨ accessesEnt B ρ b es x
  | _, .wselect w m a _ => fun x => accessAt B a w.bytes .read ρ x ∨
      accesses B ρ m x ∨ accesses B ρ a x
  | _, .wstore w m a v _ => fun x => accessAt B a w.bytes .write ρ x ∨
      accesses B ρ m x ∨ accesses B ρ a x ∨ accesses B ρ v x
def accessesIdx {n : Nat} (B : Bases) (ρ : Environment n) : Indices n → AccessSet n
  | .nil => fun _ => False
  | .cons x _ xs => fun y => accesses B ρ x y ∨ accessesIdx B ρ xs y
def accessesEnt {n : Nat} (B : Bases) (ρ : Environment n) (b : Term n .ptr) :
    Entries n → AccessSet n
  | .nil => fun _ => False
  | .cons off v es => fun y => entryAt B b off ρ y ∨ accesses B ρ v y ∨ accessesEnt B ρ b es y
end

/-- Every access built from syntax is `Decomposed` in an environment that
places the bases: the `DecomposedSet` premise is discharged. -/
theorem accessAt_decomposed {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n)
    (hB : Placed B R ρ) {a : Term n .ptr} {w : Nat} {k : AccessKind} {x : Access n}
    (hx : accessAt B a w k ρ x) : Decomposed R x := by
  obtain ⟨v, hv, rfl⟩ := hx
  unfold Decomposed
  have := view_decomposed B R ρ hB (sel a ρ) v hv
  rw [sel_addr] at this
  exact this

theorem entryAt_decomposed {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n)
    (hB : Placed B R ρ) {b : Term n .ptr} {off : Int} {x : Access n}
    (hx : entryAt B b off ρ x) : Decomposed R x := by
  obtain ⟨v, hv, rfl⟩ := hx
  unfold Decomposed
  have := view_decomposed B R ρ hB (sel b ρ) v hv
  rw [sel_addr] at this
  simp only [this, BitVec.ofInt_add, BitVec.add_assoc]

/-! ## `Covered` from syntax -/

/-- An access built from syntax covers its own span through its view base. -/
theorem covered_of_accessAt {n : Nat} {B : Bases} {S : AccessSet n} {a : Term n .ptr}
    {w : Nat} {k : AccessKind} {ρ : Environment n} {v : PView n}
    (hv : view B (sel a ρ) = some v) (hS : ∀ x, accessAt B a w k ρ x → S x) :
    Covered S v.prov (some k) (a.eval ρ).addr w :=
  Covered.self (S := S) (a := ⟨v.prov, (a.eval ρ).addr, w, k, v.int ρ⟩) (hS _ ⟨v, hv, rfl⟩)

/-- **A byte of a covered span.** Byte `j < w` of a span covered through `p`
is covered through `p` (the byte nodes of a wide access, W-ITE leaves,
W-SPLICE). -/
theorem _root_.SeaM.Premises.Covered.byte {n : Nat} {S : AccessSet n} {p : Nat} {k : Option AccessKind}
    {x : Address n} {w : Nat} (h : Covered S p k x w) {j : Nat} (hj : j < w) :
    Covered S p k (x + BitVec.ofNat n j) 1 := by
  apply h.sub
  rintro y ⟨i, hi, rfl⟩
  have : i = 0 := by omega
  subst this
  exact ⟨j, hj, by simp [offset]⟩

/-- The byte access of a wide access: same provenance, offset `off + j`. It is
`Decomposed` when the wide access is. -/
def _root_.SeaM.Premises.Access.byte {n : Nat} (a : Access n) (j : Nat) : Access n :=
  ⟨a.prov, a.addr + BitVec.ofNat n j, 1, a.kind, a.off + j⟩

theorem _root_.SeaM.Premises.Access.byte_decomposed {n : Nat} {R : Registry n} {a : Access n}
    (h : Decomposed R a) (j : Nat) : Decomposed R (a.byte j) := by
  unfold Decomposed at *
  simp only [Access.byte, h, BitVec.ofInt_add, BitVec.add_assoc]
  congr 2

/-- **Integer A-NOWRAP of a byte.** The integer no-wrap of a wide access gives
the no-wrap of each of its bytes at offset `off + j`: the premise C++ records
for a byte node `K + j` (`withByteOffset`, `ExprOpPtr.hh:381-396`) is the
program's premise on the wide access. -/
theorem _root_.SeaM.Premises.NoWrap.byte {n : Nat} {R : Registry n} {a : Access n} (h : NoWrap R a)
    {j : Nat} (hj : j < a.width) : NoWrap R (a.byte j) := by
  unfold NoWrap at *
  simp only [Access.byte]
  omega

/-- On the path `c`, an access at `ite c p q` is an access through the view
of `p`'s selected leaf. -/
theorem accessAt_ite_true {n : Nat} {B : Bases} {ρ : Environment n} {c : Term n .bool}
    {p q : Term n .ptr} {w : Nat} {k : AccessKind} {v : PView n} (hc : c.eval ρ = true)
    (hv : view B (sel p ρ) = some v) :
    accessAt B (.ite c p q) w k ρ ⟨v.prov, (p.eval ρ).addr, w, k, v.int ρ⟩ :=
  ⟨v, by rw [sel_ite_true p q hc]; exact hv, by simp [Term.eval, hc]⟩

theorem accessAt_ite_false {n : Nat} {B : Bases} {ρ : Environment n} {c : Term n .bool}
    {p q : Term n .ptr} {w : Nat} {k : AccessKind} {v : PView n} (hc : c.eval ρ = false)
    (hv : view B (sel q ρ) = some v) :
    accessAt B (.ite c p q) w k ρ ⟨v.prov, (q.eval ρ).addr, w, k, v.int ρ⟩ :=
  ⟨v, by rw [sel_ite_false p q hc]; exact hv, by simp [Term.eval, hc]⟩

/-- An access at a pointer with a view is in the access set with that view's
base and integer reading: for a node over an ite (C++ `view.node-ite`), the
provenance and offset are those of the access the execution makes through
its selected leaf. -/
theorem accessAt_of_view {n : Nat} {B : Bases} {ρ : Environment n} {a : Term n .ptr}
    {w : Nat} {k : AccessKind} {v : PView n} (h : view B a = some v) :
    accessAt B a w k ρ ⟨v.prov, (a.eval ρ).addr, w, k, v.int ρ⟩ := by
  obtain ⟨u, hu, hp, _, hi⟩ := view_sel B ρ a v h
  exact ⟨u, hu, by rw [hp, hi]⟩

/-- **The mcopy source byte.** For `j < len`, the source byte `src + j` of
`mcopy md ms d src len` is covered by a read through the view base of `src`. -/
theorem covered_mcopy_src {n : Nat} {B : Bases} {S : AccessSet n} {ρ : Environment n}
    (md ms : Term n .memory) (d src : Term n .ptr) (len : Term n (.bv n))
    (hS : ∀ x, accesses B ρ (.mcopy md ms d src len) x → S x) {v : PView n}
    (hv : view B (sel src ρ) = some v) {j : Nat} (hj : j < (len.eval ρ).toNat) :
    Covered S v.prov (some .read) ((src.eval ρ).addr + BitVec.ofNat n j) 1 :=
  (covered_of_accessAt hv fun x hx => hS x (Or.inr (Or.inl hx))).byte hj

theorem covered_mcopy_dst {n : Nat} {B : Bases} {S : AccessSet n} {ρ : Environment n}
    (md ms : Term n .memory) (d src : Term n .ptr) (len : Term n (.bv n))
    (hS : ∀ x, accesses B ρ (.mcopy md ms d src len) x → S x) {v : PView n}
    (hv : view B (sel d ρ) = some v) :
    Covered S v.prov (some .write) (d.eval ρ).addr (len.eval ρ).toNat :=
  covered_of_accessAt hv fun x hx => hS x (Or.inl hx)

/-- A node over a registered base, read as an access built from syntax, is an
`IndexAccess` (the hypothesis of `index_ne_entry_cpp`, `index_bounds_cpp`,
`index_ne_index_cpp`). -/
theorem indexAccess_of_syntax {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n)
    (hB : Placed B R ρ) (name p : Nat) (hp : B name = some p) (xs : Indices n)
    (c k : Int) (f : IndexFlag) {w : Nat} (hw : 0 < w) {kd : AccessKind} {x : Access n}
    (hx : accessAt B (.index (.var .ptr name) xs c k f) w kd ρ x) :
    IndexAccess R (.var .ptr name) xs c k f ρ x := by
  obtain ⟨v, hv, rfl⟩ := hx
  simp only [sel, view, hp, Option.map_some, Option.some.injEq] at hv
  subst hv
  exact ⟨hw, by simp [PView.addNode, Term.eval, hB name p hp], rfl,
    by simp [PView.addNode]⟩

/-! ## Rule theorems with `Covered` from syntax

The theorems of `SeaM.Pointer.PremiseRules` and `SeaM.Pointer.Index.StrideNoWrap`
assume `Covered` or `IndexAccess` for the participating accesses. Here the
access set `S ρ` only has to contain the accesses of the redex built from
syntax (`accesses`), and the provenances are the view bases of the selected
leaves. -/

/-- `row.store-skip` with `cmp.diff-base` under A-SEP, provenances from the
views of the selected leaves of the store and the read address. -/
theorem row_skip_view {n : Nat} (B : Bases) (S : Environment n → AccessSet n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => ASep (S ρ) ∧
        (∀ x, accesses B ρ (.select (.store m p v) q) x → S ρ x) ∧
        ∃ vp vq, view B (sel p ρ) = some vp ∧ view B (sel q ρ) = some vq ∧
          vp.prov ≠ vq.prov)
      (.select (.store m p v) q) (.select m q) := by
  intro ρ ⟨hsep, hS, vp, vq, hvp, hvq, hne⟩
  have hw := covered_of_accessAt (S := S ρ) hvp fun x hx => hS x (Or.inr (Or.inl (Or.inl hx)))
  have hr := covered_of_accessAt (S := S ρ) hvq fun x hx => hS x (Or.inl hx)
  exact Term.row_skip m p q v ρ (hsep.ne_of_covered hw hr.any hne)

/-- A leaf pair decided apart by A-SEP, with provenances that may depend on
the execution. -/
theorem unitOverlap_false_dyn {n : Nat} (S : Environment n → AccessSet n)
    (p q : Term n .ptr) :
    Term.ObsEquiv
      (fun ρ => ASep (S ρ) ∧ ∃ pw pr, pw ≠ pr ∧
        Covered (S ρ) pw (some .write) (p.eval ρ).addr 1 ∧
        Covered (S ρ) pr none (q.eval ρ).addr 1)
      (.unitOverlap p q) (.bool false) := by
  intro ρ ⟨hsep, pw, pr, hne, hw, hr⟩
  have := hsep.ne_of_covered hw hr hne
  simp [observe, Term.eval, Pointer.ptrEq, this]

/-- `row.store` with a compare tree whose then-leaf is decided apart by A-SEP
(`Term.row_tree_sep`), the leaf premise from syntax: on the path `c` the store
at `ite c p₁ p₂` is a write through the view of `p₁`'s selected leaf. -/
theorem row_tree_view {n : Nat} (B : Bases) (S : Environment n → AccessSet n)
    (m : Term n .memory) (c : Term n .bool) (p₁ p₂ q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => c.eval ρ = true → ASep (S ρ) ∧
        (∀ x, accesses B ρ (.select (.store m (.ite c p₁ p₂) v) q) x → S ρ x) ∧
        ∃ vp vq, view B (sel p₁ ρ) = some vp ∧ view B (sel q ρ) = some vq ∧
          vp.prov ≠ vq.prov)
      (.select (.store m (.ite c p₁ p₂) v) q)
      (.ite (.ite c (.bool false) (.unitOverlap p₂ q)) v (.select m q)) := by
  have hrow := Term.row m (.ite c p₁ p₂) q v
  have hleaf : Term.ObsEquiv
      (fun ρ => c.eval ρ = true → ASep (S ρ) ∧
        (∀ x, accesses B ρ (.select (.store m (.ite c p₁ p₂) v) q) x → S ρ x) ∧
        ∃ vp vq, view B (sel p₁ ρ) = some vp ∧ view B (sel q ρ) = some vq ∧
          vp.prov ≠ vq.prov)
      (.unitOverlap (.ite c p₁ p₂) q) (.ite c (.bool false) (.unitOverlap p₂ q)) := by
    intro ρ h
    apply (Term.unitOverlap_ite_left c p₁ p₂ q).trans
      (Term.ObsEquiv.ite_then c _ (unitOverlap_false_dyn S p₁ q)) ρ
    refine ⟨trivial, fun hc => ?_⟩
    obtain ⟨hsep, hS, vp, vq, hvp, hvq, hne⟩ := h hc
    have hw : Covered (S ρ) vp.prov (some .write) (p₁.eval ρ).addr 1 :=
      Covered.self (S := S ρ) (a := ⟨vp.prov, (p₁.eval ρ).addr, 1, .write, vp.int ρ⟩)
        (hS _ (Or.inr (Or.inl (Or.inl (accessAt_ite_true hc hvp)))))
    have hr := covered_of_accessAt (S := S ρ) hvq fun x hx => hS x (Or.inl hx)
    exact ⟨hsep, vp.prov, vq.prov, hne, hw, hr.any⟩
  have hite := Term.ObsEquiv.ite_congr hleaf (Term.ObsEquiv.refl _ v)
    (Term.ObsEquiv.refl _ (.select m q))
  exact (hrow.trans hite).weaken fun _ h => ⟨trivial, h⟩

/-- The provenance a dead-leaf test reads: the view base of the leaf (`0` if it
has none; such a leaf is never pruned below, `view_isSome` is assumed). -/
def provOf {n : Nat} (B : Bases) (p : Term n .ptr) : Nat :=
  ((view B p).map PView.prov).getD 0

/-- The `Covered` hypothesis of the `addr.prune-size0` theorems from syntax:
an access whose selected ite leaf has a view is covered through that view's
base. -/
theorem covered_leafAt {n : Nat} {B : Bases} {S : AccessSet n} {ρ : Environment n}
    {a : Term n .ptr} {w : Nat} {k : AccessKind}
    (hS : ∀ x, accessAt B a w k ρ x → S x) (hv : (view B (Prune.leafAt a ρ)).isSome) :
    Covered S (provOf B (Prune.leafAt a ρ)) (some k) (a.eval ρ).addr w := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨w, hw, hp⟩ := view_sel_prov (ρ := ρ) hv
  rw [sel_leafAt] at hw
  have := covered_of_accessAt hw hS
  simpa [provOf, hv, hp] using this

/-- `addr.prune-size0` at a read under A-NULL, with the access from syntax
(`Prune.select_prune_null`). -/
theorem select_prune_null_view {n : Nat} (B : Bases) (dead : Term n .ptr → Bool)
    (R : Registry n) (hdead : ∀ p, dead p = true → (R (provOf B p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (a a' : Term n .ptr)
    (h : Prune.prune dead a = some a') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧ (∀ x, accesses B ρ (.select m a) x → S ρ x) ∧
        (view B (Prune.leafAt a ρ)).isSome)
      (.select m a) (.select m a') :=
  (Prune.select_prune_null dead R (provOf B) hdead S m a a' h).weaken fun _ ⟨hn, hS, hv⟩ =>
    ⟨hn, (covered_leafAt (fun x hx => hS x (Or.inl hx)) hv).any⟩

/-- `addr.prune-size0` at a store under A-NULL, with the access from syntax. -/
theorem store_prune_null_view {n : Nat} (B : Bases) (dead : Term n .ptr → Bool)
    (R : Registry n) (hdead : ∀ p, dead p = true → (R (provOf B p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (a a' : Term n .ptr)
    (v : Term n (.bv 8)) (h : Prune.prune dead a = some a') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧ (∀ x, accesses B ρ (.store m a v) x → S ρ x) ∧
        (view B (Prune.leafAt a ρ)).isSome)
      (.store m a v) (.store m a' v) :=
  (Prune.store_prune_null dead R (provOf B) hdead S m a a' v h).weaken fun _ ⟨hn, hS, hv⟩ =>
    ⟨hn, covered_leafAt (fun x hx => hS x (Or.inl hx)) hv⟩

/-- **R-STRIDE as C++ fires it, with the `IndexAccess` from syntax.** The read
`idx = PTR_INDEX_F(obj, xs, c, K)` over a registered base is an access of the
program's access set with integer offset `O + K`; integer A-NOWRAP of that set
gives the hypothesis of `Term.smap_stride_skip_cpp`. The integer offset is the
reading of *this* term: if a rewrite changed `K` by a multiple of `2^n` (`validation/fuzz/regress/absorbk-rstride.mlir`,
`SeaM.Pointer.ViewRewrites`), `S` must still contain the rewritten read with
this reading, which the program's premise does not give. -/
theorem smap_stride_skip_view {n : Nat} (B : Bases) (R : Registry n)
    (S : Environment n → AccessSet n) (name p : Nat) (hp : B name = some p)
    (m : Term n .memory) (xs : Indices n) (c k o g : Int) (f : IndexFlag)
    (v : Term n (.bv 8)) (tail : Entries n) (ho : 0 ≤ o) (hd : ¬ g ∣ o-c-k) :
    Term.ObsEquiv (fun ρ =>
      Placed B R ρ ∧ ANoWrap R (S ρ) ∧
      (∀ x, accesses B ρ (.select (.smap m (.var .ptr name) (.cons o v tail))
        (.index (.var .ptr name) xs c k f)) x → S ρ x) ∧
      IndexPromise (.var .ptr name) xs c f ρ ∧
      (((Term.var .ptr name : Term n .ptr).eval ρ).addr.toNat : Int) + o < (2^n : Nat) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m (.var .ptr name) (.cons o v tail)) (.index (.var .ptr name) xs c k f))
      (.select (.smap m (.var .ptr name) tail) (.index (.var .ptr name) xs c k f)) := by
  apply (Term.smap_stride_skip_cpp m (.var .ptr name) xs c k o g f v tail ho hd).weaken
  intro ρ ⟨hB, hnw, hS, hpr, he, hg⟩
  refine ⟨hpr, he, fun _ => ?_, hg⟩
  have hv : view B (sel (.index (.var .ptr name) xs c k f) ρ) =
      some ((⟨p, .bv 0, fun _ => 0⟩ : PView n).addNode xs c k f) := by
    simp [sel, view, hp]
  have hx : accessAt B (.index (.var .ptr name) xs c k f) 1 .read ρ _ := ⟨_, hv, rfl⟩
  exact ⟨R, S ρ, _, hnw, hS _ (Or.inl hx),
    indexAccess_of_syntax B R ρ hB name p hp xs c k f (by decide) hx⟩

end SeaM.Pointer.View
