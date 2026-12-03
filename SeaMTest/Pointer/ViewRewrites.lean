-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.ViewRewrites

/-! Controls for `SeaM.Pointer.View` and `SeaM.Pointer.ViewRewrites`.

(i) The view of a two-base sum is none (`mentionsBase`, sea-mlir cfe9cc3
`include/sea/Expr/SeaMRules.hh:1445-1471`): `a + (b - a)` is not a pointer
into `a`.

(ii) `addressPlus` on an unflagged node stores `c = (c + o) mod 2^n` with `o`
unsigned: `p + (-1)` gets `c = 255` at n = 8, while the program reads `-1`.

(iii) A re-association of a flat pointer sum changes the summands:
`(a + 100) + 100` reads `200`, `a + (100 + 100)` reads `signed(200) = -56`.

(iv) The absorb-k fold (`validation/fuzz/regress/absorbk-rstride.mlir`) from syntax. n = 8, object `a` at 16 of size 16, `i = 1`. The program
read `(a[3i] nusw + 100) + 100` (two `addr.add`, each a node) has view
offset `203` (`3 + 100 + 100`), and its integer A-NOWRAP holds. After the
`addressPlus` fold (`c = 200`) and `absorb-k` (`K = signed(200) = -56`) the
same address reads `-53`, whose no-wrap fails: the A-NOWRAP that R-STRIDE
consumes at the rewritten node is not the program's.

(v) `view.node-ite` (the ite case of `view`). n = 8, the condition `c` is
false in the environment. The node `ite(c, a + 1, a + 2) + 3` has a view on
object `a` with integer offset `5`, the offset of the leaf `c` selects. The
view composes in two ways the C++ views (sea-mlir a8ea692
`include/sea/Expr/SeaMRules.hh`): the bv sum `to_int(ite(c, a + 1, a + 2) + 3)
+ 4` (:1449, a node in an integer sum), and a node over an ite whose leaf is
itself that node (:1341, each leaf is viewed with the full `view()`). Lean also
reads `from_int` through, so the leaf `from_int(to_int(ite(c, a + 1, a + 2) +
3) + 4)` has a view here; the C++ has none for it (`view()` of `from_int` is
none, and a chain over another operand, `from_int` included, has none, :1360),
so conjuncts on that leaf witness Lean's superset, not a C++ view. Negative controls, where the C++ has no view either: over
`ite(c, a, b)` the leaves view two objects (:1342); a leaf read from memory
has no view, so neither has a node over an ite with it (:1341-1342). An ite
view whose offset uses another condition (`true` instead of `c`) gives a
wrong address and a wrong integer offset. A bare ite whose branches view one
object has a view here and none in the C++ (which reads an ite only as the
operand of a node chain, :1372): `view` is a superset. -/
namespace SeaM.Pointer.ViewRewritesExamples
open SeaM.Premises SeaM.Pointer.View SeaM.Pointer.ViewRewrites

/-- Pointer variable 0 is object 0, pointer variable 1 is object 1. -/
def vB : Bases := fun k => if k < 2 then some k else none
def vR : Registry 8 := fun k => if k = 0 then ⟨16, 16⟩ else ⟨64, 16⟩

def vEnv : Environment 8
  | .bool, _ => false
  | .bv w, _ => BitVec.ofNat w 1
  | .ptr, k => if k = 0 then fromRaw 16 else fromRaw 64
  | .memory, _ => fun _ => 0

theorem vEnv_placed : Placed vB vR vEnv := by
  intro name k h
  simp only [vB] at h
  split at h
  · cases h
    rename_i hk
    rcases (by omega : name = 0 ∨ name = 1) with rfl | rfl <;> decide
  · cases h

def va : Term 8 .ptr := .var .ptr 0
def vb : Term 8 .ptr := .var .ptr 1

/-- (i) `a + (b - a)` has no view. -/
theorem two_bases_no_view :
    view vB (.fromInt (.add (.addr va) (.sub (.addr vb) (.addr va))) : Term 8 .ptr) = none := by
  simp [view, va, vb, vB, mentionsBase]

/-- (ii) `addressPlus` on an unflagged node with `o = -1` does not keep the
integer reading (`255 ≠ -1`). -/
theorem addressPlus_plain_neg :
    ¬ (((0 : Int) + (255#8 : BitVec 8).toNat) % 2^8 = 0 + (255#8 : BitVec 8).toInt) := by
  decide

/-- (iii) The flat sum `(a + 100) + 100` reads `200`. -/
def flatTwo : Term 8 .ptr := .fromInt (.add (.add (.addr va) (.bv 100)) (.bv 100))
/-- The folded flat sum `a + 200` reads `signed(200) = -56`. -/
def flatOne : Term 8 .ptr := .fromInt (.add (.addr va) (.bv 200))

theorem flat_fold_control :
    (flatTwo.eval vEnv).addr = (flatOne.eval vEnv).addr ∧
      (∃ v, view vB flatTwo = some v ∧ v.prov = 0 ∧ v.int vEnv = 200) ∧
      (∃ v, view vB flatOne = some v ∧ v.prov = 0 ∧ v.int vEnv = -56) := by
  refine ⟨by decide, ⟨_, rfl, rfl, by decide⟩, ⟨_, rfl, rfl, by decide⟩⟩

/-- (iv) The program read `(a[3i] nusw + 100) + 100`. -/
def absorbKXs : Indices 8 := .cons (.var (.bv 8) 0) 3 .nil
def absorbKNode : Term 8 .ptr := .index va absorbKXs 0 0 .nusw
def absorbKProg : Term 8 .ptr := .index (.index absorbKNode .nil 100 0 .plain) .nil 100 0 .plain
/-- After the `addressPlus` fold. -/
def absorbKFolded : Term 8 .ptr := .index absorbKNode .nil 200 0 .plain
/-- After `absorb-k`. -/
def absorbKAbsorbed : Term 8 .ptr := .index va absorbKXs 0 (-56) .nusw

theorem absorbK_addresses :
    (absorbKProg.eval vEnv).addr = (absorbKAbsorbed.eval vEnv).addr ∧
      (absorbKFolded.eval vEnv).addr = (absorbKAbsorbed.eval vEnv).addr := by
  decide

theorem absorbK_absorbs : absorbK absorbKFolded = some absorbKAbsorbed := by
  simp only [absorbK, absorbKFolded, absorbKNode, absorbKAbsorbed, flagged, ite_true]
  rfl

/-- The program read's access built from syntax: provenance 0, offset 203. -/
def absorbKProgAccess : Access 8 := ⟨0, 219, 1, .read, 203⟩
/-- The rewritten read's access built from syntax: provenance 0, offset -53. -/
def absorbKAbsAccess : Access 8 := ⟨0, 219, 1, .read, -53⟩

theorem absorbK_prog_access : accessAt vB absorbKProg 1 .read vEnv absorbKProgAccess := by
  refine ⟨((⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode absorbKXs 0 0 .nusw).addNode .nil 100 0 .plain
    |>.addNode .nil 100 0 .plain, ?_, ?_⟩
  · simp [sel, view, absorbKProg, absorbKNode, va, vB]
  · simp only [absorbKProgAccess, PView.addNode, Access.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem absorbK_abs_access : accessAt vB absorbKAbsorbed 1 .read vEnv absorbKAbsAccess := by
  refine ⟨(⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode absorbKXs 0 (-56) .nusw, ?_, ?_⟩
  · simp [sel, view, absorbKAbsorbed, va, vB]
  · simp only [absorbKAbsAccess, PView.addNode, Access.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The program's integer A-NOWRAP holds at its read; at the rewritten read it
fails. Both accesses are `Decomposed` (`accessAt_decomposed`). -/
theorem absorbK_nowrap_differs : NoWrap vR absorbKProgAccess ∧ ¬ NoWrap vR absorbKAbsAccess := by
  simp only [NoWrap, vR, absorbKProgAccess, absorbKAbsAccess]
  decide

theorem absorbK_both_decomposed : Decomposed vR absorbKProgAccess ∧ Decomposed vR absorbKAbsAccess :=
  ⟨accessAt_decomposed vB vR vEnv vEnv_placed absorbK_prog_access,
   accessAt_decomposed vB vR vEnv vEnv_placed absorbK_abs_access⟩

/-- (v) The condition of the ite, false in `vEnv`. -/
def iteCond : Term 8 .bool := .var .bool 0
/-- `a + 1` and `a + 2` as nodes. -/
def iteLeafT : Term 8 .ptr := .index va .nil 1 0 .plain
def iteLeafE : Term 8 .ptr := .index va .nil 2 0 .plain
/-- The node `ite(c, a + 1, a + 2) + 3`. -/
def iteNode : Term 8 .ptr := .index (.ite iteCond iteLeafT iteLeafE) .nil 3 0 .plain

/-- The leaves' views. -/
def iteViewT : PView 8 := (⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 1 0 .plain
def iteViewE : PView 8 := (⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 2 0 .plain
/-- The ite view of the node, and the same with the wrong condition `true`. -/
def iteNodeView : PView 8 := (PView.ite iteCond iteViewT iteViewE).addNode .nil 3 0 .plain
def iteWrongCond : PView 8 := (PView.ite (.bool true) iteViewT iteViewE).addNode .nil 3 0 .plain

/-- (v) The node over the ite has a view on object `a` with integer offset `5`
(the else leaf `a + 2`, plus `3`). -/
theorem iteNode_view :
    view vB iteNode = some iteNodeView ∧ iteNodeView.prov = 0 ∧ iteNodeView.int vEnv = 5 := by
  refine ⟨?_, rfl, by decide⟩
  simp [view, iteNode, iteNodeView, iteLeafT, iteLeafE, iteViewT, iteViewE, va, vB,
    PView.ite, PView.addNode]

/-- The ite view's offset is the offset of the selected leaf `a + 2 + 3`. -/
theorem iteNode_sel :
    sel iteNode vEnv = .index iteLeafE .nil 3 0 .plain := by
  simp [sel, iteNode, iteCond, iteLeafE, va, Term.eval, vEnv]

/-- (v) Leaves on two objects: each leaf has a view, the bases differ, and the
node over their ite has no view (the C++ `v->base != base`, :1342). -/
theorem iteNode_two_bases :
    (∃ v, view vB va = some v ∧ v.prov = 0) ∧ (∃ v, view vB vb = some v ∧ v.prov = 1) ∧
      view vB (.index (.ite iteCond va vb) .nil 3 0 .plain : Term 8 .ptr) = none := by
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_⟩
  simp [view, va, vb, vB, PView.addNode]

/-- (v) A leaf whose own view needs a node over an ite, under a conversion and
a sum (Lean's read-through of `from_int`; the C++ has no view of it). -/
def iteLeafConv : Term 8 .ptr := .fromInt (.add (.toInt iteNode) (.bv 4))

/-- (v) **Composition.** The bv sum `to_int(iteNode) + 4` has a view on object
`a` with integer offset `5 + 4` (the C++ views it, :1449). A node over an ite
whose leaf is `iteNode` itself has a view on `a` (the C++ views it, :1341):
with `iteNode` in the then branch (not selected in `vEnv`) the integer offset
is the else leaf `a + 1`'s, with it in the else branch it is `5`. The leaf
`from_int(to_int(iteNode) + 4)` is Lean's read-through, not a C++ view: its
conjuncts witness Lean's superset. -/
theorem iteNode_leaf_view :
    (view vB (.add (.toInt iteNode) (.bv 4) : Term 8 (.bv 8))).map
        (fun v => (v.prov, v.int vEnv)) = some (0, 9) ∧
      (view vB (.index (.ite iteCond iteNode iteLeafT) .nil 0 0 .plain)).map
        (fun v => (v.prov, v.int vEnv)) = some (0, 1) ∧
      (view vB (.index (.ite iteCond iteLeafT iteNode) .nil 0 0 .plain)).map
        (fun v => (v.prov, v.int vEnv)) = some (0, 5) ∧
      (view vB iteLeafConv).map (fun v => (v.prov, v.int vEnv)) = some (0, 9) ∧
      (view vB (.index (.ite iteCond iteLeafConv iteLeafT) .nil 0 0 .plain)).map
        (fun v => (v.prov, v.int vEnv)) = some (0, 1) ∧
      (view vB (.index (.ite iteCond iteLeafT iteLeafConv) .nil 0 0 .plain)).map
        (fun v => (v.prov, v.int vEnv)) = some (0, 9) := by
  decide

/-- (v) A leaf with no view: a pointer read from memory is data (C++
`mentionsBase` stops at a load, :1249-1252, and `view()` of it is none), so a node over
an ite with that leaf has no view (:1341-1342). -/
def iteLeafLoad : Term 8 .ptr := .fromBits (.select (.var .memory 0) va)

theorem iteNode_leaf_no_view :
    view vB iteLeafLoad = none ∧
      view vB (.index (.ite iteCond iteLeafLoad iteLeafT) .nil 0 0 .plain) = none := by
  constructor <;> simp [view, iteLeafLoad]

/-- (v) A bare ite whose branches view one object has a view (the C++ has none:
it reads an ite only as the operand of a node chain): `view` is a superset of
the C++ view. -/
theorem iteBare_view :
    (view vB (.ite iteCond iteLeafT iteLeafE)).map (fun v => (v.prov, v.int vEnv)) =
      some (0, 2) := by
  decide

/-- (v) With the condition `true` instead of `c` the offset selects the other
leaf: the address `view_addr` states and the integer offset are both
wrong in `vEnv`. -/
theorem iteNode_wrong_cond :
    (iteNode.eval vEnv).addr ≠ (vR iteWrongCond.prov).base + iteWrongCond.off.eval vEnv ∧
      iteWrongCond.int vEnv ≠ 5 := by
  decide

end SeaM.Pointer.ViewRewritesExamples
