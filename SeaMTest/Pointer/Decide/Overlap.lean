-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Overlap
import SeaMTest.Pointer.Index.Stride

/-! Controls for `SeaM.Pointer.Decide.Overlap`.

(i) `ptrindex.absorb-k` after a modular fold, then R-STRIDE (sea-mlir cfe9cc3,
`include/sea/Expr/SeaMRules.hh:944-958` and `:996-1041`;
`include/sea/Expr/ExprOpPtr.hh:426-430`). n = 8, object base 16, size 16. The
program reads at `ite(g, a[3i] nusw, u) + 100 + 100`. The two numerals are
added to an unflagged node over the ite, so they fold modulo `2^8` into
`c = 200`. After the ite push, `absorb-k` writes `K = signed(200) = -56` on the
promised leaf. At `i = 1` the read is at `16 + 3 + 200 = 219`, the entry
`a + 203` (stored as `a + 100 + 103`). The integer offsets of both accesses
(components read signed, summed in `ℤ`: the convention on `Access.off`) are
`203`, so integer A-NOWRAP holds. Every syntactic check of R-STRIDE passes
with `K = -56` (`o - c - K = 259`, which 3 does not divide), yet the node is at
the entry. `index_ne_entry_cpp` is not contradicted: its no-wrap hypothesis
for `K = -56` is false here (`ab_cpp_hypothesis_false`). The program's
premise is the one for `K = 200` (`ab_read_integer`). So `absorb-k`, which is
exact on addresses, breaks the link between the program's A-NOWRAP and the K
that R-STRIDE reads.

(ii) The unit alias context: a cross-provenance pair in which neither access
is a write is not decided by A-SEP. -/
namespace SeaM.Pointer.OverlapExamples
open SeaM.Premises StrideExamples

def abObj : Obj 8 := ⟨16, 16⟩
def abR : Registry 8 := fun _ => abObj
def abBase : Term 8 .ptr := .fromBits (.bv 16)
def abXs : Indices 8 := .cons (.bv 1) 3 .nil
/-- The program's read address on the promised leaf, after the fold:
`(a[3i] nusw) + 200` as an unflagged constant-only node. -/
def abFolded : Term 8 .ptr := .index (.index abBase abXs 0 0 .nusw) .nil 200 0 .plain
/-- The node `absorb-k` builds. -/
def abAbsorbed : Term 8 .ptr := .index abBase abXs 0 (-56) .nusw

theorem ab_signed : (BitVec.ofInt 8 (200 + 0)).toInt = -56 := by decide

theorem ab_absorb_exact : (abFolded.eval env).addr = (abAbsorbed.eval env).addr := by
  have := Term.index_absorb_address abBase abXs 0 0 200 0 .nusw env
  rw [ab_signed] at this
  simpa [abFolded, abAbsorbed] using this

/-- The integer offset is not kept: `200 ≠ -56`. -/
theorem ab_absorb_not_integer : ¬ ((BitVec.ofInt 8 (200 : Int)).toInt = 200) := by decide

/-- The R-STRIDE guard with `K = -56`: P3, the K window, the entry, the gcd test. -/
theorem ab_promise : IndexPromise abBase abXs 0 .nusw env := by
  constructor <;> simp [abBase, abXs, Indices.productsFit, indexFits,
    Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]

theorem ab_window :
    (abObj.base.toNat : Int) + abObj.size - ((2^8 : Nat) : Int) ≤ -56 ∧
      (-56 : Int) ≤ abObj.base.toNat := by decide

theorem ab_entry : (0 : Int) ≤ 203 ∧ ((abBase.eval env).addr.toNat : Int) + 203 < (2^8 : Nat) := by
  decide

theorem ab_gcd : (3 : Int) ∣ abXs.integerSum .nusw env ∧ ¬ (3 : Int) ∣ 203 - 0 - (-56) := by
  refine ⟨?_, by decide⟩
  simp [abXs, Indices.integerSum, indexInteger, Term.eval]

/-- The node is at the entry. -/
theorem ab_hits : (abAbsorbed.eval env).addr = (abBase.eval env).addr + BitVec.ofInt 8 203 := by
  decide

/-- The program's two accesses at `219`: the read (`3 + 100 + 100`) and the
store of the entry (`100 + 103`), integer offset `203` each. -/
def abRead : Access 8 := ⟨0, 219, 1, .read, 203⟩
def abStore : Access 8 := ⟨0, 219, 1, .write, 203⟩
def abS : AccessSet 8 := fun a => a = abRead ∨ a = abStore

theorem ab_decomposed : DecomposedSet abR abS := by
  rintro a (rfl | rfl) <;> (unfold Decomposed; decide)

theorem ab_ANoWrap : ANoWrap abR abS := by
  rintro a (rfl | rfl) _ <;> (unfold NoWrap; decide)

theorem ab_ASep : ASep abS := by
  rintro a b (rfl | rfl) (rfl | rfl) hne <;> exact absurd rfl hne

theorem ab_ANull : ANull abR abS := by
  rintro a (rfl | rfl) h <;> simp [abR, abObj] at h

/-- The program read is an `IndexAccess` at the integer `K = 200`. -/
theorem ab_read_integer : IndexAccess abR abBase abXs 0 200 .nusw env abRead := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [abRead, abXs, Indices.integerSum, indexInteger, Term.eval]

/-- `index_ne_entry_cpp`'s no-wrap hypothesis at the absorbed `K = -56` is false:
every other hypothesis holds and the conclusion fails. -/
theorem ab_cpp_hypothesis_false :
    ¬ ∃ (R : Registry 8) (S : AccessSet 8) (a : Access 8),
      ANoWrap R S ∧ S a ∧ IndexAccess R abBase abXs 0 (-56) .nusw env a := by
  intro h
  exact index_ne_entry_cpp abBase abXs 0 (-56) 203 3 .nusw env ab_promise ab_entry
    (fun _ => h) ab_gcd.1 ab_gcd.2 ab_hits

/-- **The firing is wrong under the program premises.** The program's access
set satisfies A-SEP, A-NULL and integer A-NOWRAP, the R-STRIDE guard at the
absorbed node passes, and skipping the entry changes the value read. -/
theorem absorb_breaks_cpp :
    ASep abS ∧ ANull abR abS ∧ ANoWrap abR abS ∧ DecomposedSet abR abS ∧
    (Term.select (.smap (.constMem (.bv 0)) abBase (.cons 203 (.bv 7) .nil)) abAbsorbed).eval env ≠
      (Term.select (.smap (.constMem (.bv 0)) abBase .nil) abAbsorbed).eval env :=
  ⟨ab_ASep, ab_ANull, ab_ANoWrap, ab_decomposed, by decide⟩

/-! ## (ii) Two reads -/

/-- Two reads of one cell through different provenances: A-SEP holds and the
pair overlaps, so `AliasCtx` needs a write on one side. -/
def rrA : Access 8 := ⟨0, 5, 1, .read, 0⟩
def rrB : Access 8 := ⟨1, 5, 1, .read, 0⟩
def rrS : AccessSet 8 := fun a => a = rrA ∨ a = rrB

theorem rr_ASep : ASep rrS := by
  rintro a b (rfl | rfl) (rfl | rfl) _ hw <;> simp [rrA, rrB] at hw

theorem rr_same_cell : Covered rrS 0 (some .read) 5 1 ∧ Covered rrS 1 (some .read) 5 1 :=
  ⟨Covered.self (S := rrS) (Or.inl rfl), Covered.self (S := rrS) (Or.inr rfl)⟩

end SeaM.Pointer.OverlapExamples
