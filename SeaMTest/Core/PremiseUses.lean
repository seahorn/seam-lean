-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremiseUses
import SeaM.StoreMap.PremiseRules
import SeaMTest.Core.Premises

/-! Negative controls and non-vacuity for the A-SEP and A-NULL rule theorems
(`SeaM.Core.PremiseUses`, `SeaM.Pointer.PremiseRules`,
`SeaM.MemOps.PremiseRules`, `SeaM.StoreMap.PremiseRules`). -/
namespace SeaM.PremiseUsesExamples

open SeaM.Premises SeaM.PremisesExamples

/-! ## (i) R-SKIP needs A-SEP, not "no write lands in another object"

The padding set of `SeaMTest.Core.Premises`: the write through provenance 0
and the read through provenance 1 meet in the padding cell 4. Both are
covered with the kinds the skip theorems ask for, and the rejected reading
`NoWriteInOther` holds, but the skip gives the wrong value. -/

theorem pad_skip_hypotheses_but_S1 :
    NoWriteInOther padR padS ∧ ¬ ASep padS ∧
      Covered padS 0 (some .write) padW.addr 1 ∧ Covered padS 1 none padRd.addr 1 ∧
      readWide (writeWide (fun _ => (0 : Byte)) padW.addr (1 : BitVec (8 * 1))) padRd.addr 1 ≠
        readWide (fun _ => (0 : Byte)) padRd.addr 1 :=
  ⟨pad_noWriteInOther, pad_not_ASep, Covered.self (S := padS) (Or.inl rfl),
    (Covered.self (S := padS) (Or.inr rfl)).any, pad_skip_wrong⟩

/-! ## (ii) The skip needs the store covered by a write

Two reads of cell 4 through provenances 0 and 1 satisfy A-SEP
(`rr_ASep`). If the store at 4 through provenance 0 were covered only by the
read, the skip would be wrong: the kind `some .write` cannot be weakened. -/

theorem rr_store_covered_by_read_only :
    ASep rrS ∧ Covered rrS 0 (some .read) 4 1 ∧ Covered rrS 1 none 4 1 ∧
      ¬ Covered rrS 0 (some .write) 4 1 ∧
      readWide (writeWide (fun _ => (0 : Byte)) (4 : Address 4) (1 : BitVec (8 * 1))) 4 1 ≠
        readWide (fun _ => (0 : Byte)) (4 : Address 4) 1 := by
  refine ⟨rr_ASep, Covered.self (S := rrS) (Or.inl rfl),
    (Covered.self (S := rrS) (Or.inr rfl)).any, ?_, by decide⟩
  rintro ⟨a, (rfl | rfl), hp, hk, _⟩
  · simp [rrRd0] at hk
  · simp [padRd] at hp

/-! ## (iii) WOW-COMMUTE needs write / write separation

Write / read separation alone (the pairs with exactly one write) holds for
two writes of cell 0 through provenances 0 and 1, and the two orders of the
stores give different memories. -/

/-- A-SEP restricted to write / read pairs. -/
def ASepWriteRead {n : Nat} (S : AccessSet n) : Prop :=
  ∀ a b, S a → S b → a.prov ≠ b.prov → a.kind = .write → b.kind = .read →
    ∀ x, a.cell x → b.cell x → False

def wwA : Access 4 := ⟨0, 0, 1, .write, 0⟩
def wwB : Access 4 := ⟨1, 0, 1, .write, 0⟩
def wwS : AccessSet 4 := fun a => a = wwA ∨ a = wwB

theorem ww_writeRead : ASepWriteRead wwS := by
  rintro a b _ (rfl | rfl) _ _ hb <;> simp [wwA, wwB] at hb

theorem ww_not_ASep : ¬ ASep wwS := by
  intro h
  exact h wwA wwB (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inl rfl) 0
    ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩

theorem ww_commute_wrong :
    Covered wwS 0 (some .write) 0 1 ∧ Covered wwS 1 (some .write) 0 1 ∧
      storeByte (storeByte (fun _ => (0 : Byte)) (0 : Address 4) 2) 0 1 ≠
        storeByte (storeByte (fun _ => (0 : Byte)) (0 : Address 4) 1) 0 2 := by
  refine ⟨Covered.self (S := wwS) (Or.inl rfl), Covered.self (S := wwS) (Or.inr rfl), ?_⟩
  intro h
  have := congrFun h 0
  simp [storeByte] at this

/-! ## (iv) A-NULL pruning needs `Covered`

The empty access set satisfies A-NULL. Without the access being covered,
the size-0 leaf may be the address that is read, and pruning it changes the
value. -/

theorem empty_ANull (R : Registry 4) : ANull R (fun _ => False) := fun _ h => h.elim

theorem prune_needs_covered :
    ANull (fun _ => ⟨0, 0⟩) (fun _ : Access 4 => False) ∧
      ¬ Covered (fun _ : Access 4 => False) 0 none 0 1 ∧
      (fun x : Address 4 => if x = 0 then (1 : Byte) else 0) 0 ≠
        (fun x : Address 4 => if x = 0 then (1 : Byte) else 0) 8 := by
  refine ⟨empty_ANull _, ?_, by decide⟩
  rintro ⟨a, h, _⟩
  exact h

/-! ## (v) Non-vacuity: the A-SEP skip premises hold together

`usedS` (`SeaMTest.Core.Premises`, (vii)) is A-SEP with a write through
provenance 0 and a read through provenance 1. -/

theorem used_skip_premises :
    ASep usedS ∧ Covered usedS 0 (some .write) usedW.addr 2 ∧
      Covered usedS 1 none usedRd.addr 4 :=
  ⟨used_ASep, Covered.self (S := usedS) (Or.inl rfl),
    (Covered.self (S := usedS) (Or.inr rfl)).any⟩

/-- The premises give the skip on a concrete memory. -/
theorem used_skip :
    readWide (writeWide (fun _ => (0 : Byte)) usedW.addr (0xFFFF : BitVec (8 * 2)))
        usedRd.addr 4 =
      readWide (fun _ => (0 : Byte)) usedRd.addr 4 :=
  read_write_separate _ _ _ _
    (used_skip_premises.1.separate used_skip_premises.2.1 used_skip_premises.2.2
      (by decide))

end SeaM.PremiseUsesExamples
