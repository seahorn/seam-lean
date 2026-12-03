-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Eval

/-! # `Agree` from the accesses of a term

`Agree` asks, of every access a term reaches, that the access lie in the
object of its provenance. When no access of a term lies under an ite or a
Boolean short-circuit (`AccessesUnguarded`), the term reaches all its
accessTerms, so `Agree` of it is exactly the conjunction of the accessTerms' own
conditions (`accessCond`): `agree_of_accessCond` (any term) and
`accessCond_of_agree` (unguarded terms).

`agree_of_access_sub`: if every access subterm of `t` is an access
subterm of `e` (`accessTerms`) and `e`'s accesses are unguarded, `Agree` of `e` gives
`Agree` of `t`. This discharges the `Agree` side condition of `ite.same`
(`sim_ite_same_then`, `SeaM.Object.Trail`) from syntax: the kept branch has
no access the dropped branch lacks, and the dropped branch has no access
under an ite or a short-circuit. Nothing is asked of the guards of `t`'s
accesses. The guard condition on `e` is needed: an access under an ite
branch the execution does not take is not reached (control in
`SeaMTest.Object.Representatives`). -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

variable {n : Nat}

mutual
/-- The access subterms of a term: every byte, wide, range and store-map access and every cell
compare, with their own access subterms, wherever they occur. -/
def accessTerms : {s : PTy} → Term n s → List (Σ s, Term n s)
  | _, .var _ _ => []
  | _, .bool _ => []
  | _, .bv _ => []
  | _, .ite c t e => accessTerms c ++ (accessTerms t ++ accessTerms e)
  | _, .eq a b => accessTerms a ++ accessTerms b
  | _, .ult a b => accessTerms a ++ accessTerms b
  | _, .add a b => accessTerms a ++ accessTerms b
  | _, .sub a b => accessTerms a ++ accessTerms b
  | _, .mul a b => accessTerms a ++ accessTerms b
  | _, .udiv a b => accessTerms a ++ accessTerms b
  | _, .sdiv a b => accessTerms a ++ accessTerms b
  | _, .urem a b => accessTerms a ++ accessTerms b
  | _, .srem a b => accessTerms a ++ accessTerms b
  | _, .bvAnd a b => accessTerms a ++ accessTerms b
  | _, .bvOr a b => accessTerms a ++ accessTerms b
  | _, .bvXor a b => accessTerms a ++ accessTerms b
  | _, .shl a b => accessTerms a ++ accessTerms b
  | _, .lshr a b => accessTerms a ++ accessTerms b
  | _, .ashr a b => accessTerms a ++ accessTerms b
  | _, .ne a b => accessTerms a ++ accessTerms b
  | _, .ule a b => accessTerms a ++ accessTerms b
  | _, .ugt a b => accessTerms a ++ accessTerms b
  | _, .uge a b => accessTerms a ++ accessTerms b
  | _, .slt a b => accessTerms a ++ accessTerms b
  | _, .sle a b => accessTerms a ++ accessTerms b
  | _, .sgt a b => accessTerms a ++ accessTerms b
  | _, .sge a b => accessTerms a ++ accessTerms b
  | _, .umulNoOverflow a b => accessTerms a ++ accessTerms b
  | _, .smulNoOverflow a b => accessTerms a ++ accessTerms b
  | _, .smulNoUnderflow a b => accessTerms a ++ accessTerms b
  | _, .boolEq a b => accessTerms a ++ accessTerms b
  | _, .boolNe a b => accessTerms a ++ accessTerms b
  | _, .concat a b => accessTerms a ++ accessTerms b
  | _, .ptrEq a b => accessTerms a ++ accessTerms b
  | _, .diff a b => accessTerms a ++ accessTerms b
  | _, .boolAnd a b => accessTerms a ++ accessTerms b
  | _, .boolOr a b => accessTerms a ++ accessTerms b
  | _, .boolImpl a b => accessTerms a ++ accessTerms b
  | _, .sext _ v => accessTerms v
  | _, .zext _ v => accessTerms v
  | _, .boolNot v => accessTerms v
  | _, .extract _ _ v => accessTerms v
  | _, .cast _ v => accessTerms v
  | _, .addr v => accessTerms v
  | _, .toInt v => accessTerms v
  | _, .toBits v => accessTerms v
  | _, .fromInt v => accessTerms v
  | _, .fromBits v => accessTerms v
  | _, .constMem v => accessTerms v
  | _, .index b xs _ _ _ => accessTerms b ++ accessTermsIdx xs
  | _, .offset xs _ _ => accessTermsIdx xs
  | _, .unitOverlap p q => ⟨_, .unitOverlap p q⟩ :: (accessTerms p ++ accessTerms q)
  | _, .select m a => ⟨_, .select m a⟩ :: (accessTerms m ++ accessTerms a)
  | _, .store m a v => ⟨_, .store m a v⟩ :: (accessTerms m ++ (accessTerms a ++ accessTerms v))
  | _, .mset m d l v =>
      ⟨_, .mset m d l v⟩ :: (accessTerms m ++ (accessTerms d ++ (accessTerms l ++ accessTerms v)))
  | _, .mcopy md ms d src l =>
      ⟨_, .mcopy md ms d src l⟩ ::
        (accessTerms md ++ (accessTerms ms ++ (accessTerms d ++ (accessTerms src ++
          accessTerms l))))
  | _, .mhavoc m hv d l =>
      ⟨_, .mhavoc m hv d l⟩ ::
        (accessTerms m ++ (accessTerms hv ++ (accessTerms d ++ accessTerms l)))
  | _, .mfill m d data => ⟨_, .mfill m d data⟩ :: (accessTerms m ++ accessTerms d)
  | _, .smap m b es => ⟨_, .smap m b es⟩ :: (accessTerms m ++ (accessTerms b ++ accessTermsEnt es))
  | _, .wselect w m a al => ⟨_, .wselect w m a al⟩ :: (accessTerms m ++ accessTerms a)
  | _, .wstore w m a v al =>
      ⟨_, .wstore w m a v al⟩ :: (accessTerms m ++ (accessTerms a ++ accessTerms v))
/-- `accessTerms` of the values of a store-map. -/
def accessTermsEnt : Entries n → List (Σ s, Term n s)
  | .nil => []
  | .cons _ v es => accessTerms v ++ accessTermsEnt es
/-- `accessTerms` of the indices of a node. -/
def accessTermsIdx : Indices n → List (Σ s, Term n s)
  | .nil => []
  | .cons x _ xs => accessTerms x ++ accessTermsIdx xs
end

mutual
/-- No access of the term lies under an ite or a Boolean short-circuit (`and`, `or`, `=>`):
such an operator has no access below it. So `Agree` of the term reaches every access. -/
def AccessesUnguarded : {s : PTy} → Term n s → Prop
  | _, .var _ _ => True
  | _, .bool _ => True
  | _, .bv _ => True
  | _, .ite c t e => accessTerms c ++ (accessTerms t ++ accessTerms e) = []
  | _, .eq a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .ult a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .add a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .sub a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .mul a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .udiv a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .sdiv a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .urem a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .srem a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .bvAnd a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .bvOr a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .bvXor a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .shl a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .lshr a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .ashr a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .ne a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .ule a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .ugt a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .uge a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .slt a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .sle a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .sgt a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .sge a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .umulNoOverflow a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .smulNoOverflow a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .smulNoUnderflow a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .boolEq a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .boolNe a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .concat a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .ptrEq a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .diff a b => AccessesUnguarded a ∧ AccessesUnguarded b
  | _, .boolAnd a b => accessTerms a ++ accessTerms b = []
  | _, .boolOr a b => accessTerms a ++ accessTerms b = []
  | _, .boolImpl a b => accessTerms a ++ accessTerms b = []
  | _, .sext _ v => AccessesUnguarded v
  | _, .zext _ v => AccessesUnguarded v
  | _, .boolNot v => AccessesUnguarded v
  | _, .extract _ _ v => AccessesUnguarded v
  | _, .cast _ v => AccessesUnguarded v
  | _, .addr v => AccessesUnguarded v
  | _, .toInt v => AccessesUnguarded v
  | _, .toBits v => AccessesUnguarded v
  | _, .fromInt v => AccessesUnguarded v
  | _, .fromBits v => AccessesUnguarded v
  | _, .constMem v => AccessesUnguarded v
  | _, .index b xs _ _ _ => AccessesUnguarded b ∧ AccessesUnguardedIdx xs
  | _, .offset xs _ _ => AccessesUnguardedIdx xs
  | _, .unitOverlap p q => AccessesUnguarded p ∧ AccessesUnguarded q
  | _, .select m a => AccessesUnguarded m ∧ AccessesUnguarded a
  | _, .store m a v => AccessesUnguarded m ∧ AccessesUnguarded a ∧ AccessesUnguarded v
  | _, .mset m d l v =>
      AccessesUnguarded m ∧ AccessesUnguarded d ∧ AccessesUnguarded l ∧ AccessesUnguarded v
  | _, .mcopy md ms d src l =>
      AccessesUnguarded md ∧ AccessesUnguarded ms ∧ AccessesUnguarded d ∧ AccessesUnguarded src ∧
      AccessesUnguarded l
  | _, .mhavoc m hv d l =>
      AccessesUnguarded m ∧ AccessesUnguarded hv ∧ AccessesUnguarded d ∧ AccessesUnguarded l
  | _, .mfill m d _ => AccessesUnguarded m ∧ AccessesUnguarded d
  | _, .smap m b es => AccessesUnguarded m ∧ AccessesUnguarded b ∧ AccessesUnguardedEnt es
  | _, .wselect _ m a _ => AccessesUnguarded m ∧ AccessesUnguarded a
  | _, .wstore _ m a v _ => AccessesUnguarded m ∧ AccessesUnguarded a ∧ AccessesUnguarded v
/-- `AccessesUnguarded` for the values of a store-map. -/
def AccessesUnguardedEnt : Entries n → Prop
  | .nil => True
  | .cons _ v es => AccessesUnguarded v ∧ AccessesUnguardedEnt es
/-- `AccessesUnguarded` for the indices of a node. -/
def AccessesUnguardedIdx : Indices n → Prop
  | .nil => True
  | .cons x _ xs => AccessesUnguarded x ∧ AccessesUnguardedIdx xs
end

/-- The condition `Agree` asks of an access itself in the flat execution `ρ` (`InObject`,
`InObjectOn` of its footprint); `True` for a term that is not an access. -/
def accessCond (B : Bases) (R : Registry n) (ρ : Environment n) : (Σ s, Term n s) → Prop
  | ⟨_, .unitOverlap p q⟩ => InObject B R ρ p ∧ InObject B R ρ q
  | ⟨_, .select _ a⟩ => InObject B R ρ a
  | ⟨_, .store _ a _⟩ => InObject B R ρ a
  | ⟨_, .mset _ d l _⟩ => InObjectOn B R ρ d (inRange (d.eval ρ).addr (l.eval ρ))
  | ⟨_, .mcopy _ _ d src l⟩ => InObjectOn B R ρ d (inRange (d.eval ρ).addr (l.eval ρ)) ∧
      InObjectOn B R ρ src (inRange (src.eval ρ).addr (l.eval ρ))
  | ⟨_, .mhavoc _ _ d l⟩ => InObjectOn B R ρ d (inRange (d.eval ρ).addr (l.eval ρ))
  | ⟨_, .mfill _ d data⟩ => InObjectOn B R ρ d (spanFp (d.eval ρ).addr data.length)
  | ⟨_, .smap _ b es⟩ => InObjectOn B R ρ b (entFp es (b.eval ρ).addr)
  | ⟨_, .wselect w _ a _⟩ => InObjectOn B R ρ a (spanFp (a.eval ρ).addr w.bytes)
  | ⟨_, .wstore w _ a _ _⟩ => InObjectOn B R ρ a (spanFp (a.eval ρ).addr w.bytes)
  | _ => True

mutual
/-- A term agrees where all its accessTerms satisfy their own conditions. -/
theorem agree_of_accessCond (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ {s : PTy} (t : Term n s), (∀ x ∈ accessTerms t, accessCond B R ρ x) → Agree B R ρ t
  | _, .var _ _, _ => trivial
  | _, .bool _, _ => trivial
  | _, .bv _, _ => trivial
  | _, .ite c t e, h => by
      have i0 := agree_of_accessCond B R ρ c (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ t (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agree_of_accessCond B R ρ e (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, by split <;> assumption⟩
  | _, .eq a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .ult a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .add a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .sub a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .mul a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .udiv a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .sdiv a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .urem a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .srem a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .bvAnd a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .bvOr a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .bvXor a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .shl a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .lshr a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .ashr a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .ne a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .ule a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .ugt a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .uge a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .slt a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .sle a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .sgt a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .sge a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .umulNoOverflow a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .smulNoOverflow a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .smulNoUnderflow a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .boolEq a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .boolNe a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .concat a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .ptrEq a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .diff a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .boolAnd a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact Or.inl ⟨i0, i1⟩
  | _, .boolOr a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact Or.inl ⟨i0, i1⟩
  | _, .boolImpl a b, h => by
      have i0 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact Or.inl ⟨i0, i1⟩
  | _, .sext _ v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .zext _ v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .boolNot v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .extract _ _ v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .cast _ v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .addr v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .toInt v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .toBits v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .fromInt v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .fromBits v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .constMem v, h => by
      have i0 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .index b xs _ _ _, h => by
      have i0 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agreeIdx_of_accessCond B R ρ xs (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact ⟨i0, i1⟩
  | _, .offset xs _ _, h => by
      have i0 := agreeIdx_of_accessCond B R ρ xs (fun x hx => h x (by simp [accessTerms, hx]))
      simp only [Agree]
      exact i0
  | _, .unitOverlap p q, h => by
      have i0 := agree_of_accessCond B R ρ p (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ q (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .unitOverlap p q⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, hc⟩
  | _, .select m a, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .select m a⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, hc⟩
  | _, .store m a v, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .store m a v⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, i2, hc⟩
  | _, .mset m d l v, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ d (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agree_of_accessCond B R ρ l (fun x hx => h x (by simp [accessTerms, hx]))
      have i3 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .mset m d l v⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, i2, i3, hc⟩
  | _, .mcopy md ms d src l, h => by
      have i0 := agree_of_accessCond B R ρ md (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ ms (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agree_of_accessCond B R ρ d (fun x hx => h x (by simp [accessTerms, hx]))
      have i3 := agree_of_accessCond B R ρ src (fun x hx => h x (by simp [accessTerms, hx]))
      have i4 := agree_of_accessCond B R ρ l (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .mcopy md ms d src l⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, i2, i3, i4, hc⟩
  | _, .mhavoc m hv d l, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ hv (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agree_of_accessCond B R ρ d (fun x hx => h x (by simp [accessTerms, hx]))
      have i3 := agree_of_accessCond B R ρ l (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .mhavoc m hv d l⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, i2, i3, hc⟩
  | _, .mfill m d data, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ d (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .mfill m d data⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, hc⟩
  | _, .smap m b es, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ b (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agreeEnt_of_accessCond B R ρ es (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .smap m b es⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, i2, hc⟩
  | _, .wselect w m a al, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .wselect w m a al⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, hc⟩
  | _, .wstore w m a v al, h => by
      have i0 := agree_of_accessCond B R ρ m (fun x hx => h x (by simp [accessTerms, hx]))
      have i1 := agree_of_accessCond B R ρ a (fun x hx => h x (by simp [accessTerms, hx]))
      have i2 := agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTerms, hx]))
      have hc := h ⟨_, .wstore w m a v al⟩ List.mem_cons_self
      simp only [accessCond] at hc
      simp only [Agree]
      exact ⟨i0, i1, i2, hc⟩
theorem agreeEnt_of_accessCond (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ (es : Entries n), (∀ x ∈ accessTermsEnt es, accessCond B R ρ x) → AgreeEnt B R ρ es
  | .nil, _ => trivial
  | .cons _ v es, h =>
      ⟨agree_of_accessCond B R ρ v (fun x hx => h x (by simp [accessTermsEnt, hx])),
        agreeEnt_of_accessCond B R ρ es (fun x hx => h x (by simp [accessTermsEnt, hx]))⟩
theorem agreeIdx_of_accessCond (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ (xs : Indices n), (∀ x ∈ accessTermsIdx xs, accessCond B R ρ x) → AgreeIdx B R ρ xs
  | .nil, _ => trivial
  | .cons x _ xs, h =>
      ⟨agree_of_accessCond B R ρ x (fun y hy => h y (by simp [accessTermsIdx, hy])),
        agreeIdx_of_accessCond B R ρ xs (fun y hy => h y (by simp [accessTermsIdx, hy]))⟩
end

mutual
/-- Where a term with unguarded accessTerms agrees, every access of it satisfies its own
condition. -/
theorem accessCond_of_agree (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ {s : PTy} (t : Term n s), AccessesUnguarded t → Agree B R ρ t →
      ∀ x ∈ accessTerms t, accessCond B R ρ x
  | _, .var _ _, _, _, x, hx => by simp [accessTerms] at hx
  | _, .bool _, _, _, x, hx => by simp [accessTerms] at hx
  | _, .bv _, _, _, x, hx => by simp [accessTerms] at hx
  | _, .ite c t e, hu, _, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [accessTerms] at hx
      rw [hu] at hx
      simp at hx
  | _, .eq a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .ult a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .add a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .sub a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .mul a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .udiv a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .sdiv a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .urem a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .srem a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .bvAnd a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .bvOr a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .bvXor a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .shl a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .lshr a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .ashr a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .ne a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .ule a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .ugt a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .uge a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .slt a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .sle a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .sgt a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .sge a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .umulNoOverflow a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .smulNoOverflow a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .smulNoUnderflow a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .boolEq a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .boolNe a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .concat a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .ptrEq a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .diff a b, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ a u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
  | _, .boolAnd a b, hu, _, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [accessTerms] at hx
      rw [hu] at hx
      simp at hx
  | _, .boolOr a b, hu, _, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [accessTerms] at hx
      rw [hu] at hx
      simp at hx
  | _, .boolImpl a b, hu, _, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [accessTerms] at hx
      rw [hu] at hx
      simp at hx
  | _, .sext _ v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .zext _ v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .boolNot v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .extract _ _ v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .cast _ v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .addr v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .toInt v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .toBits v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .fromInt v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .fromBits v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .constMem v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agree B R ρ v u0 a0 x hx
  | _, .index b xs _ _ _, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1⟩ := ha
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ b u0 a0 x hx
      · exact accessCond_of_agreeIdx B R ρ xs u1 a1 x hx
  | _, .offset xs _ _, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms] at hx
      have u0 := hu
      have a0 := ha
      rcases hx with hx
      · exact accessCond_of_agreeIdx B R ρ xs u0 a0 x hx
  | _, .unitOverlap p q, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1, ac⟩ := ha
      rcases hx with rfl | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ p u0 a0 x hx
      · exact accessCond_of_agree B R ρ q u1 a1 x hx
  | _, .select m a, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1, ac⟩ := ha
      rcases hx with rfl | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ a u1 a1 x hx
  | _, .store m a v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1, u2⟩ := hu
      obtain ⟨a0, a1, a2, ac⟩ := ha
      rcases hx with rfl | hx | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ a u1 a1 x hx
      · exact accessCond_of_agree B R ρ v u2 a2 x hx
  | _, .mset m d l v, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1, u2, u3⟩ := hu
      obtain ⟨a0, a1, a2, a3, ac⟩ := ha
      rcases hx with rfl | hx | hx | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ d u1 a1 x hx
      · exact accessCond_of_agree B R ρ l u2 a2 x hx
      · exact accessCond_of_agree B R ρ v u3 a3 x hx
  | _, .mcopy md ms d src l, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1, u2, u3, u4⟩ := hu
      obtain ⟨a0, a1, a2, a3, a4, ac⟩ := ha
      rcases hx with rfl | hx | hx | hx | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ md u0 a0 x hx
      · exact accessCond_of_agree B R ρ ms u1 a1 x hx
      · exact accessCond_of_agree B R ρ d u2 a2 x hx
      · exact accessCond_of_agree B R ρ src u3 a3 x hx
      · exact accessCond_of_agree B R ρ l u4 a4 x hx
  | _, .mhavoc m hv d l, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1, u2, u3⟩ := hu
      obtain ⟨a0, a1, a2, a3, ac⟩ := ha
      rcases hx with rfl | hx | hx | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ hv u1 a1 x hx
      · exact accessCond_of_agree B R ρ d u2 a2 x hx
      · exact accessCond_of_agree B R ρ l u3 a3 x hx
  | _, .mfill m d data, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1, ac⟩ := ha
      rcases hx with rfl | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ d u1 a1 x hx
  | _, .smap m b es, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1, u2⟩ := hu
      obtain ⟨a0, a1, a2, ac⟩ := ha
      rcases hx with rfl | hx | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ b u1 a1 x hx
      · exact accessCond_of_agreeEnt B R ρ es u2 a2 x hx
  | _, .wselect w m a al, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1⟩ := hu
      obtain ⟨a0, a1, ac⟩ := ha
      rcases hx with rfl | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ a u1 a1 x hx
  | _, .wstore w m a v al, hu, ha, x, hx => by
      simp only [AccessesUnguarded] at hu
      simp only [Agree] at ha
      simp only [accessTerms, List.mem_cons, List.mem_append] at hx
      obtain ⟨u0, u1, u2⟩ := hu
      obtain ⟨a0, a1, a2, ac⟩ := ha
      rcases hx with rfl | hx | hx | hx
      · simp only [accessCond]; exact ac
      · exact accessCond_of_agree B R ρ m u0 a0 x hx
      · exact accessCond_of_agree B R ρ a u1 a1 x hx
      · exact accessCond_of_agree B R ρ v u2 a2 x hx
theorem accessCond_of_agreeEnt (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ (es : Entries n), AccessesUnguardedEnt es → AgreeEnt B R ρ es →
      ∀ x ∈ accessTermsEnt es, accessCond B R ρ x
  | .nil, _, _, x, hx => by simp [accessTermsEnt] at hx
  | .cons _ v es, hu, ha, x, hx => by
      simp only [accessTermsEnt, List.mem_append] at hx
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ v hu.1 ha.1 x hx
      · exact accessCond_of_agreeEnt B R ρ es hu.2 ha.2 x hx
theorem accessCond_of_agreeIdx (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ (xs : Indices n), AccessesUnguardedIdx xs → AgreeIdx B R ρ xs →
      ∀ x ∈ accessTermsIdx xs, accessCond B R ρ x
  | .nil, _, _, x, hx => by simp [accessTermsIdx] at hx
  | .cons y _ xs, hu, ha, x, hx => by
      simp only [accessTermsIdx, List.mem_append] at hx
      rcases hx with hx | hx
      · exact accessCond_of_agree B R ρ y hu.1 ha.1 x hx
      · exact accessCond_of_agreeIdx B R ρ xs hu.2 ha.2 x hx
end

/-- **`Agree` transfers along access inclusion.** If `e`'s accesses are
unguarded and every access subterm of `t` is one of `e`, then wherever `e`
agrees, `t` agrees. -/
theorem agree_of_access_sub (B : Bases) (R : Registry n) (ρ : Environment n) {s : PTy}
    {t e : Term n s} (hu : AccessesUnguarded e) (hsub : ∀ x ∈ accessTerms t, x ∈ accessTerms e)
    (he : Agree B R ρ e) : Agree B R ρ t :=
  agree_of_accessCond B R ρ t fun x hx => accessCond_of_agree B R ρ e hu he x (hsub x hx)

end SeaM.Pointer.Object
