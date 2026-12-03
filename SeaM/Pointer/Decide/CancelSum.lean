-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Matchers

/-! # `cancelDiff` on bvadds (the other entry of the OFFSET cancellation)

C++ `cancelDiff(a0, b0)` (sea-mlir cfe9cc3, `SeaMRules.hh:3926-3954`) strips
the observation markers of both sides (`stripObservation`, `ExprOpPtr.hh:284-289`)
and fires when one side is a node *or a bvadd* (`:3930-3932`).
`SeaM.Pointer.cancelDiff` models the node entry on two pointers. A bvadd
reaches `cancelDiff` as a bit-vector address: an observed pointer plus an
integer (`addr(p) + k`, `to_int(p) + x * 4`), and, in the C++, the flat form of
a node (`flat`, `:638-650`), a bvadd with the base pointer as a kid. `Term`
has no pointer-valued bvadd; the flat form is the bit-vector sum over the
observed base (`.add (.addr b) ..`), which `deciderSummands` reads the same way
(an observation marker is read through at every level, `:3740`).

`cancelDiffAny` takes two terms of any sorts (read by `addrOf`), with the
C++ guard on the stripped terms; `cancelDiffAny_sound` is the same exactness
as `cancelDiff_sound`. The C++ width `w` is the last numeral's or node's
(`:3737-3753`), else the width of `a`; on address terms (pointers and `n`-bit
vectors, all `Term` can mix) it is `n`. A bvadd of another width is not an
address and fails the guard here. -/
namespace SeaM.Pointer

/-- The C++ entry test on a stripped term (`SeaMRules.hh:3930-3932`): a node or
a bvadd (of the address width), under any observation markers. -/
def addOrNode {n : Nat} : {s : PTy} → Nat → Term n s → Bool
  | _, f + 1, .addr p => addOrNode f p
  | _, f + 1, .toInt p => addOrNode f p
  | _, f + 1, .toBits p => addOrNode f p
  | _, _, .add (bits := bits) _ _ => bits == n
  | _, _, .index .. => true
  | _, _, _ => false

/-- C++ `cancelDiff` (`SeaMRules.hh:3926-3954`) on any two address terms. -/
def cancelDiffAny {n : Nat} (beq : Atom n → Atom n → Bool)
    (ac : Term n (.bv n) → Term n (.bv n)) (fuel : Nat) {s t : PTy}
    (a : Term n s) (b : Term n t) : Option Int :=
  let A := summands ac fuel a
  let B := summands ac fuel b
  if (addOrNode fuel a || addOrNode fuel b) ∧ someNil (matchAll beq A.1 B.1) ∧
      A.1.length + (if A.2 = B.2 ∧ A.2 ≠ 0 then 1 else 0) ≠ 0 then
    some ((A.2 - B.2) % 2 ^ n)
  else none

/-- **`cancelDiff` on bvadds is exact**: `a - b` is the numeral it returns. -/
theorem cancelDiffAny_sound {n : Nat} {beq : Atom n → Atom n → Bool}
    {ac : Term n (.bv n) → Term n (.bv n)} (hb : AtomEq beq) (hac : ValuePreserving ac)
    {fuel : Nat} {s t : PTy} {a : Term n s} {b : Term n t} {d : Int}
    (h : cancelDiffAny beq ac fuel a b = some d) (ρ : Environment n) :
    addrOf s (a.eval ρ) - addrOf t (b.eval ρ) = BitVec.ofInt n d := by
  have ha := (summands_sound hac ρ fuel).1 s a
  have hb' := (summands_sound hac ρ fuel).1 t b
  unfold cancelDiffAny at h
  dsimp only at h
  obtain ⟨hc, rfl⟩ := some_of_ite h
  have hs := matchAll_sum hb ρ _ _ _ (eq_of_someNil hc.2.1)
  rw [ha, hb', hs, ofInt_emod_pow2]
  generalize atomSum ρ (summands ac fuel a).fst = X
  generalize (summands ac fuel a).snd = ca
  generalize (summands ac fuel b).snd = cb
  have h0 : X + atomSum ρ [] = X := by
    simp only [atomSum]; exact BitVec.add_zero X
  rw [h0, address_add_sub_cancel, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.sub_eq_add_neg]

/-- The node entry is a case of the general one: `cancelDiff` on two pointers. -/
theorem cancelDiff_eq_any {n : Nat} (beq : Atom n → Atom n → Bool)
    (ac : Term n (.bv n) → Term n (.bv n)) (fuel : Nat) (a b : Term n .ptr) {d : Int}
    (h : cancelDiff beq ac fuel a b = some d) : cancelDiffAny beq ac fuel a b = some d := by
  unfold cancelDiff at h
  unfold cancelDiffAny
  dsimp only at h ⊢
  obtain ⟨⟨hn, hm, hl⟩, rfl⟩ := some_of_ite h
  have hn' : (addOrNode fuel a || addOrNode fuel b) = true := by
    simp only [Bool.or_eq_true] at hn ⊢
    rcases hn with hn | hn
    · left; cases a <;> simp_all [Term.isNode, addOrNode]
    · right; cases b <;> simp_all [Term.isNode, addOrNode]
  rw [ite_eq_left ⟨hn', hm, hl⟩]

/-- **`cmp.cancel` on a compare of two address terms** (`decidePairUncached`,
`SeaMRules.hh:3559-3563`): the difference is 0 (equal) or a nonzero numeral
(different). -/
theorem cancelDiffAny_eq_iff {n : Nat} {beq : Atom n → Atom n → Bool}
    {ac : Term n (.bv n) → Term n (.bv n)} (hb : AtomEq beq) (hac : ValuePreserving ac)
    {fuel : Nat} {s t : PTy} {a : Term n s} {b : Term n t} {d : Int}
    (h : cancelDiffAny beq ac fuel a b = some d) (ρ : Environment n) :
    addrOf s (a.eval ρ) = addrOf t (b.eval ρ) ↔ d = 0 := by
  have hd := cancelDiffAny_sound hb hac h ρ
  have hr : 0 ≤ d ∧ d < 2 ^ n := by
    unfold cancelDiffAny at h
    dsimp only at h
    obtain ⟨_, rfl⟩ := some_of_ite h
    have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  constructor
  · intro he
    rw [he, BitVec.sub_self] at hd
    have h0 := congrArg BitVec.toNat hd
    simp only [BitVec.toNat_ofInt, BitVec.toNat_zero] at h0
    have h2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
    rw [h2, Int.emod_eq_of_lt hr.1 hr.2] at h0
    omega
  · intro h0
    subst h0
    have h0 : addrOf s (a.eval ρ) - addrOf t (b.eval ρ) = 0 := by simpa using hd
    have := congrArg (· + addrOf t (b.eval ρ)) h0
    simpa [BitVec.sub_add_cancel] using this
end SeaM.Pointer
