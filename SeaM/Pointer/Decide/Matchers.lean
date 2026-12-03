-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.RangeIn

/-! # The exact matchers of `offsetDiff` (`mem.in-exact`)

C++ `Rules::offsetDiff` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:5709-5752`)
gives the numeral `k = (j - d) mod 2^w` by three matchers before the layout and
ARM fallbacks:

* `sameAddr` (`:676-702`): equal terms, or equal canonical / erased forms; `k = 0`;
* `ptrNumerals` (`:3715-3723`): both addresses are numerals under markers;
  `k = modPow2Sub(vj, vd, w)`;
* `cancelDiff` (`:3926-3954`, summands by `deciderSummands`, `:3730-3760`):
  the non-numeral summands of `j` and `d` are one multiset; `k = modPow2Sub(cj, cd, w)`.

This file models `ptrNumerals`, `deciderSummands` and `cancelDiff` as executable
functions over `Term`, with the C++ integer arithmetic: a numeral is read
unsigned (`numVal`), a node's `c` and `K` are the stored integers, the sums are
unbounded integers (mpz) reduced mod `2^n` once at the end. Two inputs are
abstract, with the property the soundness proof uses:

* `beq`, the C++ test `Expr == Expr` (hash-consed: one node, one value): equal
  atoms have equal values (`AtomEq`);
* `ac`, the bit-vector normalizer `bvnorm::Rules::ac` the C++ applies to each
  `x * s` (`indexSummand`, `:616-622`): it preserves values (`ValuePreserving`).

`sameAddr` is an oracle here with the property "same answer implies equal
addresses" (`SameSound`); `SeaM.Pointer.Decide.Canon` models it (`canon`,
`canonNode`, the erased compare) and proves `SameSound` (`sameAddr_sound`).

The `Nat` fuel bounds the depth of the summand walk (the C++ recurses until the
term ends); a walk out of fuel takes the rest as one atom, which is sound. -/
namespace SeaM.Pointer

/-- The address of a value of an address sort (a pointer, an n-bit term). The
other sorts never occur as summands of an address; they are read as 0. -/
def addrOf {n : Nat} : (s : PTy) → s.Value n → Address n
  | .ptr, p => p.addr
  | .bv _, v => v.setWidth n
  | .bool, _ => 0
  | .memory, _ => 0

/-- A summand that is not a numeral (C++: any Expr). -/
structure Atom (n : Nat) where
  s : PTy
  t : Term n s

/-- The address an atom contributes to a sum. -/
def Atom.val {n : Nat} (ρ : Environment n) (a : Atom n) : Address n :=
  addrOf a.s (a.t.eval ρ)

/-- `beq` is sound for values: the C++ compares atoms as hash-consed terms. -/
def AtomEq {n : Nat} (beq : Atom n → Atom n → Bool) : Prop :=
  ∀ a b, beq a b = true → ∀ ρ, a.val ρ = b.val ρ

/-- The normalizer preserves values (`bv.ac`'s own obligation). -/
def ValuePreserving {n : Nat} (ac : Term n (.bv n) → Term n (.bv n)) : Prop :=
  ∀ t ρ, (ac t).eval ρ = t.eval ρ

/-- The sum of the atoms' values. -/
def atomSum {n : Nat} (ρ : Environment n) : List (Atom n) → Address n
  | [] => 0
  | a :: as => a.val ρ + atomSum ρ as

theorem atomSum_append {n : Nat} (ρ : Environment n) (l r : List (Atom n)) :
    atomSum ρ (l ++ r) = atomSum ρ l + atomSum ρ r := by
  induction l with
  | nil => simp [atomSum]
  | cons a l ih => simp only [List.cons_append, atomSum, ih, BitVec.add_assoc]

/-! ## `deciderSummands` -/

mutual
/-- `deciderSummands` (any sort, as `Term.eval`): a numeral adds its unsigned
value (`numVal`); a bvadd of address width its arguments; an observation
marker its pointer; a node its base's summands, one `ac(x * num(s, n))` per
index (`indexSummand`) and `c + K` (the stored integers); any other term is an
atom. -/
def summands {n : Nat} (ac : Term n (.bv n) → Term n (.bv n)) :
    {s : PTy} → Nat → Term n s → List (Atom n) × Int
  | _, _, .bv v => ([], (v.toNat : Int))
  | _, f + 1, .add (bits := bits) a b =>
      if bits = n then
        let s := summands ac f a
        let t := summands ac f b
        (s.1 ++ t.1, s.2 + t.2)
      else ([⟨_, .add a b⟩], 0)
  | _, f + 1, .addr p => summands ac f p
  | _, f + 1, .toInt p => summands ac f p
  | _, f + 1, .toBits p => summands ac f p
  | _, f + 1, .index b xs c k _ =>
      let s := summands ac f b
      let t := idxSummands ac f xs
      (s.1 ++ t.1, s.2 + t.2 + c + k)
  | _, _, t => ([⟨_, t⟩], 0)
/-- The index summands: `indexSummand(x, s, n)` is `ac(x * num(s, n))`, read on. -/
def idxSummands {n : Nat} (ac : Term n (.bv n) → Term n (.bv n)) :
    Nat → Indices n → List (Atom n) × Int
  | _, .nil => ([], 0)
  | 0, xs => ([⟨_, Term.offset xs 0 0⟩], 0)
  | f + 1, .cons x s xs =>
      let s' := summands ac f (ac (.mul x (.bv (BitVec.ofInt n s))))
      let t := idxSummands ac f xs
      (s'.1 ++ t.1, s'.2 + t.2)
end

private theorem ofInt_natCast_toNat {n bits : Nat} (v : BitVec bits) :
    BitVec.ofInt n (v.toNat : Int) = v.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

/-- The walk is value-correct: an address is the sum of its atoms plus the
integer numeral part, mod `2^n`. -/
theorem summands_sound {n : Nat} {ac : Term n (.bv n) → Term n (.bv n)}
    (hac : ValuePreserving ac) (ρ : Environment n) : ∀ f : Nat,
    (∀ (s : PTy) (t : Term n s), addrOf s (t.eval ρ) =
      atomSum ρ (summands ac f t).1 + BitVec.ofInt n (summands ac f t).2) ∧
    (∀ xs : Indices n, xs.eval ρ =
      atomSum ρ (idxSummands ac f xs).1 + BitVec.ofInt n (idxSummands ac f xs).2) := by
  intro f
  induction f with
  | zero =>
    refine ⟨fun s t => ?_, fun xs => ?_⟩
    · unfold summands
      split <;> simp_all [atomSum, Atom.val, addrOf, Term.eval]
    · unfold idxSummands
      split
      · simp [atomSum, Indices.eval]
      · simp [atomSum, Atom.val, Term.eval, addrOf]
      · omega
  | succ f ih =>
    obtain ⟨ht, hi⟩ := ih
    refine ⟨fun s t => ?_, fun xs => ?_⟩
    · unfold summands
      split
      · simp [atomSum, addrOf, Term.eval]
      · rename_i bits a b hf
        obtain rfl := Nat.succ.inj hf
        split
        · rename_i h
          subst h
          have ha := ht _ a
          have hb := ht _ b
          simp only [addrOf, BitVec.setWidth_eq] at ha hb
          simp only [Term.eval, addrOf, BitVec.setWidth_eq, ha, hb, atomSum_append,
            BitVec.ofInt_add]
          ac_rfl
        · simp [atomSum, Atom.val]
      · rename_i p hf; obtain rfl := Nat.succ.inj hf; have := ht _ p; simpa [Term.eval, addrOf] using this
      · rename_i p hf; obtain rfl := Nat.succ.inj hf; have := ht _ p; simpa [Term.eval, addrOf] using this
      · rename_i p hf; obtain rfl := Nat.succ.inj hf; have := ht _ p; simpa [Term.eval, addrOf] using this
      · rename_i b xs c k fl hf
        obtain rfl := Nat.succ.inj hf
        have hb := ht _ b
        simp only [addrOf] at hb
        simp only [Term.eval, addrOf, Value.addr_add, hb, hi xs, atomSum_append,
          BitVec.ofInt_add]
        ac_rfl
      · simp [atomSum, Atom.val]
    · unfold idxSummands
      split
      · simp [atomSum, Indices.eval]
      · omega
      · rename_i x s xs hf
        obtain rfl := Nat.succ.inj hf
        have hm := ht _ (ac (.mul x (.bv (BitVec.ofInt n s))))
        simp only [addrOf, BitVec.setWidth_eq] at hm
        simp only [Indices.eval, hi xs, atomSum_append, BitVec.ofInt_add]
        rw [show x.eval ρ * BitVec.ofInt n s = (Term.mul x (.bv (BitVec.ofInt n s))).eval ρ
          from rfl, ← hac _ ρ, hm]
        ac_rfl

/-! ## `cancelDiff` -/

/-- `std::find` + `erase`: the first element of `l` equal to `a`, removed. -/
def eraseFirst {α : Type} (beq : α → α → Bool) (a : α) : List α → Option (List α)
  | [] => none
  | b :: l => if beq a b then some l else (eraseFirst beq a l).map (b :: ·)

/-- The C++ loop over `sa`: each summand of `a` must be found in (and is erased
from) `sb`; the rest of `sb`. -/
def matchAll {α : Type} (beq : α → α → Bool) : List α → List α → Option (List α)
  | [], sb => some sb
  | a :: sa, sb => (eraseFirst beq a sb).bind (matchAll beq sa)

theorem eraseFirst_sum {n : Nat} {beq : Atom n → Atom n → Bool} (hb : AtomEq beq)
    (ρ : Environment n) (a : Atom n) :
    ∀ (l l' : List (Atom n)), eraseFirst beq a l = some l' →
      atomSum ρ l = a.val ρ + atomSum ρ l'
  | [], l', h => by simp [eraseFirst] at h
  | b :: l, l', h => by
    unfold eraseFirst at h
    split at h
    · rename_i hab
      cases h
      simp [atomSum, hb a b hab ρ]
    · cases he : eraseFirst beq a l with
      | none => simp [he] at h
      | some l'' =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [atomSum, eraseFirst_sum hb ρ a l l'' he]
        ac_rfl

theorem matchAll_sum {n : Nat} {beq : Atom n → Atom n → Bool} (hb : AtomEq beq)
    (ρ : Environment n) :
    ∀ (sa sb rest : List (Atom n)), matchAll beq sa sb = some rest →
      atomSum ρ sb = atomSum ρ sa + atomSum ρ rest
  | [], sb, rest, h => by simp [matchAll] at h; subst h; simp [atomSum]
  | a :: sa, sb, rest, h => by
    simp only [matchAll] at h
    cases he : eraseFirst beq a sb with
    | none => simp [he] at h
    | some sb' =>
      simp only [he, Option.bind_some] at h
      rw [eraseFirst_sum hb ρ a sb sb' he, matchAll_sum hb ρ sa sb' rest h]
      simp only [atomSum]
      ac_rfl

/-- `some []`: every summand matched, none left. -/
def someNil {α : Type} : Option (List α) → Bool
  | some [] => true
  | _ => false

theorem eq_of_someNil {α : Type} {o : Option (List α)} (h : someNil o = true) :
    o = some [] := by
  unfold someNil at h; split at h <;> simp_all

theorem ofInt_emod_pow2 {n : Nat} (x : Int) :
    BitVec.ofInt n (x % 2 ^ n) = BitVec.ofInt n x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have h2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  rw [h2, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem some_of_ite {α : Type} {p : Prop} [Decidable p] {x d : α}
    (h : (if p then some x else none) = some d) : p ∧ x = d := by
  by_cases hp : p <;> simp_all

/-- A PTR_INDEX node (C++ `op::ptr::isPtrIndex`). -/
def Term.isNode {n : Nat} : Term n .ptr → Bool
  | .index .. => true
  | _ => false

/-- C++ `cancelDiff` (`SeaMRules.hh:3926-3954`) on two pointers: one of them a
node (the C++ also takes a bvadd; a pointer of `Term` is never one), the
summands of `a` all found in those of `b` and none of `b` left, something
cancelled (a common summand, or equal nonzero numerals); then
`d = modPow2Sub(ca, cb, w)`. -/
def cancelDiff {n : Nat} (beq : Atom n → Atom n → Bool)
    (ac : Term n (.bv n) → Term n (.bv n)) (fuel : Nat) (a b : Term n .ptr) : Option Int :=
  let A := summands ac fuel a
  let B := summands ac fuel b
  if (a.isNode || b.isNode) ∧ someNil (matchAll beq A.1 B.1) ∧
      A.1.length + (if A.2 = B.2 ∧ A.2 ≠ 0 then 1 else 0) ≠ 0 then
    some ((A.2 - B.2) % 2 ^ n)
  else none

/-- `cancelDiff` is exact: `a - b` is the numeral it returns. -/
theorem cancelDiff_sound {n : Nat} {beq : Atom n → Atom n → Bool}
    {ac : Term n (.bv n) → Term n (.bv n)} (hb : AtomEq beq) (hac : ValuePreserving ac)
    {fuel : Nat} {a b : Term n .ptr} {d : Int} (h : cancelDiff beq ac fuel a b = some d)
    (ρ : Environment n) :
    (a.eval ρ).addr - (b.eval ρ).addr = BitVec.ofInt n d := by
  have ha := (summands_sound hac ρ fuel).1 .ptr a
  have hb' := (summands_sound hac ρ fuel).1 .ptr b
  simp only [addrOf] at ha hb'
  unfold cancelDiff at h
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

/-! ## `ptrNumerals` -/

/-- C++ `ptrNumerals`' `strip` (`SeaMRules.hh:3715-3723`): markers (`ADDR`,
`to_int`, `to_bits`, `from_int`, `from_bits`) are read through; a numeral
gives its unsigned value (`numVal`). Fuel bounds the marker chain. -/
def numeralOf {n : Nat} : {s : PTy} → Nat → Term n s → Option Nat
  | _, _, .bv v => some v.toNat
  | _, f + 1, .addr p => numeralOf f p
  | _, f + 1, .toInt p => numeralOf f p
  | _, f + 1, .toBits p => numeralOf f p
  | _, f + 1, .fromInt v => numeralOf f v
  | _, f + 1, .fromBits v => numeralOf f v
  | _, _, _ => none

private theorem numeral_addrOf {n bits : Nat} (ρ : Environment n) (w : BitVec bits) :
    addrOf (.bv bits) ((Term.bv w : Term n (.bv bits)).eval ρ) = BitVec.ofNat n w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [addrOf, Term.eval, BitVec.toNat_setWidth]

theorem numeralOf_sound {n : Nat} (ρ : Environment n) (f : Nat) : ∀ {s : PTy}
    (t : Term n s) {v : Nat}, numeralOf f t = some v → addrOf s (t.eval ρ) = BitVec.ofNat n v := by
  induction f with
  | zero =>
    intro s t v h
    unfold numeralOf at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact numeral_addrOf ρ _
    all_goals first | (simp at h) | omega
  | succ f ih =>
    intro s t v h
    unfold numeralOf at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact numeral_addrOf ρ _
    all_goals first
      | (simp at h)
      | (rename_i p hf
         obtain rfl := Nat.succ.inj hf
         have := ih p h
         simp only [addrOf, BitVec.setWidth_eq] at this
         simp [addrOf, Term.eval, this, addr_fromRaw])

/-! ## `offsetDiff`, the exact part -/

/-- `sameAddr` is sound: equal answers are equal addresses (canon and the
erased forms preserve values; proved for the model in `SeaM.Pointer.sameAddr_sound`). -/
def SameSound {n : Nat} (same : Term n .ptr → Term n .ptr → Bool) : Prop :=
  ∀ a b, same a b = true → ∀ ρ, (a.eval ρ).addr = (b.eval ρ).addr

/-- `offsetDiff` up to `mem.in-exact` (`SeaMRules.hh:5712-5733`): `sameAddr`
gives 0, `ptrNumerals` `modPow2Sub(vj, vd, w)`, `cancelDiff` its numeral. -/
def offsetDiffExact {n : Nat} (same : Term n .ptr → Term n .ptr → Bool)
    (beq : Atom n → Atom n → Bool) (ac : Term n (.bv n) → Term n (.bv n)) (fuel : Nat)
    (j d : Term n .ptr) : Option Int :=
  if same j d then some 0 else
  match numeralOf fuel j, numeralOf fuel d with
  | some vj, some vd => some (((vj : Int) - vd) % 2 ^ n)
  | _, _ => cancelDiff beq ac fuel j d

/-- **`mem.in-exact`: the matchers establish `j - d = ofInt k`.** -/
theorem offsetDiffExact_sound {n : Nat} {same : Term n .ptr → Term n .ptr → Bool}
    {beq : Atom n → Atom n → Bool} {ac : Term n (.bv n) → Term n (.bv n)}
    (hs : SameSound same) (hb : AtomEq beq) (hac : ValuePreserving ac) {fuel : Nat}
    {j d : Term n .ptr} {k : Int} (h : offsetDiffExact same beq ac fuel j d = some k)
    (ρ : Environment n) :
    (j.eval ρ).addr - (d.eval ρ).addr = BitVec.ofInt n k := by
  unfold offsetDiffExact at h
  split at h
  · rename_i hjd
    simp only [Option.some.injEq] at h
    subst h
    rw [hs j d hjd ρ, BitVec.sub_self]
    rfl
  · split at h
    · rename_i vj vd hj hd
      simp only [Option.some.injEq] at h
      subst h
      have ej := numeralOf_sound ρ fuel j hj
      have ed := numeralOf_sound ρ fuel d hd
      simp only [addrOf] at ej ed
      rw [ej, ed, ofInt_emod_pow2, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.sub_eq_add_neg, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
    · exact cancelDiff_sound hb hac h ρ

/-- C++ `lenRange`'s numeral case (`SeaMRules.hh:5642-5647`): `n` is a numeral,
`nlo = nhi = numVal(n)`, its value. -/
theorem lenRange_numeral {n : Nat} (ρ : Environment n) (w : BitVec n) :
    (w.toNat : Int) ≤ (((Term.bv w : Term n (.bv n)).eval ρ).toNat : Int) ∧
      (((Term.bv w : Term n (.bv n)).eval ρ).toNat : Int) ≤ w.toNat := by
  simp [Term.eval]

/-! ## `decideInPair` on an exact difference -/

/-- **`mem.in-exact`, In** (`decideInPair`, `SeaMRules.hh:5836-5848`): the
matchers give `k`; `[nlo, nhi]` bounds the length (a numeral, or ARM's
absolute entry); `circular(k, k + span - 1, nlo, nhi, w) = 1`. Then every byte
`t < span` of the read is in the range `[d, d + len)`. No premise. -/
theorem decideIn_exact_in {n : Nat} {same : Term n .ptr → Term n .ptr → Bool}
    {beq : Atom n → Atom n → Bool} {ac : Term n (.bv n) → Term n (.bv n)}
    (hs : SameSound same) (hb : AtomEq beq) (hac : ValuePreserving ac) {fuel : Nat}
    {j d : Term n .ptr} {len : Term n (.bv n)} {k nlo nhi : Int} {span : Nat}
    (h : offsetDiffExact same beq ac fuel j d = some k)
    (hc : circular k (k + (span - 1 : Nat)) nlo nhi n = 1) (ρ : Environment n)
    (hlen : nlo ≤ ((len.eval ρ).toNat : Int) ∧ ((len.eval ρ).toNat : Int) ≤ nhi)
    (t : Nat) (ht : t < span) :
    inRange (d.eval ρ).addr (len.eval ρ) ((j.eval ρ).addr + BitVec.ofNat n t) := by
  have hd := offsetDiffExact_sound hs hb hac h ρ
  obtain ⟨he, h1, h2⟩ := span_byte_diff (d.eval ρ).addr (j.eval ρ).addr t span ht hd
    ⟨Int.le_refl k, Int.le_refl k⟩
  exact circular_in _ _ _ he ⟨h1, h2⟩ hlen hc

/-- **`mem.in-exact`, Out**: `circular(...) = 2`; no byte of the read is in
the range. No premise. -/
theorem decideIn_exact_out {n : Nat} {same : Term n .ptr → Term n .ptr → Bool}
    {beq : Atom n → Atom n → Bool} {ac : Term n (.bv n) → Term n (.bv n)}
    (hs : SameSound same) (hb : AtomEq beq) (hac : ValuePreserving ac) {fuel : Nat}
    {j d : Term n .ptr} {len : Term n (.bv n)} {k nlo nhi : Int} {span : Nat}
    (h : offsetDiffExact same beq ac fuel j d = some k)
    (hc : circular k (k + (span - 1 : Nat)) nlo nhi n = 2) (ρ : Environment n)
    (hlen : nlo ≤ ((len.eval ρ).toNat : Int) ∧ ((len.eval ρ).toNat : Int) ≤ nhi)
    (t : Nat) (ht : t < span) :
    ¬ inRange (d.eval ρ).addr (len.eval ρ) ((j.eval ρ).addr + BitVec.ofNat n t) := by
  have hd := offsetDiffExact_sound hs hb hac h ρ
  obtain ⟨he, h1, h2⟩ := span_byte_diff (d.eval ρ).addr (j.eval ρ).addr t span ht hd
    ⟨Int.le_refl k, Int.le_refl k⟩
  exact circular_out _ _ _ he ⟨h1, h2⟩ hlen hc

end SeaM.Pointer
