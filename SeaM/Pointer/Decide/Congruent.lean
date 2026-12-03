-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Matchers
import SeaM.Pointer.Rules
import SeaM.Boundary.LinearForms
import SeaM.Target.ZeroLow

/-! # The linear-form residue certificates of the rewriter

sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh`:

* `congruentStarts(i, j, w)` (`:2431-2471`, read by W-ROW-CONGRUENT,
  `wideLeafRelation` `:2491`, and the wide paths at `:2723`, `:2995`): `w` a
  power of two, `2 <= w <= 2^n`, `t = log2 w`; the linear forms of the erased
  `i` and `j` (`Ackermann.hh` `LinearForms`) have `tz(c_i - c_j) >= t` and every
  coefficient difference `tz >= t`. Then `w` divides `i - j`.
* `incongruent(a, b)` (`:3572-3611`, `cmp.congruence`): `t` the least `tz` of
  the coefficient differences (`n` if none); if some coefficient survives
  (`tz < n`), `t != 0` and `tz(c_a - c_b) < t`, then `a != b`.

The linear forms are `SeaM.Boundary.Linear.lin` (the boundary model of
`LinearForms::compute`, no layout values). The erased term (`erase`,
`:842`: every node by its flat form, every marker by its argument) is read
by `toIdx`: a numeral is its value, a bvadd / bvsub / bvmul of the address
width and an ite are read on, a marker is read through, a node is its base plus
one `ac(x * num(s, n))` per index (`indexSummand`) plus `c + K`, a pointer
difference is a bvsub; every other term is an atom. Two inputs are abstract,
as in `SeaM.Pointer.Matchers`: the atom and condition names (`Names`, the
`ENode` of the erased atom: one name, one value, `Names.Sound`) and `bv.ac`
(`ValuePreserving`). A term with no pointer operator is not erased by the C++
(`PtrIndexExpander::has`, `ExprOpPtr.hh:642-657`); it has no marker and no
node, so reading it through is the same.

Both certificates are proved with the C++ `tz` (`SeaM.tzb`) and the merged
coefficient list of `S_a - S_b` (`Linear.diffCoef`); `incongruent` implies the
boundary's residue test (`Linear.apart`). Wired into W-ROW-CONGRUENT
(`Term.wide_row_congruentStarts`) and `cmp.congruence`
(`Term.ptrEq_incongruent`, `Term.unitOverlap_incongruent`). -/
namespace SeaM.Pointer

open SeaM.Boundary.Linear

/-- The names of atoms and ite conditions (C++: the `ENode` of the erased term). -/
structure Names (n : Nat) where
  atom : Atom n → Nat
  cond : Term n .bool → Nat

/-- One name, one value (hash-consing). -/
def Names.Sound {n : Nat} (nm : Names n) : Prop :=
  (∀ a b, nm.atom a = nm.atom b → ∀ ρ, a.val ρ = b.val ρ) ∧
  (∀ c d, nm.cond c = nm.cond d → ∀ ρ, c.eval ρ = d.eval ρ)

open Classical in
/-- The environment of the linear forms: a name has the value of a term with
that name. -/
noncomputable def Names.env {n : Nat} (nm : Names n) (ρ : Environment n) : IEnv n where
  atoms k := if h : ∃ a, nm.atom a = k then (Classical.choose h).val ρ else 0
  conds k := if h : ∃ c, nm.cond c = k then (Classical.choose h).eval ρ else false
  -- `toIdx` builds no operand of another width (no zext, sext, concat or
  -- extract), so the atoms of other widths are unused.
  wide _ _ := 0

theorem Names.env_atom {n : Nat} {nm : Names n} (h : nm.Sound) (ρ : Environment n)
    (a : Atom n) : (nm.env ρ).atoms (nm.atom a) = a.val ρ := by
  have he : ∃ a', nm.atom a' = nm.atom a := ⟨a, rfl⟩
  simp only [Names.env, dite_eq_left he]
  exact h.1 _ _ (Classical.choose_spec he) ρ

theorem Names.env_cond {n : Nat} {nm : Names n} (h : nm.Sound) (ρ : Environment n)
    (c : Term n .bool) : (nm.env ρ).conds (nm.cond c) = c.eval ρ := by
  have he : ∃ c', nm.cond c' = nm.cond c := ⟨c, rfl⟩
  simp only [Names.env, dite_eq_left he]
  exact h.2 _ _ (Classical.choose_spec he) ρ

mutual
/-- The erased term as the linear forms read it (`Idx`). Fuel bounds the walk
(`ac` may return a larger term); out of fuel, the rest is an atom. -/
def toIdx {n : Nat} (nm : Names n) (ac : Term n (.bv n) → Term n (.bv n)) :
    {s : PTy} → Nat → Term n s → Idx n
  | _, _, .bv v => .num (v.setWidth n)
  | _, f + 1, .add (bits := bits) a b =>
      if bits = n then .add (toIdx nm ac f a) (toIdx nm ac f b)
      else .atom (nm.atom ⟨_, .add a b⟩)
  | _, f + 1, .sub (bits := bits) a b =>
      if bits = n then .sub (toIdx nm ac f a) (toIdx nm ac f b)
      else .atom (nm.atom ⟨_, .sub a b⟩)
  | _, f + 1, .mul (bits := bits) a b =>
      if bits = n then .mul (toIdx nm ac f a) (toIdx nm ac f b)
      else .atom (nm.atom ⟨_, .mul a b⟩)
  | _, f + 1, .ite c t e => .ite (nm.cond c) (toIdx nm ac f t) (toIdx nm ac f e)
  | _, f + 1, .addr p => toIdx nm ac f p
  | _, f + 1, .toInt p => toIdx nm ac f p
  | _, f + 1, .toBits p => toIdx nm ac f p
  | _, f + 1, .fromInt v => toIdx nm ac f v
  | _, f + 1, .fromBits v => toIdx nm ac f v
  | _, f + 1, .diff p q => .sub (toIdx nm ac f p) (toIdx nm ac f q)
  | _, f + 1, .index b xs c k _ =>
      .add (toIdx nm ac f b) (.add (idxToIdx nm ac f xs) (.num (BitVec.ofInt n (c + k))))
  | _, f + 1, .offset xs c k => .add (idxToIdx nm ac f xs) (.num (BitVec.ofInt n (c + k)))
  | _, _, t => .atom (nm.atom ⟨_, t⟩)
/-- The index summands `ac(x * num(s, n))` of a node. -/
def idxToIdx {n : Nat} (nm : Names n) (ac : Term n (.bv n) → Term n (.bv n)) :
    Nat → Indices n → Idx n
  | _, .nil => .num 0
  | 0, xs => .atom (nm.atom ⟨_, Term.offset xs 0 0⟩)
  | f + 1, .cons x s xs =>
      .add (toIdx nm ac f (ac (.mul x (.bv (BitVec.ofInt n s))))) (idxToIdx nm ac f xs)
end

theorem addrOf_ite {n : Nat} (s : PTy) (c : Bool) (x y : s.Value n) :
    addrOf s (if c then x else y) = if c then addrOf s x else addrOf s y := by
  cases c <;> rfl

/-- **The read is value-correct**: the `Idx` term has the address of the term. -/
theorem toIdx_eval {n : Nat} {nm : Names n} {ac : Term n (.bv n) → Term n (.bv n)}
    (hn : nm.Sound) (hac : ValuePreserving ac) (ρ : Environment n) : ∀ f : Nat,
    (∀ (s : PTy) (t : Term n s), (toIdx nm ac f t).eval (nm.env ρ) = addrOf s (t.eval ρ)) ∧
    (∀ xs : Indices n, (idxToIdx nm ac f xs).eval (nm.env ρ) = xs.eval ρ) := by
  intro f
  induction f with
  | zero =>
    refine ⟨fun s t => ?_, fun xs => ?_⟩
    · unfold toIdx
      split
      · simp [Idx.eval, addrOf, Term.eval]
      all_goals first | omega | (simp only [Idx.eval]; exact Names.env_atom hn ρ _)
    · unfold idxToIdx
      split
      · simp [Idx.eval, Indices.eval]
      · simp only [Idx.eval, Names.env_atom hn ρ]
        simp [Atom.val, addrOf, Term.eval]
      · omega
  | succ f ih =>
    obtain ⟨ht, hi⟩ := ih
    refine ⟨fun s t => ?_, fun xs => ?_⟩
    · unfold toIdx
      split
      · simp [Idx.eval, addrOf, Term.eval]
      · rename_i bits a b hf
        obtain rfl := Nat.succ.inj hf
        split
        · rename_i h; subst h
          have ha := ht _ a; have hb := ht _ b
          simp only [addrOf, BitVec.setWidth_eq] at ha hb
          simp only [Idx.eval, ha, hb, Term.eval, addrOf, BitVec.setWidth_eq]
        · simp only [Idx.eval]; exact Names.env_atom hn ρ _
      · rename_i bits a b hf
        obtain rfl := Nat.succ.inj hf
        split
        · rename_i h; subst h
          have ha := ht _ a; have hb := ht _ b
          simp only [addrOf, BitVec.setWidth_eq] at ha hb
          simp only [Idx.eval, ha, hb, Term.eval, addrOf, BitVec.setWidth_eq]
        · simp only [Idx.eval]; exact Names.env_atom hn ρ _
      · rename_i bits a b hf
        obtain rfl := Nat.succ.inj hf
        split
        · rename_i h; subst h
          have ha := ht _ a; have hb := ht _ b
          simp only [addrOf, BitVec.setWidth_eq] at ha hb
          simp only [Idx.eval, ha, hb, Term.eval, addrOf, BitVec.setWidth_eq]
        · simp only [Idx.eval]; exact Names.env_atom hn ρ _
      · rename_i s' c a b hf
        obtain rfl := Nat.succ.inj hf
        simp only [Idx.eval, Names.env_cond hn ρ, ht _ a, ht _ b, Term.eval, addrOf_ite]
      · rename_i p hf; obtain rfl := Nat.succ.inj hf; simpa [Term.eval, addrOf] using ht _ p
      · rename_i p hf; obtain rfl := Nat.succ.inj hf; simpa [Term.eval, addrOf] using ht _ p
      · rename_i p hf; obtain rfl := Nat.succ.inj hf; simpa [Term.eval, addrOf] using ht _ p
      · rename_i v hf; obtain rfl := Nat.succ.inj hf
        have := ht _ v; simp only [addrOf, BitVec.setWidth_eq] at this
        simp [Term.eval, addrOf, this]
      · rename_i v hf; obtain rfl := Nat.succ.inj hf
        have := ht _ v; simp only [addrOf, BitVec.setWidth_eq] at this
        simp [Term.eval, addrOf, this]
      · rename_i p q hf; obtain rfl := Nat.succ.inj hf
        have hp := ht _ p; have hq := ht _ q
        simp only [addrOf] at hp hq
        simp [Idx.eval, hp, hq, Term.eval, addrOf]
      · rename_i b xs c k fl hf; obtain rfl := Nat.succ.inj hf
        have hb := ht _ b
        simp only [addrOf] at hb
        simp only [Idx.eval, hb, hi xs, Term.eval, addrOf, Value.addr_add, BitVec.ofInt_add]
        ac_rfl
      · rename_i xs c k hf; obtain rfl := Nat.succ.inj hf
        simp only [Idx.eval, hi xs, Term.eval, addrOf, BitVec.setWidth_eq, BitVec.ofInt_add]
        ac_rfl
      · simp only [Idx.eval]; exact Names.env_atom hn ρ _
    · unfold idxToIdx
      split
      · simp [Idx.eval, Indices.eval]
      · omega
      · rename_i x s xs hf
        obtain rfl := Nat.succ.inj hf
        have hm := ht _ (ac (.mul x (.bv (BitVec.ofInt n s))))
        simp only [addrOf, BitVec.setWidth_eq] at hm
        simp only [Idx.eval, hm, hi xs, Indices.eval, hac _ ρ]
        rfl

/-- The C++ linear form of an erased address (`LinearForms::of`, no layout values). -/
def linOf {n : Nat} (nm : Names n) (ac : Term n (.bv n) → Term n (.bv n)) (f : Nat)
    {s : PTy} (t : Term n s) : Lin n :=
  lin (fun _ => none) (toIdx nm ac f t)

theorem linOf_eval {n : Nat} {nm : Names n} {ac : Term n (.bv n) → Term n (.bv n)}
    (hn : nm.Sound) (hac : ValuePreserving ac) (f : Nat) {s : PTy} (t : Term n s)
    (ρ : Environment n) : (linOf nm ac f t).eval (nm.env ρ) = addrOf s (t.eval ρ) := by
  have hv : ValuesHold (fun _ => none) (nm.env ρ) := by intro a v h; cases h
  rw [linOf, eval_lin _ _ hv, (toIdx_eval hn hac ρ f).1]

/-- `x - y` of two forms is the merged symbolic difference plus the numeral difference. -/
theorem Lin.eval_sub {n : Nat} (ρ : IEnv n) (x y : Lin n) :
    x.eval ρ - y.eval ρ = sumEval ρ (diffCoef x y) + (x.c - y.c) := by
  rw [sumEval_diff]
  simp only [Lin.eval]
  grind

/-! ## `congruentStarts` -/

/-- C++ `congruentStarts(i, j, w)` (`SeaMRules.hh:2437-2471`). `2^log2 w = w`
is the C++ `(w & (w - 1)) == 0` (with `w >= 2`); `w <= 2^n` its `w > 2^n`
refusal (for `n >= 64` every 64-bit `w` passes, and `w <= 2^n` holds). -/
def congruentStarts {n : Nat} (nm : Names n) (ac : Term n (.bv n) → Term n (.bv n)) (f : Nat)
    {s s' : PTy} (i : Term n s) (j : Term n s') (w : Nat) : Bool :=
  2 ≤ w && 2 ^ Nat.log2 w == w && decide (w ≤ 2 ^ n) &&
    (let t := Nat.log2 w
     let a := linOf nm ac f i
     let b := linOf nm ac f j
     decide (t ≤ tzb (a.c - b.c)) && (diffCoef a b).all (fun p => decide (t ≤ tzb p.2)))

theorem congruentStarts_guard {n : Nat} {nm : Names n} {ac : Term n (.bv n) → Term n (.bv n)}
    {f : Nat} {s s' : PTy} {i : Term n s} {j : Term n s'} {w : Nat}
    (h : congruentStarts nm ac f i j w = true) :
    2 ^ Nat.log2 w = w ∧ Nat.log2 w ≤ n ∧ w ∣ 2 ^ n := by
  simp only [congruentStarts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨_, hp⟩, hw⟩, _⟩ := h
  have ht : Nat.log2 w ≤ n := by
    rw [← hp] at hw
    exact (Nat.pow_le_pow_iff_right (by omega)).mp hw
  refine ⟨hp, ht, ?_⟩
  rw [← hp]; exact Nat.pow_dvd_pow 2 ht

/-- **`congruentStarts` is sound**: `w` divides `i - j` (mod `2^n`). -/
theorem congruentStarts_sound {n : Nat} {nm : Names n} {ac : Term n (.bv n) → Term n (.bv n)}
    (hn : nm.Sound) (hac : ValuePreserving ac) {f : Nat} {s s' : PTy} {i : Term n s}
    {j : Term n s'} {w : Nat} (h : congruentStarts nm ac f i j w = true) (ρ : Environment n) :
    w ∣ (addrOf s (i.eval ρ) - addrOf s' (j.eval ρ)).toNat := by
  obtain ⟨hp, ht, _⟩ := congruentStarts_guard h
  simp only [congruentStarts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨_, hc, hall⟩ := h
  rw [← linOf_eval hn hac f i ρ, ← linOf_eval hn hac f j ρ, Lin.eval_sub, ← hp]
  apply Nat.dvd_of_mod_eq_zero
  apply toNat_mod_add ht
  · exact sumEval_mod ht _ _ (fun p hp' => (le_tzb_iff p.2 ht).mp (hall p hp'))
  · exact (le_tzb_iff _ ht).mp hc

/-- **W-ROW-CONGRUENT from the recognizer** (`wideLeafRelation`,
`SeaMRules.hh:2491-2498`): `congruentStarts(p, q, w)` for the write `p` and the
read `q` of one width; the read of the write is an ite on the unit compare.
No premise; `Term.wide_row_diff_dvd` with its divisibility discharged. -/
theorem Term.wide_row_congruentStarts {n : Nat} {nm : Names n}
    {ac : Term n (.bv n) → Term n (.bv n)} (hn : nm.Sound) (hac : ValuePreserving ac)
    {f : Nat} (w : Width n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat)
    (h : congruentStarts nm ac f p q w.bytes = true) :
    Term.ObsEquiv (fun _ => True)
      (.wselect w (.wstore w m p v wal) q ral)
      (.ite (.unitOverlap p q) v (.wselect w m q ral)) := by
  obtain ⟨_, _, hd⟩ := congruentStarts_guard h
  intro ρ _
  exact Term.wide_row_diff_dvd w hd m p q v wal ral ρ
    (by simpa [addrOf] using congruentStarts_sound hn hac h ρ)

/-! ## `incongruent` (`cmp.congruence`) -/

/-- C++ `incongruent(a, b)` (`SeaMRules.hh:3580-3611`): `t` the least `tz` of
the coefficient differences (`n` if none); some coefficient survives, `t != 0`,
and `tz(c_a - c_b) < t`. -/
def incongruent {n : Nat} (nm : Names n) (ac : Term n (.bv n) → Term n (.bv n)) (f : Nat)
    {s s' : PTy} (a : Term n s) (b : Term n s') : Bool :=
  let la := linOf nm ac f a
  let lb := linOf nm ac f b
  let zs := (diffCoef la lb).map (fun p => tzb p.2)
  let t := zs.foldl min n
  zs.any (· < n) && t != 0 && decide (tzb (la.c - lb.c) < t)

theorem foldl_min_le_init : ∀ (l : List Nat) (a : Nat), l.foldl min a ≤ a
  | [], _ => Nat.le_refl _
  | x :: l, a => Nat.le_trans (foldl_min_le_init l (min a x)) (Nat.min_le_left _ _)

theorem foldl_min_le_mem : ∀ (l : List Nat) (a z : Nat), z ∈ l → l.foldl min a ≤ z
  | [], _, _, h => by cases h
  | x :: l, a, z, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (foldl_min_le_init l _) (Nat.min_le_right _ _)
    · exact foldl_min_le_mem l _ z h

/-- `incongruent` passes the boundary's residue test with `t` its least count. -/
theorem incongruent_lin {n : Nat} (x y : Lin n) (t : Nat) (ht : t ≤ n)
    (hall : ∀ p ∈ diffCoef x y, t ≤ tzb p.2) (hc : tzb (x.c - y.c) < t) (ρ : IEnv n) :
    x.eval ρ ≠ y.eval ρ := by
  intro heq
  have hs := sumEval_mod ht ρ _ (fun p hp => (le_tzb_iff p.2 ht).mp (hall p hp))
  have hd : ¬ (x.c - y.c).toNat % 2 ^ t = 0 := fun h0 =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hc ((le_tzb_iff _ ht).mpr h0))
  have hz := Pointer.address_residue_ne_zero (Nat.pow_dvd_pow 2 ht) _ _
    (Nat.dvd_of_mod_eq_zero hs) (fun h => hd (Nat.mod_eq_zero_of_dvd h))
  apply hz
  rw [← Lin.eval_sub, heq, BitVec.sub_self]; rfl

/-- **`incongruent` is sound**: the two addresses differ in every model. -/
theorem incongruent_sound {n : Nat} {nm : Names n} {ac : Term n (.bv n) → Term n (.bv n)}
    (hn : nm.Sound) (hac : ValuePreserving ac) {f : Nat} {s s' : PTy} {a : Term n s}
    {b : Term n s'} (h : incongruent nm ac f a b = true) (ρ : Environment n) :
    addrOf s (a.eval ρ) ≠ addrOf s' (b.eval ρ) := by
  simp only [incongruent, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨_, _⟩, hc⟩ := h
  rw [← linOf_eval hn hac f a ρ, ← linOf_eval hn hac f b ρ]
  refine incongruent_lin _ _ _ (foldl_min_le_init _ _) (fun p hp => ?_) hc _
  exact foldl_min_le_mem _ _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- **`cmp.congruence` on a program compare**: `ptr.eq` is false. No premise. -/
theorem Term.ptrEq_incongruent {n : Nat} {nm : Names n} {ac : Term n (.bv n) → Term n (.bv n)}
    (hn : nm.Sound) (hac : ValuePreserving ac) {f : Nat} {p q : Term n .ptr}
    (h : incongruent nm ac f p q = true) :
    Term.ObsEquiv (fun _ => True) (.ptrEq p q) (.bool false) := by
  intro ρ _
  have hne := incongruent_sound hn hac h ρ
  simp only [addrOf] at hne
  simp [observe, Term.eval, Pointer.ptrEq, hne]

/-- **`cmp.congruence` on a ROW compare**: the unit overlap is false. No premise. -/
theorem Term.unitOverlap_incongruent {n : Nat} {nm : Names n}
    {ac : Term n (.bv n) → Term n (.bv n)} (hn : nm.Sound) (hac : ValuePreserving ac)
    {f : Nat} {p q : Term n .ptr} (h : incongruent nm ac f p q = true) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap p q) (.bool false) := by
  intro ρ _
  have hne := incongruent_sound hn hac h ρ
  simp only [addrOf] at hne
  simp [observe, Term.eval, Pointer.ptrEq, hne]

end SeaM.Pointer
