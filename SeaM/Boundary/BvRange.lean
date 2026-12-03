-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.DiffInterval

/-! # Structural ranges of index terms (`BvRanges::repr`)

sea-mlir cfe9cc3, `include/sea/Expr/BvRange.hh`: the specification (`:8-30`),
`reduce` (`:133-141`), `full` (`:143-145`), `clamp` (`:150-158`), `add`,
`neg`, `scale` (`:160-176`) and the walk `compute` (`:181-340`); the consumer
is `DiffDecider::test` (`include/sea/Expr/DiffDecider.hh:324-364`). Design:
`docs/design/Ackermann.md`, "The difference decider".

`reprRange vals e` is an integer interval `[lo, hi]` that holds a
representative of the value of `e`: an integer that agrees with the value
modulo `2^w` (`reprRange_sound`). The representative is the one of the C++:

* a numeral is its signed value (`toInt`, the symmetric representative of
  `bvz::symmetric`, `BvRange.hh:87-96`);
* `add`, `sub`, `neg`, and `mul` with a numeral factor take the integer sum,
  difference or product of the operands' representatives, with no reduction
  modulo `2^w`;
* `ite` takes the representative of the branch the model chooses: the
  interval is the hull of both branches;
* `mul` of two terms that are not numerals is the integer product of their
  unsigned values;
* `sext` is the signed value of its operand, from the operand's unsigned
  range (`BvRange.hh:199-211`);
* `zext`, `concat`, `extract`, `bvand`, `bvor`, `bvurem`, `bvudiv`, and
  `bvlshr` and `bvshl` by a numeral are their unsigned values, bounded from
  the operands' unsigned ranges (`BvRange.hh:195-298`) by the rules of the
  section "Rules of the other operators" (`zextRange_sound` to
  `shlRange_sound`); a shift by a term that is not a numeral gets the full
  range (`:339`);
* an atom is its unsigned value. With layout values (`vals`) a valued atom is
  a point; without, the full range `[0, 2^w - 1]`.

An interval at least `2^w` wide is replaced by the full range (`clamp`); the
representative is then the unsigned value. `unsignedRange` shifts an interval
that lies in one window `[k 2^w, (k + 1) 2^w)` into `[0, 2^w)`, and bounds the
unsigned value (`unsignedRange_sound`).

`reprRanges` and `unsignedRanges` turn the two into range tables: the signed
and the unsigned pass of `DiffDecider::test` (`DiffDecider.hh:334-362`, `sgn`).
Under the layout values they hold in every model (`repHold_reprRanges`,
`rangesHold_unsignedRanges`). So the decider theorems hold with no range
hypothesis: `reprApart_sound`, `neverByRepr_sound`, and the Ackermann adapter
`Ackermann.never_of_leafDiffRepr`.

**Differences from the C++.**

* `Idx.add` and `Idx.mul` are binary. The C++ `bvadd` and `bvmul` are n-ary
  and clamp once, after the whole sum or product; Lean clamps after each
  binary step. The two intervals can differ, never the soundness. `Idx.and`,
  `Idx.or` and `Idx.concat` are binary too; for these a nested binary term
  gets the same interval as the n-ary C++ node.
* The C++ looks up the layout values for any node (`BvRange.hh:188-192`);
  Lean only for an atom, which is where `lin` uses them, and not inside the
  operands of `zext`, `sext`, `concat` and `extract` (at any width,
  including `n`): these are walked with no layout values.
* A C++ term of unknown width has no range (`known = false`); every Lean term
  has its width. A Lean term whose width arguments do not fit its width
  (`zext v a : Idx n` with `v > n`, a `concat` whose parts do not add up to
  `n`, an `extract` of another width), which the C++ never builds, gets the
  full range. -/
namespace SeaM.Boundary.Linear.BvRange
open SeaM.Boundary.Linear

/-! ## Intervals -/

/-- `BvRanges::full` (`BvRange.hh:143-145`): `[0, 2^w - 1]`. -/
def full (n : Nat) : Int × Int := (0, 2 ^ n - 1)

/-- `BvRanges::clamp` (`BvRange.hh:150-158`): an interval at least `2^w` wide
becomes the full range. -/
def clamp (n : Nat) (r : Int × Int) : Int × Int :=
  if (2 : Int) ^ n ≤ r.2 - r.1 then full n else r

/-- `BvRanges::reduce` (`BvRange.hh:133-141`): `[lo - k 2^w, hi - k 2^w]`
when `[lo, hi]` lies in `[k 2^w, (k + 1) 2^w)`, else the full range. -/
def reduce (n : Nat) (r : Int × Int) : Int × Int :=
  if r.2 - r.1 / 2 ^ n * 2 ^ n < (2 : Int) ^ n then
    (r.1 - r.1 / 2 ^ n * 2 ^ n, r.2 - r.1 / 2 ^ n * 2 ^ n)
  else full n

/-- `BvRanges::scale` (`BvRange.hh:170-176`): the interval times `k`. -/
def scale (r : Int × Int) (k : Int) : Int × Int :=
  if 0 ≤ k then (r.1 * k, r.2 * k) else (r.2 * k, r.1 * k)

/-! ## Rules of the other operators

The interval rules of `zext`, `sext`, `concat`, `extract`, `bvand`, `bvor`,
`bvurem`, `bvudiv`, and `bvlshr` and `bvshl` by a numeral
(`BvRange.hh:195-298`). Each is the C++ rule on its own, proved against the
`BitVec` operation with the SMT-LIB total semantics: `bvurem x 0 = x` (Lean's
`%`), `bvudiv x 0 = ~0` (`BitVec.smtUDiv`; Lean's `/` gives `0`), and a shift
by at least `w` gives `0`. The operands' intervals are unsigned ranges
(`unsignedRange`, natural numbers); every result is unsigned except the one of
`sext`, which bounds the signed value. `reprRange` uses them for the
operators of the same names. -/

/-- `zext` (`BvRange.hh:195-198`): the unsigned range of the operand. -/
theorem zextRange_sound {v w : Nat} (x : BitVec v) (h : v ≤ w) (lo hi : Nat)
    (h₁ : lo ≤ x.toNat) (h₂ : x.toNat ≤ hi) :
    lo ≤ (x.setWidth w).toNat ∧ (x.setWidth w).toNat ≤ hi := by
  have : x.toNat < 2 ^ w := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]
  exact ⟨h₁, h₂⟩

/-- `sext` (`BvRange.hh:199-211`): the signed value of the operand, from its
unsigned range `[lo, hi]` and `half = 2^(v-1)`. -/
def sextRange (v lo hi : Nat) : Int × Int :=
  if hi < 2 ^ (v - 1) then (lo, hi)
  else if 2 ^ (v - 1) ≤ lo then ((lo : Int) - 2 ^ v, (hi : Int) - 2 ^ v)
  else (-(2 : Int) ^ (v - 1), (2 : Int) ^ (v - 1) - 1)

theorem sextRange_sound {v w : Nat} (x : BitVec v) (hv : 0 < v) (h : v ≤ w) (lo hi : Nat)
    (h₁ : lo ≤ x.toNat) (h₂ : x.toNat ≤ hi) :
    (sextRange v lo hi).1 ≤ (x.signExtend w).toInt ∧
      (x.signExtend w).toInt ≤ (sextRange v lo hi).2 := by
  rw [BitVec.toInt_signExtend_of_le h, BitVec.toInt_eq_toNat_cond]
  have hpow : (2 : Nat) ^ v = 2 * 2 ^ (v - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt := x.isLt
  have hH : (2 : Int) ^ (v - 1) = ((2 ^ (v - 1) : Nat) : Int) := by simp
  have hV : (2 : Int) ^ v = ((2 ^ v : Nat) : Int) := by simp
  unfold sextRange
  rw [hH, hV]
  generalize 2 ^ v = V at *
  generalize 2 ^ (v - 1) = H at *
  subst hpow
  repeat' split
  all_goals (dsimp only; omega)

/-- `concat` (`BvRange.hh:212-226`): the high part times `2^k` plus the low
part, for a low part of `k` bits. -/
theorem concatRange_sound {m k : Nat} (x : BitVec m) (y : BitVec k) (xlo xhi ylo yhi : Nat)
    (hx₁ : xlo ≤ x.toNat) (hx₂ : x.toNat ≤ xhi) (hy₁ : ylo ≤ y.toNat) (hy₂ : y.toNat ≤ yhi) :
    xlo * 2 ^ k + ylo ≤ (x ++ y).toNat ∧ (x ++ y).toNat ≤ xhi * 2 ^ k + yhi := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  have := Nat.mul_le_mul_right (2 ^ k) hx₁
  have := Nat.mul_le_mul_right (2 ^ k) hx₂
  omega

/-- `extract` (`BvRange.hh:227-237`): bits `[l, h]` of an operand below
`2^(h+1)` are `⌊x / 2^l⌋`; otherwise the full range of `h - l + 1` bits. -/
def extractRange (h l lo hi : Nat) : Nat × Nat :=
  if hi < 2 ^ (h + 1) then (lo / 2 ^ l, hi / 2 ^ l) else (0, 2 ^ (h - l + 1) - 1)

theorem extractRange_sound {w : Nat} (x : BitVec w) (h l : Nat) (hl : l ≤ h) (lo hi : Nat)
    (h₁ : lo ≤ x.toNat) (h₂ : x.toNat ≤ hi) :
    (extractRange h l lo hi).1 ≤ (x.extractLsb h l).toNat ∧
      (x.extractLsb h l).toNat ≤ (extractRange h l lo hi).2 := by
  rw [BitVec.extractLsb_toNat, Nat.shiftRight_eq_div_pow]
  unfold extractRange; split
  · rename_i hh
    have hp : 2 ^ (h + 1) = 2 ^ l * 2 ^ (h - l + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt : x.toNat / 2 ^ l < 2 ^ (h - l + 1) :=
      Nat.div_lt_of_lt_mul (by rw [← hp]; omega)
    rw [Nat.mod_eq_of_lt hlt]
    exact ⟨Nat.div_le_div_right h₁, Nat.div_le_div_right h₂⟩
  · have := Nat.mod_lt (x.toNat / 2 ^ l) (Nat.pow_pos (n := h - l + 1) (by decide : 0 < 2))
    simp only; omega

/-- `bvand` (`BvRange.hh:238-247`): `x & y ≤ min(x, y)`. -/
theorem andRange_sound {w : Nat} (x y : BitVec w) (xhi yhi : Nat) (hx : x.toNat ≤ xhi)
    (hy : y.toNat ≤ yhi) : (x &&& y).toNat ≤ min (2 ^ w - 1) (min xhi yhi) := by
  rw [BitVec.toNat_and]
  have := (x &&& y).isLt
  have h1 : x.toNat &&& y.toNat ≤ x.toNat := Nat.and_le_left
  have h2 : x.toNat &&& y.toNat ≤ y.toNat := Nat.and_le_right
  rw [BitVec.toNat_and] at this
  omega

/-- The number of bits of `h`: `0` for `0` (`sizeInBase(2)`). -/
def bitLength (h : Nat) : Nat := if h = 0 then 0 else h.log2 + 1

theorem lt_two_pow_bitLength (h : Nat) : h < 2 ^ bitLength h := by
  unfold bitLength; split
  · simp_all
  · exact Nat.lt_log2_self

/-- `bvor` (`BvRange.hh:248-260`): `max(x, y) ≤ x | y < 2^bits(max(hi))`. -/
theorem orRange_sound {w : Nat} (x y : BitVec w) (xlo xhi ylo yhi : Nat)
    (hx₁ : xlo ≤ x.toNat) (hx₂ : x.toNat ≤ xhi) (hy₁ : ylo ≤ y.toNat) (hy₂ : y.toNat ≤ yhi) :
    max xlo ylo ≤ (x ||| y).toNat ∧
      (x ||| y).toNat ≤ 2 ^ bitLength (max xhi yhi) - 1 := by
  rw [BitVec.toNat_or]
  have l1 : x.toNat ≤ x.toNat ||| y.toNat := Nat.left_le_or
  have l2 : y.toNat ≤ x.toNat ||| y.toNat := by rw [Nat.or_comm]; exact Nat.left_le_or
  have hb := lt_two_pow_bitLength (max xhi yhi)
  have : x.toNat ||| y.toNat < 2 ^ bitLength (max xhi yhi) :=
    Nat.or_lt_two_pow (by omega) (by omega)
  omega

/-- `bvurem` (`BvRange.hh:261-270`): `x urem d ≤ x` (also for `d = 0`, where it
is `x`), and `< d` for `d > 0`. -/
def uremHi (xhi dlo dhi : Nat) : Nat := if 0 < dlo then min xhi (dhi - 1) else xhi

theorem uremRange_sound {w : Nat} (x d : BitVec w) (xhi dlo dhi : Nat) (hx : x.toNat ≤ xhi)
    (hd₁ : dlo ≤ d.toNat) (hd₂ : d.toNat ≤ dhi) : (x % d).toNat ≤ uremHi xhi dlo dhi := by
  rw [BitVec.toNat_umod]
  have hle : x.toNat % d.toNat ≤ x.toNat := Nat.mod_le _ _
  unfold uremHi; split
  · have := Nat.mod_lt x.toNat (show 0 < d.toNat by omega)
    omega
  · omega

/-- `bvudiv` (`BvRange.hh:271-277`): no bound when the divisor may be `0`
(`x udiv 0 = ~0`), else `[⌊xlo / dhi⌋, ⌊xhi / dlo⌋]`. -/
def udivRange (w xlo xhi dlo dhi : Nat) : Nat × Nat :=
  if dlo = 0 then (0, 2 ^ w - 1) else (xlo / dhi, xhi / dlo)

theorem udivRange_sound {w : Nat} (x d : BitVec w) (xlo xhi dlo dhi : Nat)
    (hx₁ : xlo ≤ x.toNat) (hx₂ : x.toNat ≤ xhi) (hd₁ : dlo ≤ d.toNat) (hd₂ : d.toNat ≤ dhi) :
    (udivRange w xlo xhi dlo dhi).1 ≤ (x.smtUDiv d).toNat ∧
      (x.smtUDiv d).toNat ≤ (udivRange w xlo xhi dlo dhi).2 := by
  have hlt := (x.smtUDiv d).isLt
  unfold udivRange; split
  · simp only; omega
  · rename_i h0
    have hd : d ≠ 0#w := by
      intro h; subst h; simp at hd₁; omega
    simp only [BitVec.smtUDiv_eq, hd, ↓reduceIte, BitVec.toNat_udiv]
    exact ⟨Nat.div_le_div hx₁ hd₂ (by omega), Nat.div_le_div hx₂ hd₁ h0⟩

/-- `bvlshr` by a numeral `s` (`BvRange.hh:278-292`): `0` for `s ≥ w`, else
`[⌊lo / 2^s⌋, ⌊hi / 2^s⌋]`. -/
def lshrRange (w s lo hi : Nat) : Nat × Nat :=
  if w ≤ s then (0, 0) else (lo / 2 ^ s, hi / 2 ^ s)

theorem lshrRange_sound {w : Nat} (x : BitVec w) (s lo hi : Nat) (h₁ : lo ≤ x.toNat)
    (h₂ : x.toNat ≤ hi) :
    (lshrRange w s lo hi).1 ≤ (x >>> s).toNat ∧ (x >>> s).toNat ≤ (lshrRange w s lo hi).2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold lshrRange; split
  · rename_i hs
    have : x.toNat < 2 ^ s := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hs)
    simp [Nat.div_eq_of_lt this]
  · exact ⟨Nat.div_le_div_right h₁, Nat.div_le_div_right h₂⟩

/-- `bvshl` by a numeral `s` (`BvRange.hh:278-297`): `0` for `s ≥ w`;
`[lo 2^s, hi 2^s]` when `hi 2^s < 2^w`, else the full range. -/
def shlRange (w s lo hi : Nat) : Nat × Nat :=
  if w ≤ s then (0, 0)
  else if 2 ^ w ≤ hi * 2 ^ s then (0, 2 ^ w - 1) else (lo * 2 ^ s, hi * 2 ^ s)

theorem shlRange_sound {w : Nat} (x : BitVec w) (s lo hi : Nat) (h₁ : lo ≤ x.toNat)
    (h₂ : x.toNat ≤ hi) :
    (shlRange w s lo hi).1 ≤ (x <<< s).toNat ∧ (x <<< s).toNat ≤ (shlRange w s lo hi).2 := by
  have hlt := (x <<< s).isLt
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at hlt ⊢
  unfold shlRange; split
  · rename_i hs
    have : 2 ^ w ∣ x.toNat * 2 ^ s :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hs) (Nat.dvd_mul_left _ _)
    simp [Nat.mod_eq_zero_of_dvd this]
  · split
    · simp only; omega
    · rename_i _ hw
      have hm : x.toNat * 2 ^ s ≤ hi * 2 ^ s := Nat.mul_le_mul_right _ h₂
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul_right _ h₁, hm⟩

/-- An unsigned range as natural numbers (its bounds are nonnegative). -/
def natRange (r : Int × Int) : Nat × Nat := (r.1.toNat, r.2.toNat)

/-- A range of natural numbers as integers. -/
def intRange (r : Nat × Nat) : Int × Int := ((r.1 : Int), (r.2 : Int))

/-! ## The walk -/

/-- `BvRanges::repr` (`BvRange.hh:111-119`, `compute` `:181-340`) on the index
terms: the interval of the representative of each term.

The operands of `zext`, `sext`, `concat` and `extract` (at any width,
including `n`) are walked with no layout values (`fun _ => none`); the
operands of the other operators with `vals`, as the C++ memo does. A term whose width arguments do not fit its
width (`zext v a : Idx n` with `v > n`, say), which the C++ never builds,
gets the full range. -/
def reprRange {n : Nat} (vals : Values n) : Idx n → Int × Int
  | .atom a => match vals a with
      | some v => ((v.toNat : Int), (v.toNat : Int))
      | none => full n
  | .num c => (c.toInt, c.toInt)
  | .add a b =>
      clamp n ((reprRange vals a).1 + (reprRange vals b).1,
        (reprRange vals a).2 + (reprRange vals b).2)
  | .sub a b =>
      clamp n ((reprRange vals a).1 - (reprRange vals b).2,
        (reprRange vals a).2 - (reprRange vals b).1)
  | .neg a => clamp n (-(reprRange vals a).2, -(reprRange vals a).1)
  | .mul (.num c) (.num d) => ((c * d).toInt, (c * d).toInt)
  | .mul (.num c) b => clamp n (scale (reprRange vals b) c.toInt)
  | .mul a (.num c) => clamp n (scale (reprRange vals a) c.toInt)
  | .mul a b =>
      clamp n ((reduce n (reprRange vals a)).1 * (reduce n (reprRange vals b)).1,
        (reduce n (reprRange vals a)).2 * (reduce n (reprRange vals b)).2)
  | .ite _ t e =>
      clamp n (min (reprRange vals t).1 (reprRange vals e).1,
        max (reprRange vals t).2 (reprRange vals e).2)
  -- `BvRange.hh:195-198`: the unsigned range of the operand
  | .zext v a => if v ≤ n then reduce v (reprRange (fun _ => none) a) else full n
  -- `BvRange.hh:199-211`: the signed value of the operand
  | .sext v a =>
      if 0 < v ∧ v ≤ n then
        sextRange v (natRange (reduce v (reprRange (fun _ => none) a))).1
          (natRange (reduce v (reprRange (fun _ => none) a))).2
      else full n
  -- `BvRange.hh:212-226`: the high part times `2^k` plus the low part
  | .concat m k a b =>
      if m + k = n then
        intRange ((natRange (reduce m (reprRange (fun _ => none) a))).1 * 2 ^ k +
            (natRange (reduce k (reprRange (fun _ => none) b))).1,
          (natRange (reduce m (reprRange (fun _ => none) a))).2 * 2 ^ k +
            (natRange (reduce k (reprRange (fun _ => none) b))).2)
      else full n
  -- `BvRange.hh:227-237`
  | .extract w h l a =>
      if l ≤ h ∧ h - l + 1 = n then
        intRange (extractRange h l (natRange (reduce w (reprRange (fun _ => none) a))).1
          (natRange (reduce w (reprRange (fun _ => none) a))).2)
      else full n
  -- `BvRange.hh:238-247`
  | .and a b =>
      intRange (0, min (2 ^ n - 1) (min (natRange (reduce n (reprRange vals a))).2
        (natRange (reduce n (reprRange vals b))).2))
  -- `BvRange.hh:248-260`
  | .or a b =>
      intRange (max (natRange (reduce n (reprRange vals a))).1
          (natRange (reduce n (reprRange vals b))).1,
        2 ^ bitLength (max (natRange (reduce n (reprRange vals a))).2
          (natRange (reduce n (reprRange vals b))).2) - 1)
  -- `BvRange.hh:261-270`
  | .urem a b =>
      intRange (0, uremHi (natRange (reduce n (reprRange vals a))).2
        (natRange (reduce n (reprRange vals b))).1 (natRange (reduce n (reprRange vals b))).2)
  -- `BvRange.hh:271-277`
  | .udiv a b =>
      intRange (udivRange n (natRange (reduce n (reprRange vals a))).1
        (natRange (reduce n (reprRange vals a))).2 (natRange (reduce n (reprRange vals b))).1
        (natRange (reduce n (reprRange vals b))).2)
  -- `BvRange.hh:278-297`: by a numeral; by another term the full range (`:339`)
  | .lshr a (.num s) =>
      intRange (lshrRange n s.toNat (natRange (reduce n (reprRange vals a))).1
        (natRange (reduce n (reprRange vals a))).2)
  | .lshr _ _ => full n
  | .shl a (.num s) =>
      intRange (shlRange n s.toNat (natRange (reduce n (reprRange vals a))).1
        (natRange (reduce n (reprRange vals a))).2)
  | .shl _ _ => full n

/-- `BvRanges::unsignedRange` (`BvRange.hh:121-128`): the interval of the
unsigned value. -/
def unsignedRange {n : Nat} (vals : Values n) (e : Idx n) : Int × Int :=
  reduce n (reprRange vals e)

/-! ## Soundness -/

/-- The interval holds a representative of `v`: an integer that agrees with
`v` modulo `2^w`. -/
def HoldsRep {n : Nat} (r : Int × Int) (v : BitVec n) : Prop :=
  ∃ x : Int, BitVec.ofInt n x = v ∧ r.1 ≤ x ∧ x ≤ r.2

theorem toNat_lt_pow {n : Nat} (v : BitVec n) : (v.toNat : Int) < (2 : Int) ^ n := by
  have := v.isLt
  exact_mod_cast this

theorem holdsRep_full {n : Nat} (v : BitVec n) : HoldsRep (full n) v := by
  have := toNat_lt_pow v
  exact ⟨(v.toNat : Int), ofInt_toNat v, by simp [full], by simp only [full]; omega⟩

theorem holdsRep_clamp {n : Nat} {r : Int × Int} {v : BitVec n} (h : HoldsRep r v) :
    HoldsRep (clamp n r) v := by
  unfold clamp; split
  · exact holdsRep_full v
  · exact h

/-- A representative is the unsigned value modulo `2^w`. -/
theorem toNat_eq_emod {n : Nat} {x : Int} {v : BitVec n} (hx : BitVec.ofInt n x = v) :
    (v.toNat : Int) = x % 2 ^ n := by
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have h0 : 0 ≤ x % 2 ^ n := Int.emod_nonneg _ (by omega)
  rw [← hx, BitVec.toNat_ofInt, Int.natCast_pow]
  exact Int.toNat_of_nonneg h0

/-- **`reduce` bounds the unsigned value** of any representative in the
interval, from a nonnegative lower bound. -/
theorem reduce_sound {n : Nat} {r : Int × Int} {v : BitVec n} (h : HoldsRep r v) :
    0 ≤ (reduce n r).1 ∧ (reduce n r).1 ≤ v.toNat ∧ (v.toNat : Int) ≤ (reduce n r).2 := by
  obtain ⟨x, hx, h₁, h₂⟩ := h
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have hv := toNat_eq_emod hx
  have hlt := toNat_lt_pow v
  unfold reduce; split
  · rename_i hw
    have hb : r.1 / 2 ^ n * 2 ^ n ≤ r.1 := Int.ediv_mul_le _ (by omega)
    have hd : x % 2 ^ n = x - r.1 / 2 ^ n * 2 ^ n := by
      have e : x = (x - r.1 / 2 ^ n * 2 ^ n) + r.1 / 2 ^ n * 2 ^ n := by omega
      conv => lhs; rw [e]
      rw [Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only
    omega
  · simp only [full]; omega

theorem reduce_nonneg {n : Nat} (r : Int × Int) : 0 ≤ (reduce n r).1 := by
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  unfold reduce; split
  · have := Int.ediv_mul_le r.1 (b := 2 ^ n) (by omega)
    simp only; omega
  · simp [full]

theorem scale_bounds (r : Int × Int) (k x : Int) (h₁ : r.1 ≤ x) (h₂ : x ≤ r.2) :
    (scale r k).1 ≤ x * k ∧ x * k ≤ (scale r k).2 := by
  unfold scale; split
  · rename_i hk
    exact ⟨Int.mul_le_mul_of_nonneg_right h₁ hk, Int.mul_le_mul_of_nonneg_right h₂ hk⟩
  · rename_i hk
    have hk' : k ≤ 0 := by omega
    exact ⟨Int.mul_le_mul_of_nonpos_right h₂ hk', Int.mul_le_mul_of_nonpos_right h₁ hk'⟩

/-- A range of natural numbers that bounds the unsigned value holds it. -/
theorem holdsRep_intRange {n : Nat} {p : Nat × Nat} {v : BitVec n} (h₁ : p.1 ≤ v.toNat)
    (h₂ : v.toNat ≤ p.2) : HoldsRep (intRange p) v :=
  ⟨v.toNat, ofInt_toNat v, by simp only [intRange]; omega, by simp only [intRange]; omega⟩

/-- `reduce` as natural numbers bounds the unsigned value. -/
theorem natRange_reduce {n : Nat} {r : Int × Int} {v : BitVec n} (h : HoldsRep r v) :
    (natRange (reduce n r)).1 ≤ v.toNat ∧ v.toNat ≤ (natRange (reduce n r)).2 := by
  obtain ⟨h₀, h₁, h₂⟩ := reduce_sound h
  simp only [natRange]; omega

/-- **`reprRange` is sound**: in every model where the layout values hold,
the interval of each term holds a representative of its value. -/
theorem reprRange_sound {n : Nat} (vals : Values n) (ρ : IEnv n) (hv : ValuesHold vals ρ)
    (e : Idx n) : HoldsRep (reprRange vals e) (e.eval ρ) := by
  revert ρ
  induction vals, e using reprRange.induct with
  | case1 _ vals a v h =>
      intro ρ hv
      refine ⟨(v.toNat : Int), ?_, ?_, ?_⟩ <;> simp [reprRange, h, Idx.eval, hv a v h]
  | case2 _ vals a h =>
      intro ρ _
      simp only [reprRange, h, Idx.eval]
      exact holdsRep_full _
  | case3 _ vals c =>
      intro ρ _
      exact ⟨c.toInt, BitVec.ofInt_toInt, by simp [reprRange], by simp [reprRange]⟩
  | case4 _ vals a b iha ihb =>
      intro ρ hv
      obtain ⟨xa, ea, a₁, a₂⟩ := iha ρ hv; obtain ⟨xb, eb, b₁, b₂⟩ := ihb ρ hv
      simp only [reprRange]
      exact holdsRep_clamp ⟨xa + xb, by rw [BitVec.ofInt_add, ea, eb]; rfl, by simp; omega,
        by simp; omega⟩
  | case5 _ vals a b iha ihb =>
      intro ρ hv
      obtain ⟨xa, ea, a₁, a₂⟩ := iha ρ hv; obtain ⟨xb, eb, b₁, b₂⟩ := ihb ρ hv
      simp only [reprRange]
      refine holdsRep_clamp ⟨xa - xb, ?_, by simp; omega, by simp; omega⟩
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ea, eb, Idx.eval,
        BitVec.sub_eq_add_neg]
  | case6 _ vals a iha =>
      intro ρ hv
      obtain ⟨xa, ea, a₁, a₂⟩ := iha ρ hv
      simp only [reprRange]
      refine holdsRep_clamp ⟨-xa, ?_, by simp; omega, by simp; omega⟩
      rw [BitVec.ofInt_neg, ea]; rfl
  | case7 _ vals c d =>
      intro ρ _
      exact ⟨(c * d).toInt, BitVec.ofInt_toInt, by simp [reprRange], by simp [reprRange]⟩
  | case8 _ vals c b hb ihb =>
      intro ρ hv
      obtain ⟨xb, eb, b₁, b₂⟩ := ihb ρ hv
      rw [reprRange.eq_7 vals c b hb]
      have := scale_bounds (reprRange vals b) c.toInt xb b₁ b₂
      refine holdsRep_clamp ⟨xb * c.toInt, ?_, this.1, this.2⟩
      rw [BitVec.ofInt_mul, eb, BitVec.ofInt_toInt, Idx.eval, Idx.eval, BitVec.mul_comm]
  | case9 _ vals a c ha iha =>
      intro ρ hv
      obtain ⟨xa, ea, a₁, a₂⟩ := iha ρ hv
      rw [reprRange.eq_8 vals a c ha]
      have := scale_bounds (reprRange vals a) c.toInt xa a₁ a₂
      refine holdsRep_clamp ⟨xa * c.toInt, ?_, this.1, this.2⟩
      rw [BitVec.ofInt_mul, ea, BitVec.ofInt_toInt, Idx.eval, Idx.eval]
  | case10 _ vals a b h1 h2 h3 iha ihb =>
      intro ρ hv
      rw [reprRange.eq_9 vals a b h1 h2 h3]
      obtain ⟨ua₀, ua₁, ua₂⟩ := reduce_sound (n := _) (iha ρ hv)
      obtain ⟨ub₀, ub₁, ub₂⟩ := reduce_sound (n := _) (ihb ρ hv)
      refine holdsRep_clamp ⟨((a.eval ρ).toNat : Int) * ((b.eval ρ).toNat : Int), ?_, ?_, ?_⟩
      · rw [BitVec.ofInt_mul, ofInt_toNat, ofInt_toNat]; rfl
      · exact Int.mul_le_mul ua₁ ub₁ ub₀ (by omega)
      · exact Int.mul_le_mul ua₂ ub₂ (by omega) (by omega)
  | case11 _ vals cd t e iht ihe =>
      intro ρ hv
      obtain ⟨xt, et, t₁, t₂⟩ := iht ρ hv; obtain ⟨xe, ee, e₁, e₂⟩ := ihe ρ hv
      simp only [reprRange]
      apply holdsRep_clamp
      cases hc : ρ.conds cd
      · exact ⟨xe, by simp [Idx.eval, hc, ee], by simp; omega, by simp; omega⟩
      · exact ⟨xt, by simp [Idx.eval, hc, et], by simp; omega, by simp; omega⟩
  | case12 n vals v a hle ih =>
      -- zext: the unsigned range of the operand
      intro ρ _
      have hx := ih (ρ.at v) (fun _ _ h => by cases h)
      obtain ⟨r₀, r₁, r₂⟩ := reduce_sound (n := v) hx
      have hn := natRange_reduce (n := v) hx
      have hz := zextRange_sound (w := n) (a.eval (ρ.at v)) hle _ _ hn.1 hn.2
      simp only [reprRange, hle, ↓reduceIte, Idx.eval]
      refine ⟨((a.eval (ρ.at v)).setWidth n).toNat, ofInt_toNat _, ?_, ?_⟩ <;>
        simp only [natRange] at hz <;> omega
  | case13 n vals v a hle =>
      intro ρ _
      simp only [reprRange, hle, ↓reduceIte]
      exact holdsRep_full _
  | case14 n vals v a hle ih =>
      -- sext: the signed value of the operand
      intro ρ _
      have hn := natRange_reduce (n := v) (ih (ρ.at v) (fun _ _ h => by cases h))
      have hs := sextRange_sound (w := n) (a.eval (ρ.at v)) hle.1 hle.2 _ _ hn.1 hn.2
      simp only [reprRange, hle, and_self, ↓reduceIte, Idx.eval]
      exact ⟨_, BitVec.ofInt_toInt, hs.1, hs.2⟩
  | case15 n vals v a hle =>
      intro ρ _
      simp only [reprRange, hle, ↓reduceIte]
      exact holdsRep_full _
  | case16 m k a b vals iha ihb =>
      -- concat: the high part times `2^k` plus the low part
      intro ρ _
      have hx := natRange_reduce (n := m) (iha (ρ.at m) (fun _ _ h => by cases h))
      have hy := natRange_reduce (n := k) (ihb (ρ.at k) (fun _ _ h => by cases h))
      have hc := concatRange_sound (a.eval (ρ.at m)) (b.eval (ρ.at k)) _ _ _ _ hx.1 hx.2 hy.1 hy.2
      simp only [reprRange, ↓reduceIte, Idx.eval, BitVec.setWidth_eq]
      exact holdsRep_intRange hc.1 hc.2
  | case17 n vals m k a b hmk =>
      intro ρ _
      simp only [reprRange, hmk, ↓reduceIte]
      exact holdsRep_full _
  | case18 n vals w h l a hhl ih =>
      -- extract: bits `[l, h]`
      intro ρ _
      have hx := natRange_reduce (n := w) (ih (ρ.at w) (fun _ _ h => by cases h))
      have he := extractRange_sound (a.eval (ρ.at w)) h l hhl.1 _ _ hx.1 hx.2
      simp only [reprRange, hhl, and_self, ↓reduceIte, Idx.eval]
      have hlt := ((a.eval (ρ.at w)).extractLsb h l).isLt
      have hw : ((a.eval (ρ.at w)).extractLsb h l |>.setWidth n).toNat =
          ((a.eval (ρ.at w)).extractLsb h l).toNat := by
        have hp : 2 ^ (h - l + 1) = 2 ^ n := by rw [hhl.2]
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      exact holdsRep_intRange (by rw [hw]; exact he.1) (by rw [hw]; exact he.2)
  | case19 n vals w h l a hhl =>
      intro ρ _
      simp only [reprRange, hhl, ↓reduceIte]
      exact holdsRep_full _
  | case20 n vals a b iha ihb =>
      -- bvand
      intro ρ hv
      have hx := natRange_reduce (n := n) (iha ρ hv)
      have hy := natRange_reduce (n := n) (ihb ρ hv)
      have hr := andRange_sound (a.eval ρ) (b.eval ρ) _ _ hx.2 hy.2
      simp only [reprRange, Idx.eval]
      exact holdsRep_intRange (Nat.zero_le _) hr
  | case21 n vals a b iha ihb =>
      -- bvor
      intro ρ hv
      have hx := natRange_reduce (n := n) (iha ρ hv)
      have hy := natRange_reduce (n := n) (ihb ρ hv)
      have hr := orRange_sound (a.eval ρ) (b.eval ρ) _ _ _ _ hx.1 hx.2 hy.1 hy.2
      simp only [reprRange, Idx.eval]
      exact holdsRep_intRange hr.1 hr.2
  | case22 n vals a b iha ihb =>
      -- bvurem
      intro ρ hv
      have hx := natRange_reduce (n := n) (iha ρ hv)
      have hy := natRange_reduce (n := n) (ihb ρ hv)
      have hr := uremRange_sound (a.eval ρ) (b.eval ρ) _ _ _ hx.2 hy.1 hy.2
      simp only [reprRange, Idx.eval]
      exact holdsRep_intRange (Nat.zero_le _) hr
  | case23 n vals a b iha ihb =>
      -- bvudiv
      intro ρ hv
      have hx := natRange_reduce (n := n) (iha ρ hv)
      have hy := natRange_reduce (n := n) (ihb ρ hv)
      have hr := udivRange_sound (a.eval ρ) (b.eval ρ) _ _ _ _ hx.1 hx.2 hy.1 hy.2
      simp only [reprRange, Idx.eval]
      exact holdsRep_intRange hr.1 hr.2
  | case24 n vals a s iha =>
      -- bvlshr by a numeral
      intro ρ hv
      have hx := natRange_reduce (n := n) (iha ρ hv)
      have hr := lshrRange_sound (a.eval ρ) s.toNat _ _ hx.1 hx.2
      simp only [reprRange, Idx.eval]
      exact holdsRep_intRange (by simpa [BitVec.ushiftRight_eq'] using hr.1)
        (by simpa [BitVec.ushiftRight_eq'] using hr.2)
  | case25 n vals a b hb =>
      intro ρ _
      rw [reprRange.eq_20 vals a b hb]
      exact holdsRep_full _
  | case26 n vals a s iha =>
      -- bvshl by a numeral
      intro ρ hv
      have hx := natRange_reduce (n := n) (iha ρ hv)
      have hr := shlRange_sound (a.eval ρ) s.toNat _ _ hx.1 hx.2
      simp only [reprRange, Idx.eval]
      exact holdsRep_intRange (by simpa [BitVec.shiftLeft_eq'] using hr.1)
        (by simpa [BitVec.shiftLeft_eq'] using hr.2)
  | case27 n vals a b hb =>
      intro ρ _
      rw [reprRange.eq_22 vals a b hb]
      exact holdsRep_full _

/-- **`unsignedRange` is sound**: it bounds the unsigned value, and its lower
bound is nonnegative. -/
theorem unsignedRange_sound {n : Nat} (vals : Values n) (ρ : IEnv n) (hv : ValuesHold vals ρ)
    (e : Idx n) :
    0 ≤ (unsignedRange vals e).1 ∧ (unsignedRange vals e).1 ≤ (e.eval ρ).toNat ∧
      ((e.eval ρ).toNat : Int) ≤ (unsignedRange vals e).2 :=
  reduce_sound (reprRange_sound vals ρ hv e)

/-! ## The range tables of the two passes -/

/-- The table of the signed pass (`DiffDecider.hh:340-341`, `sgn = 1`):
`reprRange` for every key. The ranges bound representatives (`RepHold`), not
a `toNat` or `toInt` reading; the `signed` flag is set because the pass is
the signed one, and `RepHold` does not read it. -/
def reprRanges {n : Nat} (vals : Values n) : Ranges n :=
  fun a => some ⟨true, (reprRange vals a).1, (reprRange vals a).2⟩

/-- The table of the unsigned pass (`sgn = 0`): `unsignedRange` for every
key, read by `toNat`. -/
def unsignedRanges {n : Nat} (vals : Values n) : Ranges n :=
  fun a => some ⟨false, (unsignedRange vals a).1, (unsignedRange vals a).2⟩

/-- **The signed table holds** in every model of the layout values. -/
theorem repHold_reprRanges {n : Nat} (vals : Values n) (ρ : IEnv n) (hv : ValuesHold vals ρ) :
    RepHold (reprRanges vals) ρ := by
  intro a r h
  simp only [reprRanges, Option.some.injEq] at h
  subst h
  exact reprRange_sound vals ρ hv a

/-- **The unsigned table holds** in every model of the layout values. -/
theorem rangesHold_unsignedRanges {n : Nat} (vals : Values n) (ρ : IEnv n)
    (hv : ValuesHold vals ρ) : RangesHold (unsignedRanges vals) ρ := by
  intro a r h
  simp only [unsignedRanges, Option.some.injEq] at h
  subst h
  have := unsignedRange_sound vals ρ hv a
  exact ⟨by simp [Range.read]; omega, by simp [Range.read]; omega⟩

/-! ## The decider with the structural ranges -/

/-- **The pair test of `DiffDecider::test`** (`DiffDecider.hh:334-362`): a
certificate with the unsigned ranges or with the representative ranges. -/
def ReprApart {n : Nat} (vals : Values n) (x y : Lin n) : Prop :=
  DiffApart (unsignedRanges vals) x y ∨ DiffApart (reprRanges vals) x y

/-- **The pair test is sound** where the layout values hold; no range
hypothesis. -/
theorem reprApart_sound {n : Nat} (vals : Values n) (x y : Lin n) (h : ReprApart vals x y)
    (ρ : IEnv n) (hv : ValuesHold vals ρ) : x.eval ρ ≠ y.eval ρ := by
  rcases h with h | h
  · exact diffApart_sound _ x y h ρ (rangesHold_unsignedRanges vals ρ hv)
  · exact diffApart_sound_rep _ x y h ρ (repHold_reprRanges vals ρ hv)

/-- **The leaf-wise decider with conditions, with the structural ranges**
(`decide()`, `DiffDecider.hh:104-157`, one premise level): the unsplit forms
pass the pair test, or every feasible pair of leaves does. Each pair may pass
with either table, as in `test()`. -/
def NeverByRepr {n : Nat} (cap : Nat) (vals : Values n) (a b : Idx n) : Prop :=
  ReprApart vals (lin vals a) (lin vals b) ∨
    ∀ x ∈ leavesC cap vals a, ∀ y ∈ leavesC cap vals b, compat x.2 y.2 = true →
      ReprApart vals x.1 y.1

/-- **The leaf-wise decider with the structural ranges is sound** where the
layout values hold; no range hypothesis. -/
theorem neverByRepr_sound {n : Nat} (cap : Nat) (vals : Values n) (a b : Idx n)
    (h : NeverByRepr cap vals a b) (ρ : IEnv n) (hv : ValuesHold vals ρ) :
    a.eval ρ ≠ b.eval ρ :=
  neverByFeasible_sound_by (ReprApart vals) cap vals a b ρ hv
    (fun x y h => reprApart_sound vals x y h ρ hv) h

/-- One table suffices: `NeverByFeasible` with the unsigned table gives
`NeverByRepr`. -/
theorem neverByRepr_of_unsigned {n : Nat} (cap : Nat) (vals : Values n) (a b : Idx n)
    (h : NeverByFeasible (unsignedRanges vals) cap vals a b) : NeverByRepr cap vals a b := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr fun x hx y hy hc => Or.inl (h x hx y hy hc)

/-- One table suffices: `NeverByFeasible` with the representative table gives
`NeverByRepr`. -/
theorem neverByRepr_of_repr {n : Nat} (cap : Nat) (vals : Values n) (a b : Idx n)
    (h : NeverByFeasible (reprRanges vals) cap vals a b) : NeverByRepr cap vals a b := by
  rcases h with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr fun x hx y hy hc => Or.inr (h x hx y hy hc)

end SeaM.Boundary.Linear.BvRange

namespace SeaM.Boundary.Ackermann
open SeaM.Boundary.Linear SeaM.Boundary.Linear.BvRange

/-- **The difference decider with its structural ranges discharges
`Covered`, with no range hypothesis.** The unsplit forms or every feasible
pair of leaves pass the decider's pair test with the ranges of `reprRange`
(`NeverByRepr`), under layout values that hold in every model of the query.
This is the C++ decider's NEVER at the `w`-bit read indices (sea-mlir
cfe9cc3, `include/sea/Expr/Ackermann.hh:834-837`); with no layout values
(`vals = fun _ => none`) `ValuesHold` is trivial. -/
theorem never_of_leafDiffRepr {n : Nat} {S V : Type} (R : Nat → Read n S V)
    (φ : S → (Nat → V) → Prop) (env : S → (Nat → V) → IEnv n) (vals : Values n)
    (hvals : ∀ σ ν, φ σ ν → ValuesHold vals (env σ ν)) (cap : Nat) (k l : Nat)
    (ik il : Idx n)
    (hk : ∀ σ ν, (R k).idx σ ν = ik.eval (env σ ν))
    (hl : ∀ σ ν, (R l).idx σ ν = il.eval (env σ ν))
    (h : NeverByRepr cap vals ik il) :
    ∀ σ ν, φ σ ν → (R k).idx σ ν ≠ (R l).idx σ ν := by
  intro σ ν hφ
  rw [hk, hl]
  exact neverByRepr_sound cap vals ik il h _ (hvals σ ν hφ)

end SeaM.Boundary.Ackermann
