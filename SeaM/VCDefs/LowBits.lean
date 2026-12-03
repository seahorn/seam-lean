-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! # The low `k` bits of a bit-vector term (`LowBits`)

sea-mlir `include/sea/Expr/LowBits.hh` (`LowBits::of` `:48-61`, `build`
`:117-177`, `hasArith` `:83-104`), used by `--narrow-offsets`
(`docs/design/Ackermann.md`, "Narrowed offsets"). Line numbers are at
sea-mlir cfe9cc3.

`LowBits::of(e, k)` builds a `k`-bit term equal to `extract(k-1, 0, e)`. It
rebuilds the arithmetic at `k` bits from truncated operands instead of
extracting the low bits of a `w`-bit result. `BE` mirrors the operators the
C++ inspects and `BE.lowBits` mirrors `build` case by case. The main result
is `BE.lowBits_eval`: the rebuilt term has the value `setWidth k` of the
original term, for every environment, every term and every `k`.

The section "Per-operator identities" states the identity behind each case
on `BitVec` directly: `low_add`, `low_sub`, `low_mul`, `low_neg`, `low_and`,
`low_or`, `low_xor`, `low_not`, `low_ite`, `low_shl_ge`, `low_shl_lt`,
`low_zext_ge`, `low_zext_lt`, `low_sext_ge`, `low_sext_lt`,
`low_concat_ge`, `low_concat_lt`, `low_extract_zero`, `low_extract`,
`low_num`, and `low_cut` for the fallback.

Differences from the C++:
* The C++ asserts `0 < k ≤ width(e)` (`LowBits.hh:50`). `lowBits` is total:
  for `k > w` it returns the fallback `extract`, which `Lean`'s `extractLsb'`
  zero-extends. So `lowBits_eval` holds for every `k`, also outside the
  C++ precondition.
* `+`, `-`, `*`, bitwise and, or, xor and `concat` are binary here. The C++
  takes n-ary `bvadd`, `bvsub`, `bvmul`, `bvand`, `bvor`, `bvxor` and maps
  `of(·, k)` over every argument (`:121-138`). An n-ary node is the left
  fold of the binary one, so its case follows from the binary identity by
  induction on the arguments. A `concat` of more than two arguments falls
  back to `extract` in the C++ (`arity() == 2`, `:161`).
* A width of `0` means "unknown" in the C++ (`width`, `:64-79`), and the
  extension and concat cases fall back to `extract` then (`:155`, `:164`).
  Here every term has a known width; the model keeps the same test on a
  width of `0`, which only selects the fallback, so it changes no value.
* Every operator the C++ does not rebuild (`bvlshr`, `bvashr`, `bvudiv`,
  `bvurem`, a shift by a non-numeral, ...) is `BE.op`: an uninterpreted
  binary function. Its case is the fallback `extract(k-1, 0, e)`, correct
  for any function (`low_cut`).
* Memoization (`m_memo`, `m_widths`, `m_arith`) is not modelled: it does not
  change the term built. -/
namespace SeaM.VCDefs

/-- A bit-vector term, indexed by its width. The operators are the ones
`LowBits::build` distinguishes. `ite` reads a Boolean condition variable.
`op f a b` is any other binary operator (uninterpreted). `extract lo len x`
is bits `[lo, lo + len)` of `x`, the C++ `extract(lo + len - 1, lo, x)`. -/
inductive BE : Nat → Type where
  | var (w : Nat) (i : Nat) : BE w
  | num {w : Nat} (v : BitVec w) : BE w
  | add {w : Nat} (a b : BE w) : BE w
  | sub {w : Nat} (a b : BE w) : BE w
  | mul {w : Nat} (a b : BE w) : BE w
  | neg {w : Nat} (a : BE w) : BE w
  | and {w : Nat} (a b : BE w) : BE w
  | or {w : Nat} (a b : BE w) : BE w
  | xor {w : Nat} (a b : BE w) : BE w
  | not {w : Nat} (a : BE w) : BE w
  | ite {w : Nat} (c : Nat) (a b : BE w) : BE w
  | shl {w : Nat} (a s : BE w) : BE w
  | op {w : Nat} (f : Nat) (a b : BE w) : BE w
  | zext {v : Nat} (x : BE v) (w : Nat) : BE w
  | sext {v : Nat} (x : BE v) (w : Nat) : BE w
  | concat {a b : Nat} (hi : BE a) (lo : BE b) : BE (a + b)
  | extract {v : Nat} (lo len : Nat) (x : BE v) : BE len

/-- Values of the variables, the ite conditions and the other operators. -/
structure BEnv where
  vars : (w : Nat) → Nat → BitVec w
  conds : Nat → Bool
  ops : (w : Nat) → Nat → BitVec w → BitVec w → BitVec w

/-- SMT-LIB semantics of the operators. `bvshl` shifts by the unsigned value
of its second argument. -/
def BE.eval (ρ : BEnv) : {w : Nat} → BE w → BitVec w
  | _, .var w i => ρ.vars w i
  | _, .num v => v
  | _, .add a b => a.eval ρ + b.eval ρ
  | _, .sub a b => a.eval ρ - b.eval ρ
  | _, .mul a b => a.eval ρ * b.eval ρ
  | _, .neg a => -a.eval ρ
  | _, .and a b => a.eval ρ &&& b.eval ρ
  | _, .or a b => a.eval ρ ||| b.eval ρ
  | _, .xor a b => a.eval ρ ^^^ b.eval ρ
  | _, .not a => ~~~a.eval ρ
  | _, .ite c a b => if ρ.conds c then a.eval ρ else b.eval ρ
  | _, .shl a s => a.eval ρ <<< (s.eval ρ).toNat
  | w, .op f a b => ρ.ops w f (a.eval ρ) (b.eval ρ)
  | _, .zext x w => (x.eval ρ).setWidth w
  | _, .sext x w => (x.eval ρ).signExtend w
  | _, .concat hi lo => hi.eval ρ ++ lo.eval ρ
  | _, .extract lo len x => (x.eval ρ).extractLsb' lo len

/-- `LowBits::hasArith` (`LowBits.hh:83-104`): arithmetic (`+ - *`, `bvneg`)
below the operators `lowBits` pushes through. -/
def BE.hasArith : {w : Nat} → BE w → Bool
  | _, .add .. | _, .sub .. | _, .mul .. | _, .neg .. => true
  | _, .and a b | _, .or a b | _, .xor a b | _, .shl a b => a.hasArith || b.hasArith
  | _, .not a => a.hasArith
  | _, .concat a b => a.hasArith || b.hasArith
  | _, .ite _ a b => a.hasArith || b.hasArith
  | _, .zext x _ | _, .sext x _ => x.hasArith
  | _, .extract _ _ x => x.hasArith
  | _, _ => false

/-- The fallback `cut(e, k) = extract(k-1, 0, e)` (`LowBits.hh:115`). -/
def BE.cut {w : Nat} (e : BE w) (k : Nat) : BE k := .extract 0 k e

/-- Change the width index along an equation (no change of value). -/
def BE.cast {v w : Nat} (h : v = w) (e : BE v) : BE w := h ▸ e

/-- `LowBits::of` and `build` (`LowBits.hh:48-61`, `:117-177`). A numeral
becomes its value modulo `2^k`. `+ - *` and `bvneg` are rebuilt from the
truncated operands; and, or, xor, not and ite only when the term holds
arithmetic. A shift by a numeral `s` is `0` for `s ≥ k`, the operand for
`s = 0`, else the truncated shift. `zext`/`sext` of an operand of width at
least `k` are its low bits, else the extension to `k` bits. `concat(h, l)` is
`l`'s low bits if `l` has at least `k` bits, else `concat(low_{k-|l|}(h), l)`.
`extract` at bit `0` is the operand's low bits, else the `k`-bit window at the
same low bit. Everything else is the fallback `extract`. -/
def BE.lowBits : {w : Nat} → BE w → (k : Nat) → BE k
  | w, e, k =>
    if h : w = k then e.cast h
    else if k ≤ w then
      match e with
      | .num v => .num (BitVec.ofNat k v.toNat)
      | .add a b => .add (a.lowBits k) (b.lowBits k)
      | .sub a b => .sub (a.lowBits k) (b.lowBits k)
      | .mul a b => .mul (a.lowBits k) (b.lowBits k)
      | .neg a => .neg (a.lowBits k)
      | .and a b =>
          if (BE.and a b).hasArith then .and (a.lowBits k) (b.lowBits k) else (BE.and a b).cut k
      | .or a b =>
          if (BE.or a b).hasArith then .or (a.lowBits k) (b.lowBits k) else (BE.or a b).cut k
      | .xor a b =>
          if (BE.xor a b).hasArith then .xor (a.lowBits k) (b.lowBits k) else (BE.xor a b).cut k
      | .not a => if (BE.not a).hasArith then .not (a.lowBits k) else (BE.not a).cut k
      | .ite c a b =>
          if (BE.ite c a b).hasArith then .ite c (a.lowBits k) (b.lowBits k)
          else (BE.ite c a b).cut k
      | .shl a (.num s) =>
          if k ≤ s.toNat then .num 0
          else if s.toNat = 0 then a.lowBits k
          else .shl (a.lowBits k) (.num (BitVec.ofNat k s.toNat))
      | .zext (v := v) x _ =>
          if v = 0 then (BE.zext x w).cut k
          else if k ≤ v then x.lowBits k else .zext x k
      | .sext (v := v) x _ =>
          if v = 0 then (BE.sext x w).cut k
          else if k ≤ v then x.lowBits k else .sext x k
      | .concat (a := wh) (b := wl) hi lo =>
          if wl = 0 ∨ wh = 0 then (BE.concat hi lo).cut k
          else if hk : k ≤ wl then lo.lowBits k
          else (BE.concat (hi.lowBits (k - wl)) lo).cast (by omega)
      | .extract lo _ x => if lo = 0 then x.lowBits k else .extract lo k x
      | e => e.cut k
    else e.cut k

/-! ## Per-operator identities

Each case of `lowBits` is one identity of `BitVec` arithmetic, `low_k(x) =
x.setWidth k` (`extract(k-1, 0, x)`), under `k ≤ w`. -/

section Identities
variable {w k : Nat}

/-- The fallback is exact: `extract(k-1, 0, x)` is the low `k` bits (any `k`). -/
theorem low_cut (x : BitVec w) : x.extractLsb' 0 k = x.setWidth k := by
  ext i hi; simp

theorem low_num (v : BitVec w) : BitVec.ofNat k v.toNat = v.setWidth k :=
  BitVec.ofNat_toNat _ _

theorem low_add (h : k ≤ w) (a b : BitVec w) :
    (a + b).setWidth k = a.setWidth k + b.setWidth k := BitVec.setWidth_add a b h

theorem low_neg (h : k ≤ w) (a : BitVec w) : (-a).setWidth k = -a.setWidth k :=
  BitVec.setWidth_neg_of_le h

theorem low_sub (h : k ≤ w) (a b : BitVec w) :
    (a - b).setWidth k = a.setWidth k - b.setWidth k := by
  rw [BitVec.sub_eq_add_neg, low_add h, low_neg h, ← BitVec.sub_eq_add_neg]

theorem low_mul (h : k ≤ w) (a b : BitVec w) :
    (a * b).setWidth k = a.setWidth k * b.setWidth k := BitVec.setWidth_mul a b h

theorem low_and (a b : BitVec w) : (a &&& b).setWidth k = a.setWidth k &&& b.setWidth k := by
  simp

theorem low_or (a b : BitVec w) : (a ||| b).setWidth k = a.setWidth k ||| b.setWidth k := by
  simp

theorem low_xor (a b : BitVec w) : (a ^^^ b).setWidth k = a.setWidth k ^^^ b.setWidth k := by
  simp

theorem low_not (h : k ≤ w) (a : BitVec w) : (~~~a).setWidth k = ~~~a.setWidth k :=
  BitVec.setWidth_not h

theorem low_ite (c : Bool) (a b : BitVec w) :
    (if c then a else b).setWidth k = if c then a.setWidth k else b.setWidth k := by
  split <;> rfl

/-- A shift by at least `k` leaves no low bit: `low_k(a << s) = 0`. -/
theorem low_shl_ge (a : BitVec w) {s : Nat} (hs : k ≤ s) : (a <<< s).setWidth k = 0 := by
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_shiftLeft]
  omega

/-- A shift by a numeral `s < k`: `low_k(a << s) = low_k(a) << s`, with the
shift amount written as a `k`-bit numeral. -/
theorem low_shl_lt (h : k ≤ w) (a : BitVec w) {s : Nat} (hs : s < k) :
    (a <<< s).setWidth k = a.setWidth k <<< (BitVec.ofNat k s).toNat := by
  have : s < 2 ^ k := Nat.lt_of_lt_of_le hs (Nat.le_of_lt (Nat.lt_two_pow_self))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, BitVec.setWidth_shiftLeft_of_le h]

theorem low_zext_ge {v : Nat} (h : k ≤ w) (x : BitVec v) :
    (x.setWidth w).setWidth k = x.setWidth k := BitVec.setWidth_setWidth_of_le x h

/-- For an operand narrower than `k` the `k`-bit extension `x.setWidth k` (the
same identity as `low_zext_ge`; no hypothesis on `v` is needed). -/
theorem low_zext_lt {v : Nat} (h : k ≤ w) (x : BitVec v) :
    (x.setWidth w).setWidth k = x.setWidth k := BitVec.setWidth_setWidth_of_le x h

/-- An operand of at least `k` bits: its low `k` bits. -/
theorem low_sext_ge {v : Nat} (h : k ≤ w) (hv : k ≤ v) (x : BitVec v) :
    (x.signExtend w).setWidth k = x.setWidth k := by
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  have h1 : i < w := by omega
  have h2 : i < v := by omega
  simp [h1, h2]

/-- An operand narrower than `k`: the sign extension to `k` bits. -/
theorem low_sext_lt {v : Nat} (h : k ≤ w) (x : BitVec v) :
    (x.signExtend w).setWidth k = x.signExtend k := by
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, BitVec.getElem_signExtend]
  have h1 : i < w := by omega
  simp only [h1, decide_true, Bool.true_and]
  split <;> simp_all [BitVec.getLsbD_eq_getElem]

theorem low_concat_ge {a b : Nat} (hi : BitVec a) (lo : BitVec b) (hk : k ≤ b) :
    (hi ++ lo).setWidth k = lo.setWidth k := by
  rw [BitVec.setWidth_append, dite_eq_left_of_eq_true (eq_true hk)]

/-- `l` narrower than `k`: `concat(low_{k-|l|}(h), l)`. -/
theorem low_concat_lt {a b : Nat} (hi : BitVec a) (lo : BitVec b) (hk : ¬ k ≤ b) :
    (hi ++ lo).setWidth k = (hi.setWidth (k - b) ++ lo).cast (by omega) := by
  rw [BitVec.setWidth_append, dite_eq_right_of_eq_false (eq_false hk)]

/-- `extract` at bit `0` with at least `k` bits: the operand's low bits. -/
theorem low_extract_zero {v len : Nat} (x : BitVec v) (hk : k ≤ len) :
    (x.extractLsb' 0 len).setWidth k = x.setWidth k := by
  rw [BitVec.setWidth_extractLsb'_of_le hk, low_cut]

/-- `extract` at bit `lo`: the `k`-bit window at `lo`. -/
theorem low_extract {v len : Nat} (lo : Nat) (x : BitVec v) (hk : k ≤ len) :
    (x.extractLsb' lo len).setWidth k = x.extractLsb' lo k :=
  BitVec.setWidth_extractLsb'_of_le hk

end Identities

theorem BE.eval_cast (ρ : BEnv) {v w : Nat} (h : v = w) (e : BE v) :
    (e.cast h).eval ρ = (e.eval ρ).cast h := by
  subst h; rfl

theorem BE.eval_cut (ρ : BEnv) {w : Nat} (e : BE w) (k : Nat) :
    (e.cut k).eval ρ = (e.eval ρ).setWidth k := by
  simp only [BE.cut, BE.eval, low_cut]

/-- **B1: `LowBits::of(e, k) = extract(k-1, 0, e)`** for every term, every
environment and every `k` (`LowBits.hh:8`). -/
theorem BE.lowBits_eval (ρ : BEnv) {w : Nat} (e : BE w) (k : Nat) :
    (e.lowBits k).eval ρ = (e.eval ρ).setWidth k := by
  induction e generalizing k
  all_goals
    unfold BE.lowBits
    split
    · rename_i h; subst h; simp [BE.eval_cast]
    split
    rotate_left
    · exact BE.eval_cut ..
    rename_i hne hk
  case var => exact BE.eval_cut ..
  case num v => simp only [BE.eval, low_num]
  case add a b iha ihb => simp only [BE.eval, iha, ihb, low_add hk]
  case sub a b iha ihb => simp only [BE.eval, iha, ihb, low_sub hk]
  case mul a b iha ihb => simp only [BE.eval, iha, ihb, low_mul hk]
  case neg a iha => simp only [BE.eval, iha, low_neg hk]
  case and a b iha ihb =>
    simp only; split
    · simp only [BE.eval, iha, ihb, low_and]
    · exact BE.eval_cut ..
  case or a b iha ihb =>
    simp only; split
    · simp only [BE.eval, iha, ihb, low_or]
    · exact BE.eval_cut ..
  case xor a b iha ihb =>
    simp only; split
    · simp only [BE.eval, iha, ihb, low_xor]
    · exact BE.eval_cut ..
  case not a iha =>
    simp only; split
    · simp only [BE.eval, iha, low_not hk]
    · exact BE.eval_cut ..
  case ite c a b iha ihb =>
    simp only; split
    · simp only [BE.eval, iha, ihb, low_ite]
    · exact BE.eval_cut ..
  case shl a s iha _ =>
    cases s with
    | num s =>
        simp only
        split
        · rename_i hs; simp only [BE.eval, low_shl_ge _ hs]
        · split
          · rename_i hs0; simp only [iha, BE.eval, hs0, BitVec.shiftLeft_zero]
          · rename_i hs _
            simp only [BE.eval, iha, low_shl_lt hk _ (Nat.lt_of_not_le hs)]
    | _ => exact BE.eval_cut ..
  case op => exact BE.eval_cut ..
  case zext v x _ ihx =>
    simp only; split
    · exact BE.eval_cut ..
    · split
      · simp only [BE.eval, ihx, low_zext_ge hk]
      · simp only [BE.eval, low_zext_lt hk]
  case sext v x _ ihx =>
    simp only; split
    · exact BE.eval_cut ..
    · split
      · rename_i hv; simp only [BE.eval, ihx, low_sext_ge hk hv]
      · simp only [BE.eval, low_sext_lt hk]
  case concat hi lo ihh ihl =>
    simp only; split
    · exact BE.eval_cut ..
    · split
      · rename_i hl; simp only [BE.eval, ihl, low_concat_ge _ _ hl]
      · rename_i hl
        simp only [BE.eval_cast, BE.eval, ihh, low_concat_lt _ _ hl]
  case extract lo len x ihx =>
    simp only; split
    · rename_i hlo; subst hlo
      simp only [BE.eval, ihx, low_extract_zero _ hk]
    · simp only [BE.eval, low_extract _ _ hk]

end SeaM.VCDefs
