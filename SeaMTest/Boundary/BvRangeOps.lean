-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.BvRange

/-! Examples and negative controls for the operators of `reprRange` beyond
the linear ones (`SeaM.Boundary.Linear.BvRange`, sea-mlir cfe9cc3
`BvRanges::repr`, `include/sea/Expr/BvRange.hh:195-298`).

The examples are pairs of `unittests/DiffDecider/DiffDeciderTest.cpp`
(`testShapes`, `:146-232`) at the same 64-bit width, the narrowed read of
`Ackermannizer::lower` (`include/sea/Expr/Ackermann.hh:834-836`: a narrowed
read's `w`-bit index is `base + zext(low)`), and a Lean-only sext pair (the
C++ sext pairs need the congruence and the interval together, which Lean has
no executable check for). Each pair is NEVER in Lean with no range hypothesis
(`neverByRepr_sound`). For the narrowed read, the same check fails with the
zext read as an atom, as before the operators were modelled. The C++ sibling
of each C++ pair can be equal, and Lean shows a model where it is.

Each negative control takes a plausible wrong rule for one operator, written
as a function of the operands' unsigned ranges, applies it to operands whose
ranges are real intervals (`[c, c + 1]`, narrower than `2^w`), and shows a
model where its interval holds no representative of the value: zext read
signed, sext read unsigned, concat with the parts swapped, extract without
the shift by `l`, bvand bounded below by the smaller operand, bvor bounded
by the larger operand, urem by `0` bounded by `d - 1`, udiv by `0` read as
`0`, and shifts by at least `w` read modulo `w`. -/
namespace SeaMTest.BvRangeOps
open SeaM.Boundary.Linear SeaM.Boundary.Linear.BvRange

def none64 : Values 64 := fun _ => none

theorem none64_holds (ρ : IEnv 64) : ValuesHold none64 ρ := by intro a v h; cases h

/-! ## The narrowed read

`p + zext(b)` against `p + 256` at 64 bits, `b` an 8-bit term: the narrowed
index of `Ackermann.hh:834-836` against a read 256 bytes on. The zext lies in
`[0, 255]`, the difference in `[-256, -1]`: never equal. With `zext(b)` an
atom of the full 64-bit range the interval holds `0`. -/

def p : Idx 64 := .atom 0
def b1 : Idx 8 := .atom 1
def b2 : Idx 8 := .atom 2

def narrow : Idx 64 := .add p (.zext 8 b1)
def narrowFar : Idx 64 := .add p (.num 256)

example : reprRange none64 (.zext 8 b1 : Idx 64) = (0, 255) := by decide
example : intervalCheck (unsignedRanges none64) (lin none64 narrow) (lin none64 narrowFar) =
    true := by decide

theorem narrow_never : NeverByRepr 4 none64 narrow narrowFar :=
  Or.inl (Or.inl (intervalCheck_cert _ _ _ (by decide)))

/-- End to end, with no range hypothesis. -/
example (ρ : IEnv 64) : narrow.eval ρ ≠ narrowFar.eval ρ :=
  neverByRepr_sound 4 none64 _ _ narrow_never ρ (none64_holds ρ)

/-- The zext read as an atom: the full range, and the check fails. -/
example : intervalCheck (unsignedRanges none64) (lin none64 (.add p (.atom 3)))
    (lin none64 narrowFar) = false := by decide

/-- `p + 255` can be equal (`b = 255`). -/
example : narrow.eval { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ _ => 255 } =
    (Idx.add p (.num 255) : Idx 64).eval
      { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ _ => 255 } := by decide

/-! ## `interval-zext` (`DiffDeciderTest.cpp:157-162`)

`p + zext(b1) + 1` against `p + zext(b2) + 300`; the sibling `+ 200` is equal
at `b1 = 199`, `b2 = 0`. -/

def zx1 : Idx 64 := .add (.add p (.zext 8 b1)) (.num 1)
def zx2 : Idx 64 := .add (.add p (.zext 8 b2)) (.num 300)
def zx3 : Idx 64 := .add (.add p (.zext 8 b2)) (.num 200)

theorem zext_never : NeverByRepr 4 none64 zx1 zx2 :=
  Or.inl (Or.inl (intervalCheck_cert _ _ _ (by decide)))

def ρzx : IEnv 64 :=
  { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ a => if a = 1 then 199 else 0 }

example : zx1.eval ρzx = zx3.eval ρzx := by decide

/-! ## `interval-mask` (`DiffDeciderTest.cpp:163-167`)

`p + (x & 0xf0)` against `p + (y & 0xf) + 0x100`; the sibling `+ 0x50` is
equal at `x = 0x50`, `y = 0`. -/

def x : Idx 64 := .atom 4
def y : Idx 64 := .atom 5

def mk1 : Idx 64 := .add p (.and x (.num 0xf0))
def mk2 : Idx 64 := .add (.add p (.and y (.num 0xf))) (.num 0x100)
def mk3 : Idx 64 := .add (.add p (.and y (.num 0xf))) (.num 0x50)

example : reprRange none64 (.and x (.num 0xf0)) = (0, 0xf0) := by decide

theorem mask_never : NeverByRepr 4 none64 mk1 mk2 :=
  Or.inl (Or.inl (intervalCheck_cert _ _ _ (by decide)))

-- `wide := 0`: no term here has an operand of another width.
def ρmk : IEnv 64 :=
  { atoms := fun a => if a = 4 then 0x50 else 0, conds := fun _ => true, wide := fun _ _ => 0 }

example : mk1.eval ρmk = mk3.eval ρmk := by decide

/-! ## `interval-urem-lshr` (`DiffDeciderTest.cpp:168-177`)

`p + (x urem 16)` against `p + zext(concat(b1, b2) >> 4) + 16`: the urem lies in
`[0, 15]`, the other side's offset in `[16, 16 + 4095]`. This composes four
rules: `concat` of two 8-bit parts, `bvlshr` by a numeral at 16 bits, `zext`
to 64 bits, and `bvurem`. The sibling `+ 15` is equal at `x = 15` and
`b1 = b2 = 0`. -/

def cc : Idx 16 := .lshr (.concat 8 8 b1 b2) (.num 4)
def ur1 : Idx 64 := .add p (.urem x (.num 16))
def ur2 : Idx 64 := .add (.add p (.zext 16 cc)) (.num 16)
def ur3 : Idx 64 := .add (.add p (.zext 16 cc)) (.num 15)

example : reprRange (fun _ => none) (.concat 8 8 b1 b2 : Idx 16) = (0, 65535) := by decide
example : reprRange (fun _ => none) cc = (0, 4095) := by decide
example : reprRange none64 (.urem x (.num 16)) = (0, 15) := by decide

theorem urem_lshr_never : NeverByRepr 4 none64 ur1 ur2 :=
  Or.inl (Or.inl (intervalCheck_cert _ _ _ (by decide)))

/-- `x = 15`, and the 8-bit `b1 = b2 = 0`. -/
def ρur : IEnv 64 :=
  { atoms := fun a => if a = 4 then 15 else 0, conds := fun _ => true, wide := fun _ _ => 0 }

example : ur1.eval ρur = ur3.eval ρur := by decide

/-! ## `layout-interval` (`DiffDeciderTest.cpp:224-229`)

`oa + zext(b1)` against `ob + zext(b2)` with the layout `oa = 0x1000`,
`ob = 0x2000`: the difference lies in `[-0x10ff, -0xf01]`. The sibling
`ob + zext(b2) - 0xf80` is equal at `b1 = 0x80`, `b2 = 0`. -/

def oa : Idx 64 := .atom 6
def ob : Idx 64 := .atom 7
def layout : Values 64 := fun a => if a = 6 then some 0x1000 else if a = 7 then some 0x2000 else none

def ly1 : Idx 64 := .add oa (.zext 8 b1)
def ly2 : Idx 64 := .add ob (.zext 8 b2)
def ly3 : Idx 64 := .sub (.add ob (.zext 8 b2)) (.num 0xf80)

theorem layout_never : NeverByRepr 4 layout ly1 ly2 :=
  Or.inl (Or.inl (intervalCheck_cert _ _ _ (by decide)))

example (ρ : IEnv 64) (hv : ValuesHold layout ρ) : ly1.eval ρ ≠ ly2.eval ρ :=
  neverByRepr_sound 4 layout _ _ layout_never ρ hv

def ρly : IEnv 64 :=
  { atoms := fun a => if a = 6 then 0x1000 else if a = 7 then 0x2000 else 0,
    conds := fun _ => true, wide := fun _ a => if a = 1 then 0x80 else 0 }

example : ly1.eval ρly = ly3.eval ρly := by decide

/-! ## A sign extension in the signed pass

`o + sext(i)` against `o + 200` at 16 bits, `i` an 8-bit term. The sext's
representative is the signed value of `i`, in `[-128, 127]`; the difference
lies in `[-328, -73]`: never equal, by the representative table. The unsigned
range of the sext is the full `[0, 65535]`, and the unsigned pass keeps the
pair. The sibling `o + 65535` is equal at `i = -1`. -/

def none16 : Values 16 := fun _ => none
def o : Idx 16 := .atom 0
def i8 : Idx 8 := .atom 1

def sx1 : Idx 16 := .add o (.sext 8 i8)
def sx2 : Idx 16 := .add o (.num 200)

example : reprRange none16 (.sext 8 i8 : Idx 16) = (-128, 127) := by decide
example : unsignedRange none16 (.sext 8 i8 : Idx 16) = (0, 65535) := by decide
example : intervalCheck (unsignedRanges none16) (lin none16 sx1) (lin none16 sx2) = false := by
  decide

theorem sext_never : NeverByRepr 4 none16 sx1 sx2 :=
  Or.inl (Or.inr (intervalCheck_cert _ _ _ (by decide)))

def ρsx : IEnv 16 := { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ _ => 255 }

example : sx1.eval ρsx = (Idx.add o (.num 65535) : Idx 16).eval ρsx := by decide

/-! ## Negative controls

`missesAll r v`: no integer of `r` represents `v`, so `HoldsRep r v` fails
(`not_holdsRep_of_missesAll`). Each operand is `(t & 1) + c`, with the range
`[c, c + 1]`; in the model `ρ4` / `ρ8` every atom is `0`, so its value is
`c`. -/

/-- No integer of `[lo, hi]` agrees with `v` modulo `2^n`. -/
def missesAll {n : Nat} (r : Int × Int) (v : BitVec n) : Bool :=
  (List.range (r.2 - r.1 + 1).toNat).all fun i => BitVec.ofInt n (r.1 + i) != v

theorem not_holdsRep_of_missesAll {n : Nat} (r : Int × Int) (v : BitVec n)
    (h : missesAll r v = true) : ¬ HoldsRep r v := by
  rintro ⟨x, hx, h₁, h₂⟩
  simp only [missesAll, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  have := h (x - r.1).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), show r.1 + (x - r.1) = x by omega] at this
  exact this hx

def none4 : Values 4 := fun _ => none
def none8 : Values 8 := fun _ => none
/-- Every atom `0`, at every width. -/
def ρ4 : IEnv 4 := { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ _ => 0 }
def ρ8 : IEnv 8 := { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ _ => 0 }

/-- `(t & 1) + c` at 4 bits: the range `[c, c + 1]`. -/
def iv4 (c : BitVec 4) : Idx 4 := .add (.and (.atom 9) (.num 1)) (.num c)
/-- `(t & 1) + c` at 8 bits: the range `[c, c + 1]`. -/
def iv8 (c : BitVec 8) : Idx 8 := .add (.and (.atom 9) (.num 1)) (.num c)

/-- The operand's unsigned range as natural numbers, as the rules read it. -/
def ur {n : Nat} (a : Idx n) : Nat × Nat := natRange (unsignedRange (fun _ => none) a)

/-! ### zext read signed

`zext(x)` to 8 bits for a 4-bit `x ∈ [8, 9]`. Reading the operand signed (the
sext rule) gives `[-8, -7]`, which is `{248, 249}` modulo `256`; the value is
`8`. -/

def tZext : Idx 8 := .zext 4 (iv4 8)
def zextSigned (r : Nat × Nat) : Int × Int := sextRange 4 r.1 r.2

example : ur (iv4 8) = (8, 9) := by decide
example : reprRange none8 tZext = (8, 9) := by decide
example : tZext.eval ρ8 = 8#8 := by decide
example : zextSigned (ur (iv4 8)) = (-8, -7) := by decide
example : ¬ HoldsRep (zextSigned (ur (iv4 8))) (tZext.eval ρ8) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### sext read unsigned

`sext(x)` to 8 bits for the same `x`: `248` in the model. Reading the operand
unsigned (the zext rule) gives `[8, 9]`. -/

def tSext : Idx 8 := .sext 4 (iv4 8)
def sextUnsigned (r : Nat × Nat) : Int × Int := intRange r

example : reprRange none8 tSext = (-8, -7) := by decide
example : tSext.eval ρ8 = 248#8 := by decide
example : ¬ HoldsRep (sextUnsigned (ur (iv4 8))) (tSext.eval ρ8) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### concat with the parts swapped

`concat(x, y)` of 4-bit `x ∈ [1, 2]`, `y ∈ [2, 3]`: the first operand is the
high part, the range is `[0x12, 0x23]`, and the model's value is `0x12`.
Taking the second as the high part gives `[0x21, 0x32]`. -/

def tConcat : Idx 8 := .concat 4 4 (iv4 1) (iv4 2)
def concatSwapped (x y : Nat × Nat) : Int × Int := intRange (y.1 * 2 ^ 4 + x.1, y.2 * 2 ^ 4 + x.2)

example : reprRange none8 tConcat = (0x12, 0x23) := by decide
example : tConcat.eval ρ8 = 0x12#8 := by decide
example : ¬ HoldsRep (concatSwapped (ur (iv4 1)) (ur (iv4 2))) (tConcat.eval ρ8) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### extract without the shift by `l`

Bits `[7, 4]` of an 8-bit `x ∈ [32, 33]` are `2`. Bounding them by the
operand's range (below `2^(h+1)`, but not divided by `2^l`) gives `[32, 33]`,
which is `{0, 1}` modulo `16`. -/

def tExtract : Idx 4 := .extract 8 7 4 (iv8 0x20)
def extractNoShift (h : Nat) (r : Nat × Nat) : Int × Int :=
  if r.2 < 2 ^ (h + 1) then intRange r else full 4

example : reprRange none4 tExtract = (2, 2) := by decide
example : tExtract.eval ρ4 = 2#4 := by decide
example : ¬ HoldsRep (extractNoShift 7 (ur (iv8 0x20))) (tExtract.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### bvand bounded below by the smaller operand

`x & y` for `x ∈ [2, 3]`, `y ∈ [4, 5]`: `2 & 4 = 0` in the model. The C++
rule gives `[0, 3]`. A rule that keeps the smaller lower bound gives
`[2, 3]`. -/

def tAnd : Idx 4 := .and (iv4 2) (iv4 4)
def andMinLo (x y : Nat × Nat) : Int × Int := intRange (min x.1 y.1, min x.2 y.2)

example : reprRange none4 tAnd = (0, 3) := by decide
example : tAnd.eval ρ4 = 0#4 := by decide
example : ¬ HoldsRep (andMinLo (ur (iv4 2)) (ur (iv4 4))) (tAnd.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### bvor bounded by the larger operand

`x | y` for `x ∈ [4, 5]`, `y ∈ [2, 3]`: `4 | 2 = 6`, above both operands.
The bound `[max lo, max hi] = [4, 5]` misses it; the C++ rule gives
`[4, 2^3 - 1]`. -/

def tOr : Idx 4 := .or (iv4 4) (iv4 2)
def orMax (x y : Nat × Nat) : Int × Int := intRange (max x.1 y.1, max x.2 y.2)

example : reprRange none4 tOr = (4, 7) := by decide
example : tOr.eval ρ4 = 6#4 := by decide
example : ¬ HoldsRep (orMax (ur (iv4 4)) (ur (iv4 2))) (tOr.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### urem by `0` bounded by `d - 1`

SMT-LIB gives `x urem 0 = x`: `4` in the model, for `x ∈ [4, 5]`. A rule
that bounds `x urem d` by `d - 1` also for `d = 0` (as if the result were
`0`) gives `[0, 0]`. The divisor is the point `0` (the case the rule gets
wrong); the dividend is an interval. -/

def tUrem : Idx 4 := .urem (iv4 4) (.num 0)
def uremAlways (x d : Nat × Nat) : Int × Int := intRange (0, min x.2 (d.2 - 1))

example : reprRange none4 tUrem = (0, 5) := by decide
example : tUrem.eval ρ4 = 4#4 := by decide
example : ¬ HoldsRep (uremAlways (ur (iv4 4)) (ur (.num 0 : Idx 4))) (tUrem.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### udiv by `0` read as `0`

SMT-LIB gives `x udiv 0 = ~0` (`smtUDiv`; Lean's `/` gives `0`): `15` at 4
bits. The C++ rule gives the full range; one that reads the quotient by `0`
as `0`, so at most `x`, gives `[0, 5]` for `x ∈ [4, 5]`. -/

def tUdiv : Idx 4 := .udiv (iv4 4) (.num 0)
def udivAsZero (x d : Nat × Nat) : Int × Int :=
  if d.1 = 0 then intRange (0, x.2) else intRange (x.1 / d.2, x.2 / d.1)

example : reprRange none4 tUdiv = (0, 15) := by decide
example : tUdiv.eval ρ4 = 15#4 := by decide
example : ¬ HoldsRep (udivAsZero (ur (iv4 4)) (ur (.num 0 : Idx 4))) (tUdiv.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-! ### Shifts by at least `w` read modulo `w`

SMT-LIB gives `0` for a shift by at least `w`. A rule that shifts by
`s mod w` (the hardware reading) gives, at 4 bits and `s = 4`, `[8, 9]` for
`x >> s` with `x ∈ [8, 9]` and `[1, 2]` for `x << s` with `x ∈ [1, 2]`. -/

def tLshr : Idx 4 := .lshr (iv4 8) (.num 4)
def tShl : Idx 4 := .shl (iv4 1) (.num 4)
def lshrMod (s : Nat) (x : Nat × Nat) : Int × Int := intRange (lshrRange 4 (s % 4) x.1 x.2)
def shlMod (s : Nat) (x : Nat × Nat) : Int × Int := intRange (shlRange 4 (s % 4) x.1 x.2)

example : reprRange none4 tLshr = (0, 0) := by decide
example : tLshr.eval ρ4 = 0#4 := by decide
example : lshrMod 4 (ur (iv4 8)) = (8, 9) := by decide
example : ¬ HoldsRep (lshrMod 4 (ur (iv4 8))) (tLshr.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

example : reprRange none4 tShl = (0, 0) := by decide
example : tShl.eval ρ4 = 0#4 := by decide
example : shlMod 4 (ur (iv4 1)) = (1, 2) := by decide
example : ¬ HoldsRep (shlMod 4 (ur (iv4 1))) (tShl.eval ρ4) :=
  not_holdsRep_of_missesAll _ _ (by decide)

/-- A shift by a term that is not a numeral: the full range (`BvRange.hh:339`). -/
example : reprRange none4 (.lshr (.num 8) (.atom 0)) = (0, 15) := by decide

end SeaMTest.BvRangeOps
