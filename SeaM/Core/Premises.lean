-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Objects

/-! # Program premises: definitions (human-audit tier)

The C++ rewriter (sea-mlir `include/sea/Expr/SeaMRules.hh`, the premise bits
`PremASep`, `PremANull`, `PremANoWrap`) assumes three facts about the program:
A-SEP, A-NULL and A-NOWRAP. Its header says that A-INB ("every access lies in
its object") implies all three. Older Lean theorems assume A-INB (`rangeCond`)
together with `RegistryDisjoint` directly. This file states the three weaker
premises separately, so that a rule theorem can name the premise it actually
uses, as the C++ premise report does. It also states A-OWN, the ownership
premise of the C++ Ackermann lowering's ownership drop (not a rewriter
premise bit), which, with A-INB for one of the two accesses, separates
read/read pairs that A-SEP exempts.

The premises are about the accesses one execution makes. They are not
conditions on single expressions. The carrier has no environment: an access
set `S : Access n → Prop` is the set of accesses one execution makes, with
addresses already evaluated. Each semantic layer (expressions, pointer terms,
range operations) builds its own `S` from an execution.

Provenance is the syntactic view base of the access term (C++: an address
that normalizes to `bvadd(obj.k, off)` is "an access through provenance k").
It is a field of the access and is not derived from the runtime address.

This file has definitions only. Bridges and derived facts are in
`SeaM.Core.PremisesFacts`. Negative controls are in `SeaMTest.Core.Premises`.
-/
namespace SeaM.Premises

/-- Whether an access reads or writes memory. A memory operation counts as one
access per range: `mcopy` writes its destination and reads its source, and
`mhavoc` writes. -/
inductive AccessKind where
  | read
  | write
  deriving DecidableEq, Repr

/-- One executed memory access, with its address already evaluated.
* `prov`: provenance, the registry index of the syntactic view base;
* `addr`: the start address, an `n`-bit value;
* `width`: the number of bytes, possibly `0` (an empty range);
* `kind`: read or write;
* `off`: the integer offset from the provenance base. Convention: each
  syntactic component of the view's offset is read as a signed `n`-bit value,
  and the components are summed in `ℤ` without reduction modulo `2^n`. This
  is the integer `b + O + K` of R-STRIDE (sea-mlir cfe9cc3,
  `include/sea/Expr/SeaMRules.hh:982-984`). `Decomposed` fixes `off` only
  modulo `2^n`, so the convention is what gives `ANoWrap` its meaning. In
  this file it is a stated convention of the access-set builder; a later
  increment ties `off` to syntax. -/
structure Access (n : Nat) where
  prov : Nat
  addr : Address n
  width : Nat
  kind : AccessKind
  off : Int

/-- The cells an access touches: the circular span `addr, addr+1, ...,
addr+width-1` (mod `2^n`). -/
def Access.cell {n : Nat} (a : Access n) (x : Address n) : Prop :=
  Span a.addr a.width x

/-- The accesses of one execution. -/
abbrev AccessSet (n : Nat) := Access n → Prop

/-- The placed objects, indexed by provenance. Indices that no access uses are
unconstrained. -/
abbrev Registry (n : Nat) := Nat → Obj n

/-- The view decomposition of one access: its address is its provenance base
plus its integer offset, reduced modulo `2^n`. This ties `off` to `addr`
(C++: an access address that normalizes to `bvadd(obj.k, off)`). It describes
how the access set is built from syntax and is not a program premise. It
determines `off` only modulo `2^n`. For example, at n = 8 with base 16, the
address 136 is decomposed by both `off = -136` and `off = 120`
(`SeaM.PremisesExamples.cx_decomposed` and `cx_alt_decomposed`). The choice
between them is the convention stated on `Access.off`. -/
def Decomposed {n : Nat} (R : Registry n) (a : Access n) : Prop :=
  a.addr = (R a.prov).base + BitVec.ofInt n a.off

/-- Every access of `S` is `Decomposed`. -/
def DecomposedSet {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a, S a → Decomposed R a

/-- **A-SEP** (C++ `PremASep`): "in one execution, no memory cell is accessed
through two different provenances (pairwise, every pair of accesses: write /
write and write / read)".

Reading: for any two accesses of `S` with different provenances, at least one
of them a write, no cell is touched by both. Read/read pairs are exempt: two
reads may share a cell through different provenances. A-SEP is not "a write
never reaches another object" (`SeaMTest.Core.Premises` has a counterexample:
two out-of-object accesses meeting in padding), and it does not require any
access to stay in its object. -/
def ASep {n : Nat} (S : AccessSet n) : Prop :=
  ∀ a b, S a → S b → a.prov ≠ b.prov →
    (a.kind = .write ∨ b.kind = .write) →
    ∀ x, a.cell x → b.cell x → False

/-- **A-OWN**, ownership: no access touches the object of another provenance
that the execution uses.

C++ (sea-mlir cfe9cc3): the ownership drop of the Ackermann lowering,
`sea-vc --ack-own`, off by default (`tools/sea-vc/sea-vc.cpp:666-680`), rests
on "A-INB of the access behind one read and A-OWN (no access through one
object touches another object's cells, reads included)"
(`include/sea/Expr/Ackermann.hh:49-60`, the drop at `:859-878`;
`docs/design/Ackermann.md:200-301`). A-OWN has no `Premise` bit in
`include/sea/Expr/SeaMRules.hh:315-337` and no `assume.*` line, because an
unsat answer needs no premise (`docs/design/Ackermann.md:294-297`). The C++
reports it through counters instead: `vc.ackermann-own-pairs` counts the
dropped pairs (`Ackermann.hh:553`), and a sat model that puts two dropped
reads at one index with different cells is counted by
`AckermannModel::ownBroken` (`:1513-1520`, `:1635-1637`) and answered
`vc.ackermann-inconsistent`, unless the replayed run fails the assertion and
validates (`vc.ack-own-collision-excused`, `tools/sea-vc/sea-vc.cpp:675-678`,
`docs/design/Ackermann.md:273-280`).

Reading: for any two accesses `a` and `b` of `S` with different provenances,
no cell of `a` lies in the object of `b`'s provenance (`Obj.contains`, the
circular footprint). The premise names `b` only to pick an object in use, so
registry entries that no access uses are unconstrained, as in `UsedDisjoint`.

A-OWN differs from `ASep` in two ways. First, it covers reads: a read through
one provenance must not touch the object of another. Second, it compares an
access with an object, not with another access. An access may still leave its
own object and touch a gap cell that no object owns, and two such strays can
meet in that cell (`SeaMTest.Core.Premises` has a counterexample). So A-OWN
alone does not separate two accesses. With A-INB for one of the two, they
share no cell (`SeaM.Premises.AOwn.apart`). A-INB for every access together
with `UsedDisjoint` implies A-OWN (`SeaM.Premises.AOwn_of_AInb`), so A-OWN is
the weaker premise. `ASep` is a separate premise and is not changed by this
one. -/
def AOwn {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a b, S a → S b → a.prov ≠ b.prov →
    ∀ x, a.cell x → (R b.prov).contains x → False

/-- **A-NULL** (C++ `PremANull`): "no access of positive width (no range of
positive length) is made through an object of size 0".

Reading: every access of `S` whose provenance has size `0` has width `0`. -/
def ANull {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a, S a → (R a.prov).size = 0 → a.width = 0

/-- The integer no-wrap fact for one access: the whole span lies in
`[0, 2^n)` when the base is read as a natural number and the integer offset is
added without reduction. -/
def NoWrap {n : Nat} (R : Registry n) (a : Access n) : Prop :=
  0 ≤ ((R a.prov).base.toNat : Int) + a.off ∧
    ((R a.prov).base.toNat : Int) + a.off + a.width ≤ 2 ^ n

/-- **A-NOWRAP** (C++ `PremANoWrap`): "an access address obj.k + off, read as
an integer with off signed, lies in [0, 2^n): base plus offset does not wrap".

Reading: every access of `S` of positive width has its whole span
`[base + off, base + off + width)` inside `[0, 2^n)`, where `off` is the
integer offset (`Access.off`). Accesses of width `0` are exempt.

This premise is meaningful only together with `DecomposedSet R S`, and every
consumer must assume both. Without it, `off` is unrelated to the address.
`SeaM.Premises.ANoWrap.toNat_addr` gives the usable form
`addr.toNat = base.toNat + off`, and the same for each byte.

This deliberately does not formalize the C++ header's reading, and the two
are incomparable:
1. The header reads the `n`-bit offset `addr - base` as signed. Lean uses the
   integer offset of the view's components. The C++ consumers argue with
   that integer: R-STRIDE with `K ≠ 0` (`b + O + K`, sea-mlir cfe9cc3,
   `include/sea/Expr/SeaMRules.hh:982-984`) and the Ackermann stride. When
   `O + K` leaves the signed `n`-bit range, the header's reading holds while
   the integer reading fails, and an R-STRIDE firing is then wrong
   (`SeaM.PremisesExamples.cx_header`, `cx_not_ANoWrap`). Conversely, an
   in-bounds access to an object larger than `2^(n-1)` can satisfy the
   integer reading and fail the header's
   (`SeaM.PremisesExamples.big_ANoWrap`, `big_not_header`).
2. Lean covers the whole span, not only the start, because the stride
   consumers also apply the premise to the byte nodes of wide accesses
   (`SeaM.PremisesExamples.wide_start_noWrap`, `wide_not_NoWrap`). -/
def ANoWrap {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a, S a → 0 < a.width → NoWrap R a

/-- **A-INB** (C++ header name; no premise bit): every access of `S` lies in
the object of its provenance, stated with `rangeCond`, the finite branch of
C++ `rangeCond`. A bounds check of the program discharges it, and the C++
header claims that it implies all three premises. `SeaM.Premises.ASep_of_AInb`,
`ANull_of_AInb` and `ANoWrap_of_AInb` in `SeaM.Core.PremisesFacts` state the
side conditions under which it does. For A-NOWRAP the implication fails
without them. -/
def AInb {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a, S a → rangeCond (R a.prov).base a.addr (R a.prov).size a.width

/-- The registry is disjoint on the provenances that `S` uses: two accesses of
`S` with different provenances name `RegistryDisjoint` objects. Indices that no
access uses are unconstrained, so a registry with overlapping unused entries
still qualifies. -/
def UsedDisjoint {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a b, S a → S b → a.prov ≠ b.prov → RegistryDisjoint (R a.prov) (R b.prov)

/-- The span `[x, x+w)` is covered by an access of `S` through provenance `p`
whose kind matches `k` (`none` matches any kind). A rewrite that creates an
access, such as a byte of a split wide read or an mcopy source byte, must show
that the new access is covered by one the execution makes. -/
def Covered {n : Nat} (S : AccessSet n) (p : Nat) (k : Option AccessKind)
    (x : Address n) (w : Nat) : Prop :=
  ∃ a, S a ∧ a.prov = p ∧ (k = none ∨ k = some a.kind) ∧
    ∀ y, Span x w y → a.cell y

end SeaM.Premises
