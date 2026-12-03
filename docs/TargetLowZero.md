# Low-zero evidence

An expression whose lowest k bits vanish cannot equal a literal with a
nonzero residue modulo 2^k. This is the argument behind `bv.eq.low-zero`.
`LowZero k x` states `k ≤ w` and `2^k ∣ x.toNat` for a w-bit value x.
`Target.HasLowZero P k t` makes this evidence conditional on assumptions P.
The theorem `Target.eq_low_zero` turns that evidence and the literal's
nonzero residue into an equality-to-false rewrite under P.

## Arithmetic evidence

Zero has w low zero bits; every value has at least zero. Evidence can be
weakened to any smaller count. Addition preserves the minimum of the two
counts. Multiplication adds the counts, capped at w. A conditional preserves
the minimum of its branch counts, independently of its condition.

Both arithmetic proofs account for modular wrap: their divisors are powers
of two that divide 2^w, so reducing a sum or product modulo 2^w preserves the
divisibility claim. In particular, the 8-bit product 16 * 16 has eight low
zero bits even though its unbounded product is 256. Addition cannot use the
maximum count: 8 + 2 does not have three low zero bits.

A literal supplies checked divisibility evidence directly. A count of zero
cannot reject any literal. The final theorem therefore needs no separate
nonzero-count or nonzero-literal premise: its residue premise excludes both.
The laws also hold at width zero, where no rejection is possible.

## Connection to production

At sea-mlir 0870370, include/sea/Expr/BvRules.hh's `zeroLow` computes a
conservative count with a recursion-depth limit. This increment covers its
arithmetic and ITE steps, literal evidence, and the final disequality
argument. Binary arithmetic lemmas compose along the production n-ary
operand fold. Returning zero when depth is exhausted is always sound.

These are semantic evidence rules. They do not verify the recursive C++
recognizer, numeral scanning, or a certificate emitter. TargetLowZeroBits now supplies bitwise propagation and constant left shift.
There is no new executable conformance or production firing claim.

## Validation

`lake build` includes the module through SeaM. The axiom gate covers the 26 declarations.

## Refusal and a full firing

Production tests the sides produced by its linear rearrangement, while the
firing counter records the original equation. For example, it rearranges
8x + 16y + 3 = 8 to 8x + 16y = 5 before rejecting the residue. Applying the
low-zero test directly to the original left side would give count zero.
A certificate therefore composes a linear-equivalence proof with eq_low_zero,
unless rearrangement left the sides unchanged. TargetLinearRules now supplies the general bv.eq.linear
certificate and a worked composition for this example. The inventory row denotes the composite
production firing, with the linear certificate as its prerequisite.

## Low zero bits on both sides

`bv.eq.low-zero2` (sea-mlir cfe9cc3, include/sea/Expr/BvRules.hh:563-574) refutes a linear form
`A + d = B` with terms on both sides. If every value of A and of B has its
low k bits zero, so has B - A, which the equation makes equal to d. The
argument survives the wrap of the subtraction because 2^k divides 2^w
(`LowZero.sub`, through `LowZero.neg`). `Target.eq_low_zero2` states the
rule on low-zero evidence. `Target.eq_low_zero2_neg` gives the swapped
orientation `B + (-d) = A` the same verdict, since 2^k divides -d exactly
when it divides d (`LowZero.dvd_neg_iff`). `Target.eq_linear_low_zero2`
composes the rule with the bv.eq.linear certificate.

Production counts each side with `zeroLowSum`: a single term 3 levels down,
several terms 2 levels down each, since the n-ary sum takes one level. The
side count is the minimum over the terms, and the rule takes the minimum of
the two side counts. `Target.zeroLowSum` models the count,
`Target.zeroLowSum_sound` proves it is low-zero evidence of the sum, and
`Target.eq_zeroLowSum` is the rule on these counts.
`Target.linear_low_zero2_example` refutes 32x + 64z + 20 = 32y + 64z at
w = 8.

Two controls refute wrong variants. With the maximum of the side counts,
8x + 8 = 32y would be refuted, yet x = 3, y = 1 solves it at w = 8
(`lowZero2_max_invalid`). A divisor that does not divide 2^w loses the
evidence when B - A wraps: at w = 2, 3 divides 0 and 3 but not 0 - 3 = 1
(`lowZero2_modulus_invalid`). Counts never exceed w: `LowZero` includes `k ≤ w`, and both `zeroLow` and
`zeroLowSum` are capped at w.
