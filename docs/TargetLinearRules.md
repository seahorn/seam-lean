# Linear equality certificates

Production's bv.eq.linear rule separates additive terms from literals, cancels
common terms, and transfers the literal difference. It preserves repeated
terms: cancelling x from x+x leaves x. It does not collect coefficients or
expand multiplication. TargetLinearRules gives semantic certificates for
these steps at the inventory pin 0870370.

## Collection and cancellation

`linearForm xs c` means the sum of xs plus the width-w literal c. The atom,
literal, and join equations build evidence that an original side has this
form. Join preserves operand order and adds literals modulo 2^w. An emitter
can keep a nested expression opaque with the atom equation, matching the
production collector's one-level inspection of BADD operands.

Cancellation uses two permutation witnesses:

- as is a permutation of common ++ left;
- bs is a permutation of common ++ right.

The same common list appears on both sides, so multiplicity is preserved.
The list need not be maximal: cancelling fewer common terms is also sound.
The theorem does not check production's sorting algorithm or compute the
multiset difference. Those choices are evidence supplied by the caller.

`eq_linear_certificate` takes collection equivalences for the original sides
under assumptions P, plus those two permutation witnesses. It proves the
original equality equivalent to:

    sum(left) + (ca - cb) = sum(right)

Here and below, all arithmetic is modulo 2^w. Assumptions P are preserved.
The proof cancels the common value and transfers cb using BitVec addition
and subtraction identities; it does not assume absence of overflow.

## Residual cases

Let d = ca - cb. The remaining equations match production's branches:

| Residuals | Result |
|---|---|
| Both empty | Boolean literal d == 0 |
| Right empty | sum(left) = -d |
| Left empty | sum(right) = d |
| Both nonempty | sum(left) + d = sum(right) |
| Both nonempty, swapped | sum(right) - d = sum(left) |

The swap theorem allows either ordering; it does not reproduce the
lexicographic choice. Existing zero, singleton and reassociation equations
remove the fold's mathematical units and match production's compact sum
syntax. Zero-width equations remain mathematically valid; production's
positive-width guard remains a separate boundary.

## Composite low-zero firing

`eq_linear_low_zero` requires an equivalence from the original equation to
`l = v`, low-zero evidence for l, and a nonzero residue for v. It composes
that equivalence with residue refusal. Thus the preceding linear step
cannot be silently omitted from a composite firing certificate.

`linear_low_zero_sum_example` proves the production test shape
8x + 16y + 3 = 8 false for arbitrary 8-bit x and y. Collection and literal
transfer give 8x + 16y = 5; low-zero evidence then supplies the contradiction
modulo 8. The example uses the certificate lemmas rather than a separate
finite-width decision procedure for the linear step.

Two controls record multiplicity and sign: x+x = x leaves x = 0, and moving
3 in x+3 = 8 must give 5, not 251, on the right at width eight.

## Scope and validation

These are logical certificates and a worked composition. There is no C++
collector proof, executable certificate emitter, importer extension, or new
production-firing conformance result. The general cancellation and composite
logical prerequisites are now available; connecting concrete exported firings
remains separate work. No completeness result is claimed.

The default build includes the module. The axiom gate covers all 15 declarations.

## Certificate endpoint convention

A firing certificate ends at production's output as translated, not at an
intermediate linearForm. Translate n-ary BADD using addList: a right-nested
fold of the operands, with the numeral last when production placed it last.
The fold's trailing zero is a mathematical translation unit. A bare production
operand translates as that operand, not as a singleton BADD.

Certificates include the required bridges: addList_perm for the recorded
order; add_zero for zero differences; addList_singleton for unwrapped sides;
add_associate for grouping; and eq_linear_swap when production swapped sides.
They must reach the translated endpoint before comparison, rather than asking
a comparator to normalize away discrepancies. This fixes the future import
convention; it does not implement an importer.

The worked low-zero example now starts with that right-nested BADD translation,
uses x*8 and y*16 in production order, and explicitly removes the fold unit
before residue refusal. Its final endpoint is the translated Boolean false.
When the linear stage leaves the equation unchanged, eq_linear_low_zero takes
Equiv.refl as its first proof; no separate refusal mechanism is needed.
