# Ranges through loaded pointers

CompanionExpr now includes mset, mcopy and mhavoc. Destinations and copy
sources may be loaded pointers; memories, byte values and lengths may be
companion expressions. Evaluation uses the existing rangeSet/rangeCopy/
rangeHavoc meanings. Keyed read and update operands remain old scalar Terms,
so this does not introduce nested companion-key dependencies.

Lengths are address-width bit-vectors. Zero denotes an empty range; unlike
Width in a wide access, a range length cannot denote the whole address
space. Membership uses the circular difference from the destination.

Copy reads an explicit source-memory snapshot at src+(address-dst). It
does not read a partially updated destination. Havoc reads one explicit
memory shared by every read of the operation. Neither operation allocates
fresh values at each read.

## Compilation boundary

The compiler builds a conditional byte reader for each range. Its condition
is unsigned (address-dst)<len. The hit branch reads the constant byte,
source snapshot, or shared havoc memory; the miss branch reads the prior
destination memory. CompanionTarget gains unsigned comparison and
memoryBuild, a logical read builder whose body may contain keyed reads.
There is no target set/copy/havoc constructor.

memoryBuild evaluates its body at the literal address supplied to the
memory. The setRead/copyRead/havocRead evaluator lemmas establish the
range semantics at every old Target address term. Their Substitutive
theorems explicitly connect symbolic application to literal application.
A builder accepting CompanionTarget itself would put the inductive type in
a negative position and is rejected by Lean. The old Target domain avoids
that problem. Consequently, Substitutive does not directly quantify over
the keyed-containing addresses that this wrapper introduces: reads at
those addresses evaluate by literal application. Nested builders have the
same boundary. For example, a copy from a set reaches the inner reader only
by evaluation; serialization must first eliminate the keyed address into
an old Target term and then reapply the inner builder.

Arbitrary functions accepted by memoryBuild need not satisfy that property;
the theorems cover these three compiler-generated builders. The
spelling_not_substitutive counterexample returns different bytes for a
literal address and an addition denoting the same address.

This extends the existing logical adapter, not the final SMT serializer.
Keyed-containing addresses still have no old Target representation.
Substituting their array/Ackermann images and eliminating keyed roots
remain external obligations. Extensional compiler correctness and sat_iff
hold for the enlarged wrapper; they do not claim that external connection.

## Read equations

The byte rules retain the membership guard explicitly. Whole-word hit and
skip rules reuse RangeContains and RangeDisjoint, evaluated at the actual
loaded addresses and the read's full width. They reuse the established
wide-memory equations without adding A-INB or alignment assumptions.
Object-based reasoning must separately supply these footprint premises.

The exact-mode copy rules show that both its source and destination use
the data bits even if their companion candidates are stale. Guarded record
substitution remains the existing modes_agree_iff_guard theorem.
consumer_compiled transports observed equations between wrapper endpoints;
compile_correct also transports the semantic-valued hit results.

## Checks

Examples distinguish snapshot copy from copying out of an updated source,
check set wrapping at address 255, and check all three zero-length cases.
Havoc examples read distinct bytes from one shared memory. Compiled wide
reads and the backward satisfiability direction exercise the new compiler.

The axiom gate covers the range laws and examples, including the three
builder evaluator lemmas. These are Lean
proofs and examples, not production conformance runs. Store-map consumers
remain the last open constructor connection.
