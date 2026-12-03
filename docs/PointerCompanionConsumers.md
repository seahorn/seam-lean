# Pointer consumers after a companion load

A passing companion guard returns the cell's whole record. The one-level
consumer language now lets that result participate in program pointer equality
and pointer subtraction. Both observe addresses: equal addresses compare equal
even when records carry different metadata.

`CompanionExpr.ptrEq` compiles to equality of the erased addresses. `diff`
compiles to BV subtraction. The general compilation and Boolean-query theorems
have been extended to these constructors. Keyed operations still take old scalar
Terms, so neither consumer introduces nested companion reads or a new keyed
store dependency.

## Using the guard

`exact_ptrEq_cell` and `exact_diff_cell` replace an exact-mode load by its cell
under a true guard. `ptrEq_exactLoad_ite` and `diff_exactLoad_ite` expose
that substitution inside the true branch without assuming the guard globally.
Their compiled counterparts transport the equations to
any related environment. Counterexamples refute both unconditional replacements:
if the cell holds address 7 but the data bits are 9, exact mode observes 9 and
substituting the stale cell can change both equality and subtraction.

The exact-mode numerical result always comes from the data bits:
`ptrEq_exactLoad_is_bits` and `diff_exactLoad_is_bits` prove this even for a
stale companion cell. The guard supplies branch-local structure for deciding
the cell expression by base/offset rules; it does not change the value or
establish provenance.

`ptrEq_objects` connects access-address comparison to the established placed-object model.
It requires registry disjointness and one-unit range conditions for both actual
addresses. `exact_ptrEq_objects_compiled` first substitutes the guarded cell,
then applies those premises and obtains false in the target. This is a future access-address consumer instance. Production cmp.diff-base
is restricted to ROW access comparisons and never applies to unrestricted
program comparisons. A one-past-end pointer may equal the next object's base;
our example shows that its one-unit range condition fails. It does not derive object
membership from the record's base or metadata, or validate historical provenance.
The caller still supplies the placement, bounds and guard facts under the
relevant path condition.

The existing load theorems deliberately have the same target value:
exact_compiled establishes it unconditionally by selecting the fallback;
assume_compiled requires address agreement because it returns the cell directly.

## Scope and checks

This covers pointer comparison and difference.
Production reference: sea-mlir 0870370, OpSem.cpp:815–833 (lowering),
ExprOpPtr.hh:494–499 (erasure), SeaMRules.hh:2912–2924 and 3025–3074
(consumers), and 35–41 (access-only object reasoning).
No C++ recognizer, object lookup or premise collector is verified. The follow-up PointerCompanionAccess.md now supplies unit alias queries,
indexing and byte data-memory accesses through this wrapper. General-width
overlap and wide accesses remain separate coverage questions.

```sh
lake build SeaMTest.Pointer.Companion.Consumers
```

Fourteen theorems are audited, alongside the refreshed 17-theorem load audit.
The changed language and both new modules have complete empty Lean diagnostics.
All dependencies are standard Lean axioms; no new semantic axioms are added.
There is no new exporter support, executable conformance or production firing
for this syntax yet. The result is a logical proof, not a checked production VC.

## Existing scalar rule coverage

| Production family | Logical schema in PointerExactRules |
|---|---|
| diff.self | diff_self |
| diff.erase | diff_erase |
| diff.same-base | diff_same_base |
| diff.ite-same-base | diff_ite_left / diff_ite_right, followed by diff_same_base |
| ptr.eq.order | ptrEq_symmetric; ordering is an implementation choice |

These equations establish semantic preservation, not the C++ choice of normal form.
