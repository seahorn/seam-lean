# Exact pointer equations

Pointer rewrites preserve the address a term denotes. They need not preserve
its internal pointer record. For example, decoding stored pointer bits recovers
the address but loses metadata. This distinction is the contract of
`Term.ObsEquiv` and of every pointer-valued equation below. Address equivalence lets us transport
address-level premises. It does not transport a premise that inspects metadata;
a later companion rule with such a premise needs a separate preservation or
justification argument.

## Equations

`SeaM/Pointer/Exact.lean` proves these equations at arbitrary address width.
All have premise `True`; subtraction is modular bit-vector subtraction.

| Equation | Lean theorem |
|---|---|
| `fromBits(toBits(p)) ≈ p` | `Term.load_resolve` |
| `fromBits(ite(c,x,y)) ≈ ite(c,fromBits(x),fromBits(y))` | `Term.fromBits_ite` |
| Any finite combination of those steps, retaining unresolved subterms | `LoadResolution.sound` |
| `diff(p,p) = 0` | `Term.diff_self` |
| `diff(p,q) = addr(p) - addr(q)` | `Term.diff_erase` |
| Distribute `diff` over an ITE in either operand | `Term.diff_ite_left/right` |
| Exchange pointer-equality operands | `Term.ptrEq_symmetric` |
| Subtract two indices of the same base by subtracting their offsets | `Term.diff_same_base`; general views use `Term.diff_of_common_address` |
| Distribute concat over an ITE in either operand | `Term.concat_ite_left/right` |

Common-base subtraction needs no no-wrap promise: `(b+x)-(b+y)=x-y`
even when either addition wraps. Its theorem displays a common base explicitly;
it does not justify dropping distinct bases. The general theorem instead assumes
the two address equations `addr(p)=b+o₁` and `addr(q)=b+o₂`, covering a bare base
and other view shapes without modeling their recognizer. Index flags contribute no premise
to this equation.

`LoadResolution` describes the logical choices in a partial resolution. A leaf
can resolve `toBits(p)` to `p`, any subtree can remain `fromBits(x)`, and a branch
can combine two resolutions. Its soundness proof is induction over those choices.
This is a certificate of an equation, not an implementation of a DAG walker.

## Compilation

The existing observational-equivalence transport theorem carries these results
through erasure, expansion and lowering. `SeaMTest/Pointer/Exact.lean` instantiates
that transport for direct and nested conditional resolution. It also places a
resolved pointer under a memory read, using constructor congruence.

Two negative examples delimit the contract: resolution does not preserve pointer
records, and unrelated bases cannot be cancelled. A wrapping example exercises
negative index constants and differing flags.

## Production correspondence

The equations were compared with `include/sea/Expr/SeaMRules.hh` at sea-mlir
`0870370`: `ptrEq`, `diff`, `loadResolve`, `loadResolveDag` and
`loadResolveConcat`. There `diff.self` leaves `p - p` alone when `p` has no
width (an ill-sorted term); the equation covers every well-sorted case.

| Production rule | Logical coverage in this increment |
|---|---|
| `ptr.load-resolve` | Bit round trip, at address observation |
| `ptr.load-resolve-ite`, `ptr.load-resolve-ite-dag` | Finite ITE resolution equation via `LoadResolution` |
| `diff.self`, `diff.erase` | Exact equations |
| `diff.same-base` | Common-address equations as premises; displayed index form as an instance |
| `diff.ite-same-base` | Distribution equation, valid even without the production common-base guard |
| `ptr.eq.order` | Symmetry equation |
| `ptr.load-resolve-concat` | Local pulls here; case-split substitution and contiguous reconstruction laws in the follow-up |

Production's concat step splits on a condition, substitutes it throughout each
byte's ITE spine, then reconstructs contiguous extracts or keeps unresolved bits.
Local ITE pulls alone do not express that step; [Pointer reconstruction](PointerReassembly.md)
states its case-split law separately. No flattening algorithm is verified.

Production firing records showed direct and conditional
resolution. The corresponding Lean examples reproduce their shapes
and prove them for all environments. This correspondence is checked by inspection;
there is no automatic importer of firing proofs. Concrete conformance evaluates
the conditional fixture with both branch choices, through the interpreter,
raw Lean evaluation, Lean erasure and compilation, and production erasure.

## Remaining work

This increment does not finish the pointer soundness update. The follow-up [Pointer reconstruction](PointerReassembly.md) supplies contiguous-slice
reconstruction and Boolean case-split laws. [Same-value read grouping](PointerGrouping.md) supplies the next byte-store
and StoreMap equations. The remaining address-decision schemas and conditional
index/companion rules still need logical coverage.
The latter include P1/P2/P3, R-STRIDE and keyed companion memories with A-PTRINT.
Address-equality completeness remains parked.

C++ matching, view extraction, DAG traversal, caches, budgets and rule selection
are outside the proof scope. These are proofs of the logical foundations, with
finite conformance evidence connecting the model to the implementation.

## Reproduction

```sh
lake build SeaMTest.Pointer.Exact
```

The audit covers all 27 theorem declarations, including examples, with no
`sorryAx` or additional axioms. See the evidence README for the fixture commands.
