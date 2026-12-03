# Chains of promised indices

Each original node in a promised index chain has its own P1–P3 assumptions.
`IndexChain` records those assumptions under one predicate `P`, from an opaque
root pointer through successive K=0 index nodes. It accumulates their offsets
as integers, without creating a new flagged node or reducing a constant modulo
the address width.

`IndexChain.exact_address` proves that the final unsigned address equals the
root's unsigned address plus that integer displacement. Its induction uses P3
at each step; a flag alone never supplies the premise. `IndexChain.spans_separate`
then connects two chains to the preceding stride-gap theorem, given each full
span's bounds and a stride equation for the displacement difference.

The example composes two signed eight-bit offsets of 120 from base zero. Each
node's promise holds, and the final address is 240. A single signed promised
node with offset 240 would fail P2. This demonstrates why chain composition is
an arithmetic argument, not a rewrite to a new flagged index.

Reference: sea-mlir 0870370, PtrIndex.md's eligibility and nested-GEP sections.
The certificate does not discover maximal chains, propagate poison, select
executed accesses, or infer promises from the root. Guarded branches may supply
different predicates P to their respective chains. This increment covers the
original K=0 nodes; derived byte offsets still require the explicit bounds in
the stride theorems. No collector of a combined linear form or gcd is modeled.

Validation:

```sh
lake build SeaMTest.Pointer.Index.Chains
```

The seven declarations are audited with standard Lean axioms only. Both modules
have complete empty Lean diagnostics. No existing semantics or production code
changed, and no production firing or conformance run is claimed.

Production currently has no chain composer in either stride rule; chains count
as other-base (PtrIndex.md section 5). Canonicalization can merge them for
equality, which does not establish composed promises. The chain span theorem
is ahead of its first production instance.
