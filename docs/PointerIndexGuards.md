# Conditional index promises

Flags do not change a pointer index's modular value. `Term.index_flags_equal`
proves that observational equation without claiming that changing a flag
preserves a promise. A plain index has no `IndexPromise` at all.

`Term.index_base_ite` pulls a conditional base into an ITE of two index terms.
This is a value equation for every flag. `indexPromise_ite_iff` separately states
that the promise follows the selected branch. It does not infer a conjunction
of promises for both branches of an executed conditional access.

`Term.index_index_ite` also pulls a conditional from an index operand, at any
stride. `indexPromise_index_ite_iff` preserves only the selected operand
branch's promise. Together with the base laws, this covers both ITE positions.

The example selects base zero with offset one: its promise holds, whereas the
unselected base 255 plus one would overflow at width eight. A compiled example
transports the ITE-pull equation. These are the logical laws behind PtrIndex.md's
`ptrindex.pull-ite` and `cmp.refl-mod-flags`, referenced at sea-mlir 0870370.
Branch discovery, path-condition generation and promise reporting are not proved.

```sh
lake build SeaMTest.Pointer.Index.Guards
```

All nine declarations are audited, and both modules have complete empty Lean
diagnostics. Existing semantics are unchanged; no new conformance run is claimed.
