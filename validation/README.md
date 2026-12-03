# Executable pointer correspondence

`import_export.py` imports raw SeaM (schema 2, or the maintained exporter's
schema 3, which has the same terms) into `SeaM.Pointer.Term` and
constructs a typed environment from concrete source bindings. It emits
independent evaluations of the source, its Lean erasure, and its compiled
`erase.expand.lower` target. It does not
change the formalization or introduce axioms.

`import_erased.py` imports the separate production-erased lane into `MapExpr`.
It is the historical schema 1 translator, restricted to its required import.
This lane substitutes concrete sources; it is a separate observation, not
the raw pointer model's environment bridge.

The repository-local `conformance/pointer` experiment drives both
importers and compares results against `sea-run`. It owns input completeness,
SSA/load coverage, strict output checking, mutation controls, and evidence.
The maintained C++ exporter lives in sibling `sea-mlir`; its revision is pinned
in `conformance/pin.json`. Only the raw-wide lane disables all rewriter rules.
See that experiment's README for scope and limitations.

Schema 5 (the PTR_SEGMENT export) is schema 3 with a pointer leaf
`{"op":"segment","sort":"ptr","bits":n,"name":"obj.<k>","addr":a}` and
without the layout equations `ADDR(obj.k) = a` in `side`. Both importers
(`import_export.py` with `schema=5`, and `import_companion.py`) erase a
segment to the atom of its twin `var obj.k` and rebuild one layout fact per
distinct segment as `layout<i>`, the term of `View.layoutFact`, collected in
`layouts` and observed apart from the sides: a consumer conjoins them when a
decision names the layout and leaves the twins free otherwise. A name with two
addresses, a name shared with another sort, a noncanonical or out-of-range
`addr`, and a `bits` other than the address width fail. Schema 3 output is
unchanged.

The fill term of sea-mlir v0.6.1, `{"op":"mfill","sort":"memory","args":[m,dst],"data":[b0,...]}`
(a fill of a byte memory under `--seam`), imports as `Pointer.Term.mfill` (`import_export.py`)
and, for schema 1 only, as `MapExpr.mfill` (`import_erased.py`), the data as a `List Byte` literal.
The erased importer's mfill support is for schema 1: v0.6.1 erased forms contain no mfill, because
the solver boundary translates a fill read. Empty data, data of `2^n` bytes or more, a byte outside
0..255, and a missing or extra field fail.
