# Releasing seam-lean

A release certifies one sea-mlir release: it pins the model to that
release's commit, reruns the evidence against it, and passes every gate
below on the exact commit that is tagged. The release notes are in
[CHANGELOG.md](../CHANGELOG.md).

## Versions

seam-lean 0.7.1, the first public release, takes its version from the
sea-mlir release it is pinned to (v0.7.1). The version is in
`lakefile.toml`; the sea-mlir commit is in `conformance/pin.json`
(`exporter_commit`), the one machine-readable record of the pin.
<!-- TODO(v0.8.0-tag): pin.json is provisional; update at the v0.8.0 tag. -->
It records the provisional sea-mlir ad732ed, ahead of v0.8.0.

## The gates

Six gates need only this repository and, for `just verso`, a built Verso
checkout next to it ([docs/verso/README.md](verso/README.md)). `just check`
runs them in order and stops at the first failure:

| Gate | Command | Passes when |
| --- | --- | --- |
| build | `lake build` | `SeaM` and `SeaMTest` build; the examples and controls are part of it |
| axioms | `just axioms` | every constant under `SeaM.` and `SeaMTest.` depends only on `propext`, `Classical.choice` and `Quot.sound` |
| surface | `just surface-check` | the audit surfaces in `audit/surface` are current, and the manual surface matches `audit/manual.accepted` ([audit/README.md](../audit/README.md)) |
| unit | `just unit` | the Python unit tests of the importers, the conformance harness and Replay A pass |
| conformance coverage | `just conformance-coverage` | every constructor of the conformance tier occurs in a case or is listed in `conformance/coverage.json` as awaiting evidence, and every definition root is accounted for |
| verso | `just verso` | the manual's generated chapters are current, the manual builds, and `scripts/check_verso.py` passes on the rendered site |

Three gates need a sea-mlir checkout at the pin (the conformance gate
refuses any other commit; the solver lane does not check it); the
conformance gate and the solver lane also need a Release build of it (see
[conformance/README.md](../conformance/README.md) for one working
configuration). They are not part of `just check`:

| Gate | Command | Passes when |
| --- | --- | --- |
| parity (`just coverage`) | `just coverage --production <checkout> --rev <pin>` | every sea-mlir source file is classified, every map entry, exclusion and site is well formed and its anchor is found, every `judged_at` is an ancestor of the pin, and the regenerated `ProductionMappingAudit.lean` elaborates (`git diff` shows whether it changed); the trust ledger chapter is current; the run lists any unmapped label, which the release reviews |
| conformance | `python3 conformance/check.py --sea <checkout> --build <build>` | the pointer suite, its controls and the import controls pass at the pin; it prints `Conformance passed: all modes and controls.` |
| solver lane | `just solver-conformance --sea <checkout> --build <build>` | `Target.eval` agrees with sea-expr-eval and with z3 on every case |

The conformance gate and the solver lane refuse uncommitted Lean inputs
and rewrite their committed evidence (`conformance/pointer/evidence`,
`conformance/solver/evidence`). After a run, the evidence must be
unchanged, or reviewed and committed; then rerun
`just conformance-coverage`, because the evidence decides which constructors
count as covered.

## Making a release

1. Re-pin: set `exporter_commit` in `conformance/pin.json` to the commit
   of the sea-mlir release, and recheck the theorem-map rows whose cited
   C++ changed (`just coverage --rev <pin>` lists them). Then run `just ledger` and
   update the pin paragraph in docs/Details.md.
2. Run the three sea-mlir gates at the pin and commit the evidence they
   write.
3. Update the counts in the CHANGELOG and the Parity section of
   docs/Details.md from the trust ledger, and set the version in
   `lakefile.toml`.
4. Run `just check` on the commit to release.
5. No TODO marker remains: `git grep -n 'TODO[(]'` is empty.
6. A maintainer tags that commit `vX.Y.Z` by hand. The GitHub release body
   is the version's CHANGELOG section.
