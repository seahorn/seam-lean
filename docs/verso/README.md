# Verso logical audit manual

This documentation package is separate from the proof library. It imports the
logical modules, not the parked InitialWords target/emitter checkpoint.
No SeaM semantic definitions or proof statements were changed for this manual.

The main text develops the memory model, syntax, rewriting and soundness,
then discusses the relation to Zhou's thesis. Implementation correspondence
and conformance testing have their own chapter. The reference chapters contain the pointer and companion ASTs, the byte
ASTs, all three primitive byte-rule judgments (21 core, 9 range, 11 map
constructors), pointer rule-family sources, selected theorem statements,
definitions and separate InitialWords contracts. Verso obtains signatures and constructor lists from
the imported Lean environment. It does not use the older HTML catalog's
textual Lean extraction for these declarations. Selected definition bodies are
copied verbatim from source into plain code blocks; they are excerpts, not a
second set of definitions. Their source links open complete, line-numbered Lean
files bundled with the site. The load signature is checked against its declaration;
the type examples and the soundness proof example are elaborated by Lean.
The theorem statements are rendered from the environment, not re-typed.

## Build

Expected layout:

```
git/
  seam-lean/
  verso/          # built Verso v4.35.0, including its .lake/packages
```

From the repository root:

```sh
python3 scripts/build_verso_sources.py
cd docs/verso
lake update
lake build audit
lake exe audit --output _out
```

`lake update` initializes this documentation package. Its dependencies are
explicit local paths to the already-built sibling Verso checkout and its
packages, so this setup needs no second download of those packages.
The root proof package's `lakefile.toml` and toolchain stay unchanged.
Do not move Verso to a different Lean release without checking compatibility.

Verso used here: `304b8561790c50222551c937ce02928df0d5b445` (v4.35.0),
Lean 4.35.0. Transitive dependency revisions are in the sibling Verso
`lake-manifest.json`; the local-path manifest does not lock their contents.
From the repository root, `python3 scripts/build_verso.py` checks the toolchain,
Verso revision and dependency revisions, checks generated-source freshness,
then builds and renders the manual and its linked source pages. It does not download dependencies.

The library has sparse docstrings. `allowMissing := true` deliberately leaves
Verso warnings visible; it does not relax declaration lookup or type checking.
Warnings about absent prose do not mean that constructors have been omitted.

## Read

Serve the generated site over HTTP: some hover data is fetched dynamically,
so opening `index.html` as a local file is insufficient.

```sh
cd docs/verso  # from the repository root
python3 -m http.server 8000 --bind 127.0.0.1 --directory _out/html-single
```

Then open **http://localhost:8000**. This serves only the generated manual.

## Maintain

Edit `docs/LogicalAudit.md` for the main text and checked examples, and
`docs/ImplementationConnection.md` for implementation evidence and
`docs/RuleAudit.md` for the guided rule equations. Edit the
declaration inventory in `scripts/build_verso_sources.py` for the references.
The trust ledger chapter comes from `validation/closure/ledger.py` and the
data it reads; regenerate it with `just ledger`.
`Audit/*.lean` and `Audit.lean` are generated; check freshness with:

```sh
python3 scripts/build_verso_sources.py --check
python3 scripts/check_verso.py
```

Use `python3 scripts/build_verso.py` for normal rebuilds, including source pages.
The direct Lake commands above render only the manual itself.

Paths printed inside the prose identify source-tree files. The Definitions
chapter additionally provides clickable links into the bundled source pages.
The
manual is a presentation of the logical audit, not a new soundness theorem
or an assertion that all production rules are modeled.

`check_verso.py` checks rendered pointer/companion and core AST/rule constructor coverage and local
links, then verifies that changing the displayed core theorem from equality
to disequality fails Verso's signature check. It requires the built site.

## Published manual

Readers do not need Lean or Verso: the manual is published on GitHub Pages
(see [Manual.md](../Manual.md)). The rendered site in `_out/` is a build
output and is not committed.
