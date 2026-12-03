# SeaM manual

The manual covers opaque pointers, one-level companions, byte-memory
semantics, rewrite families and their compilation boundaries. Implementation
correspondence has its own chapter; detailed ASTs and source links follow
the narrative. Chapter 7, Rule equations, explains each family through its
equations and premises. The final Source index is a declaration lookup,
not a continuation of the audit argument.

## Reading it

The manual is published on GitHub Pages at [https://seahorn.github.io/seam-lean/](https://seahorn.github.io/seam-lean/).
Readers do not need Lean, Verso or a documentation build.

## Building it

The manual's source is in [docs/verso](verso/README.md). With a built Verso
checkout next to this repository, run from the repository root:

```sh
just verso
```

The command checks the Verso setup and the freshness of the generated
chapters, builds and renders the manual with its linked source pages into
`docs/verso/_out/html-single`, and checks declaration coverage and links.
[docs/verso/README.md](verso/README.md) says how to serve the result
locally. The rendered site is a build output and is not committed.
