# Premise-oracle fuzzing of `sea-vc --seam`

`sea-vc --seam` answers conditionally: an unsat holds for the executions in
which the premises it reports (`assume.a-sep / a-null / a-nowrap: seam=<n>`,
the ptr.index promises) hold. sea-mlir's own checks look at the band where
A-INB holds (`--seam-check` checks every firing under the accesses' in-bounds
conditions) or accept any out-of-object run (its `utils/fuzz-seam.py`). This
fuzzer looks at the band in between: A-INB false, the reported premises true.

## Oracle (`oracle.py`)

A candidate is a program on which a `--seam` variant answers unsat while plain
`sea-vc` answers sat. The oracle replays plain's counterexample with
`sea-run --trace --defer-memory-errors`, rebuilds the access set of that
execution and decides the premises as `SeaM/Core/Premises.lean` defines them:

- provenance and integer offset follow the pointer view
  (`SeaM/Pointer/View.lean`; C++ `view()`, sea-mlir cfe9cc3
  `include/sea/Expr/SeaMRules.hh:1284-1501`): each syntactic summand of the
  offset is read as a signed n-bit value and the summands are summed in Z;
  ptr.index products use the flag's reading (`indexInteger`); a select
  contributes its executed leaf; a pointer loaded from memory is the stored
  pointer when the replay sees the store (else data, no view); a ptr.index
  over a base without a view is read through its flat form, as ARM sees it;
- an access without a view is not in the set; keyed (companion) memories are
  not program accesses;
- A-NOWRAP in two readings: `int` (Lean) and `header` (the C++ header: the
  n-bit offset `addr - base` read as signed).

Classes: `BUG` (every reported premise holds, in at least one A-NOWRAP
reading: `nowrap_ok`), `CHECK-GAP` (a reported premise fails, the
execution reaches no static out-of-object access whose landing sea-vc
disclaims, i.e. object, shared, unknown or null, and for A-SEP
`--seam-check-inb-premise` does not warn; `gap=numeral` when every access of
a violation has a numeral offset and one is outside its object, else
`symbolic`, the blind spot of a numeral-only static check; `seam_check`
records whether `--seam-check` finds an invalid firing), `EXPECTED`
(disclaimed by sea-vc). A `--seam` sat whose model
does not replay (exit 2) is classified the same way on the `--seam` model's
execution (`-SAT` suffix).

## Generator (`gen.py`)

Placed programs with 8-bit addresses and a compact layout (2-4 objects of
sizes 0-24, small gaps, sometimes an object at the top of the space), so
offsets fold mod 2^8. Modes: `oob`, `index`, `pair`, `keyed`, `havoc`, `mix`,
`band`, `alias` (see the module docstring) and the targeted `stride`, `memop`,
`wide` (below). `band` and `alias` fix every
nondet by an assume (the program records them as `// inputs:`) and are kept
only if the premises hold on that execution, so a `--seam` answer that
differs from plain there is a BUG candidate. Variants (`fuzz.py VARIANTS`): `--seam`,
`--seam --seam-stride`, `--seam-store-map=0`, `--seam-arm=0`, both of the
first two, and `--lower --seam [--seam-stride]`.

### Targeted modes (`tgen.py`)

`stride`, `memop` and `wide` put the weight on the rule families where the
Lean model found shape-sensitive conditions. Each placed program fixes its
nondets (kept only if the premises hold, as `band`), tracks the concrete
value of every address and asserts that the final load equals an
*alternative*: its value with one write skipped or one store moved onto the
read. Plain is sat by construction; a `--seam` unsat decided that write
wrongly. Each mode runs only the variants of its family.

- `stride`: numeral store-map entries (in, at the end of, beyond and below
  the object) and a promised `ptr.index` read (nusw / inbounds / nuw, P1-P3
  kept) plus a byte offset K over 1-3 `addr.add`s, biased to the R-STRIDE
  window with an integer wrap (`regress/rstride-oob-entry.mlir`) or summands folding mod 2^8 (`regress/absorbk-rstride.mlir`), maybe
  under an ite with a second node or through a pointer slot. Variants
  `stride`, `lower-stride`, `seam`.
- `memop`: memset / memmove / memhavoc with numeral and symbolic lengths (0,
  1, the size, 127, 128, 254, 255), ite destinations across provenances,
  reads before and after. One in three programs is abstract (`sea.malloc`)
  for `sea-drop-fresh-memhavoc`: the reference is its placed form
  (`sea-opt --sea-lower-tracking --sea-lower-fat-pointers
  --sea-place-static`, no drop), the variants `--lower` (no premises
  reported) and `--lower --seam`; the oracle judges the placed execution.
- `wide`: i8 / i16 / i32 / i64 stores and loads at overlapping, near-alias
  and ite addresses, memset / memhavoc now and then. Variants `lower-wide`,
  `wide` (`--seam --seam-wide`), `lower`.

A program's header comment `// plain: <flags>` gives the reference run's
flags (`--lower` for wide accesses, `--mem=lambda` for a symbolic length,
`placed` for an abstract program). Known wrong answers are tagged
`known=`: `rstride-entry-oob` (R-STRIDE skipped a store-map entry
outside its object), `rstride-absorb-k` (the same after absorb-k),
`absolute-base-node` (armNodeBase null makes the A-INB condition TRUE), `memop-skip-unchecked` (a CHECK-GAP),
`drop-havoc-oob-range` (a CHECK-GAP: a dropped havoc whose range leaves
its object, invisible to the static out-of-object report,
`found/drop-havoc-oob-range.mlir`). Fixed at sea-mlir 56a6d75 and kept in
`regress/` as controls: the companion mirror ignoring the access kind
(`kind-mirror`: a keyed access with no program access of its kind is now
counted as a program access, warning `vc.seam-companion-unmirrored`, and the
oracle counts it too), the dropped havoc whose cells an earlier read reached
(`drop-havoc-reread`, `drop-havoc-xprov-read`), and `arm-nodebase`,
`ite-alternative-oob`. The lowering's drops are A-SEP reliance
(`assume.a-sep: drop-fresh-memhavoc=<m>`), read as reported A-SEP. A
`--seam` sat with exit 4 (sea-vc names the out-of-object access of a
non-replaying model itself, vc.seam-inb-spurious) is counted as
`SAT-INB-SPURIOUS`, not an anomaly. A `--seam` sat with exit 4 whose stderr
names `vc.ack-stride-promise-broken` is counted as `SAT-STRIDE-PROMISE-BROKEN`.

## Use

    just fuzz run --time 600 --jobs 3 --out fuzz-out   # campaign
    just fuzz run --time 1200 --mode stride --out o    # a targeted campaign
    just fuzz check FILE [VARIANT...]                  # the oracle on one file
    just fuzz min FILE VARIANT                         # line-deletion minimizer
    just fuzz regress                                  # the oracle on the known repros

`regress/` holds the known wrong answers and discharge gaps the oracle must
classify (`regress/expected.txt`); `found/` holds minimized hits of the
fuzzer, each with the commands in its header. `--lower` variants are judged
on the lowered program (`sea-opt --sea-vc-lower`): the lowering drops dead
accesses, and the premises speak about the program sea-vc encodes.
