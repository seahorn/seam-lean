# Pointer SeaM conformance

For each concrete input we compare execution by `sea-run` with four Lean
observations: the exported pointer term's evaluation, its erasure's evaluation,
its compiled `erase.expand.lower` target's evaluation, and a separately exported
production-erased term's evaluation. Python translates syntax and supplies
inputs; it does not evaluate expressions. The raw importer preserves typed
variables and uses `Environment` and `eraseEnv`.

Every integer/address SSA root is compared, including constants. Reports give
both total and non-constant observation counts. Every load also has a probe of
its memory/address operands before solver erasure. The production-erased lane
compares load results through roots; it has no separate memory-operand probes.
All exported side conditions must hold. Missing/duplicate roots or probes,
unexpected Lean output, unsupported terms and incomplete input images fail.

## Modes

The suite runs at two address widths. Each run and each planned skip
records its width (`address_bits`), and the manifest lists the widths.

At 8 bits, all 27 inputs run in four wide SeaM lanes. The two byte-access
lanes run the 22 inputs without multi-byte accesses; the exporter refuses the
five wide-wrap inputs there (`vc.wide-access`), and the suite checks that
refusal as a planned skip. The plain lane runs the nine byte-select and
pointer inputs, for 161 runs. The 14 inputs of the scalar fixtures (below)
add 98 runs in their seven lanes, 259 at 8 bits.

At 64 bits, a sample of 13 inputs runs on four fixtures in `cases64/`:
byte-select, pointer-ops and pointer-load are the 8-bit fixtures at 64 bits,
and storemap places its segment at 0x10000 and stores at offsets 1, 70000
and -1, so that the exporter prints the segment base and the StoreMap
offsets in hex. The inputs include 0, 1, 2^64-1 and values from 65535 on.
A stored pointer takes 8 bytes at this width, so the byte-access lanes and
the plain lane refuse pointer-load (`vc.wide-access`); those are planned
skips, checked like the 8-bit ones. With the plain lane on byte-select and
pointer-ops only, the sample has 80 runs and 9 planned skips. Inputs with a
memory source cannot run at 64 bits, because the input format lists every
cell of an input memory; `run.py` and the raw importer refuse such an input
above 16 bits.

Lane names and the `sea_vc` metadata are checked against the maintained
exporter contract at the pinned revision; a mismatch is an error.

| Lane | Meaning |
| --- | --- |
| raw-wide | Encoding before any rewriter rule, using SeaMOptions::rules=false. |
| memory-rules0 | Memory rewriting, simplification, layout decisions and A-INB off; pointer rules still run at accesses. |
| seam-wide-inb0-simplify0-layout0 | Memory rules on; no A-INB, simplification or layout decisions. |
| seam-wide-inb0 | Wide SeaM with simplification and layout decisions, without A-INB. |
| seam-inb0 | SeaM with byte accesses, simplification and layout decisions, without A-INB (`--seam-premises=0`). |
| seam-inb0-pull-concat | seam-inb0 with split pointer loads resolved (`ptr.load-resolve-concat`). These fixtures have no split pointer load, so that rule does not fire. |
| plain | Plain encoding and PtrIndexExpander, without a rewriter. |

**Correction to the isolated experiment:** memory-rules=0 was not a pre-rewrite
reference. Disabling memory rules leaves pointer rules enabled. Only `raw-wide`
in this suite is pre-rewrite. The other roots are before solver erasure but may
already be rewritten. Each lane executes separately so rewriter state cannot
contaminate the raw reference. The maintained `simplify` lane means plain
non-SeaM simplification, not the old isolated `--rewrite --simplify` mode; this
suite does not use it. The exact sea-vc flag strings are recorded in each report.

Plain OpSem requires prior splitting of wide accesses and expansion of symbolic
memops. This exporter does not run those frontend passes; the plain-mode suite
uses an explicit fixture allowlist rather than silently skipping failed cases.

The 23 historical inputs cover byte and wide accesses, address wrap, conditional
memory, set/copy/havoc, StoreMap and load-before-overwrite. Four pointer inputs
cover signed indexing, differences, comparisons, conversions, selects and a
stored/loaded pointer subsequently used for an access. Although the fixtures
select both pointer modes, opaque cases contain no mode-dependent encoding;
this is not evidence of a distinction between modes.

Three scalar fixtures follow the 64-bit sample, at 8 bits, in all seven
lanes. `scalar-ops` (five inputs) uses the export's division, remainder,
shift, bitwise, compare and extension operators; its inputs include a zero
divisor, `INT_MIN / -1` (128, 255) and shift amounts at and above the width.
`bool-ops` (three inputs) selects on i1 compares, which the seam lanes turn
into Boolean and, or, not and Boolean ites. `mul-overflow` (six inputs) uses
`sea.umulo` and `sea.smulo`, with 0, `max * max`, `INT_MIN * -1` and products
just past each range. Up to the pin 0997b89 the exporter had no node for
udiv, slt and the other new operators (`unsupported expression ...
[validation.export]`) and did not encode `sea.umulo` (`[vc.intrinsic]`), so
`scalar-ops` and `mul-overflow` were planned skips; the exporter at the pin
cfe9cc3 has them, and all three fixtures run. `cases.PAST_PIN` lists a
fixture the exporter at the pin refuses, if any (`SEAM_EXPORT_NODES=1` runs
it against an exporter that has the nodes). A single run needs only the
exporter:

```sh
SEAM_CPP=<sea-mlir> SEAM_BIN=<build>/bin \
  python3 conformance/pointer/run.py conformance/pointer/cases/mul-overflow.mlir --input=0=128,1=255 --lane=seam-inb0
```

## Controls and reproduction

Use `python3 conformance/check.py` with the checkout/build arguments documented
one directory above. Individual runners accept `SEAM_CPP` and `SEAM_BIN`:

```sh
python3 conformance/pointer/run.py conformance/pointer/cases/pointer-load.mlir --input=0=9 --lane=seam-wide-inb0
python3 conformance/pointer/run.py conformance/pointer/cases64/storemap.mlir --input=2=77 --lane=seam-inb0 --address-bits=64
```

Seven semantic controls, all at 8 bits, corrupt a difference, index, source,
overlap decision, production erasure, probe memory or layout equation. In
schema 5 the layout equation is the erased query's `obj.<k> = base` (`side`
has none), and the source control moves the object's segment nodes with its
fixed base. They must produce value disagreement or the expected
false-side-condition failure; tool failures do not count. Six import controls reject bad schema,
enabled A-INB, unknown constructor, missing binding, wrong pointer width and
cross-sort name collision. The import controls consume a suite result. Each
subprocess has a 180-second guard.

## Limits

Finite testing at 8 and 64 bits does not prove C++/Lean equivalence. The
interpreter and OpSem share parsing and the dialect. Export/import translation
remains part of the checker under review. Pointer observations are addresses,
not provenance identities. The compile observation exercises expansion and
lowering on concrete inputs; it does not replace their theorems.

A-INB-dependent rules, keyed companions, A-PTRINT, general-width overlap,
R-STRIDE, non-plain index flags, InitialWords and CFGs remain outside coverage.
The 64-bit sample has no memory inputs, wide accesses or address ranges;
those run only at 8 bits. The width proofs in the generated Lean use
`decide`, which stays fast at 64 bits on the access widths of these fixtures.
No claims about arbitrary address widths follow from these runs.

The exporter prints a numeral below 65535 in decimal and a larger one as `0x`
followed by lowercase hex digits without leading zeros. Both importers read
`value` fields in decimal or hex and check them against the width. StoreMap
`offset` fields and segment bases (`fixed`) must be spelled exactly in that
canonical form, so `0x1`, `70000`, `007` and `0xFFFF` fail. Both are unsigned
and must lie in [0, 2^n) for address width n. The export does not record the
width of an offset numeral; the importers assume the address width. The
exporter prints offsets unsigned, so -1 arrives as 0xffffffffffffffff at 64
bits, and Lean reduces an offset modulo 2^n as the C++ does.
`validation/test_numerals.py` and `test_bindings.py` test both readers.

## Firing coverage and witnesses

The seam-wide-inb0, seam-inb0 and seam-inb0-pull-concat lanes request
`--firings`. Reports count the primary rule (`rules[0]`) once per event, under
**rule_firings_observed**. Expressible records
are counted separately; `firings_unexpressible` is retained. Status 3 is accepted
for observation conformance only when the reported count matches the marked
records. It never counts as a successfully checked witness. Missing terms,
duplicate firing IDs or a count/status mismatch fail the envelope checks.

Each pointer-load run in seam-wide-inb0, at either width, must contain an
expressible ptr.load-resolve firing. This is a coverage assertion: the fixture
reached the intended rule.
Neither serialization nor that assertion proves the firing sound. The importer
does not evaluate or prove firing premises or endpoints in this increment.

A future witness checker must import the premise and both terms (including ule),
compare pointers by address and memories pointwise, establish non-vacuity, and
connect each accepted firing to a proved rule. An unexpressible record cannot
pass that checker. Unsupported terms remain fail-closed at the Lean importer.
A-INB-dependent firings remain outside this suite.
