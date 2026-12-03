# Interval-based address separation

Two addresses with disjoint signed intervals cannot be equal. The intervals
have inclusive endpoints, so their separation test is strict. Same-base pointer
views use the same argument on their offsets after cancelling the common base;
the base addition itself may wrap.

`address_ne_of_intervals` is the arithmetic fact. `Term.ptrEq_interval_apart`
and `Term.ptrEq_offset_intervals` lift it to typed comparisons under explicit
interval and view equations. `Term.row_skip_intervals` supplies the byte-memory
read-over-write consequence. Start-address intervals alone do not establish
wide-span separation.

`address_add_interval` gives sum bounds only when both summed endpoints fit
the signed n-bit range (and the width is positive). Without that condition the interval must be justified differently;
`address_top` supplies the always-valid full signed interval. This states the
logical basis of wrap-to-top, not an implementation of an abstract interpreter.
The universal sum-bound statement with the no-wrap condition removed is refuted
by a Lean counterexample.

Reference: sea-mlir 0870370, SeaMRules.hh::armDisjoint and AddrRangeMap.hh.
These schemas address the logical interval-separation content of arm.skip.
They do not prove ARM's inferred bounds or its transfer functions. Those bounds
are explicit premises; an unconditional production decision must justify them
universally. Cross-object A-INB reasoning uses the existing object-separation
theorems rather than being inferred from this interval model. Composing those
theorems pairwise over several possible bases on each side has not been written.

ARM describes `t = b + o mod 2^n` with a signed offset `o` in `[lo, hi]`;
the absolute key uses base zero. Premise-free separation requires either both
maps to be absolute-only or each map to have one entry under the same key.
A mixed absolute/base pair is unknown. Production uses ARM only for ROW
comparisons, including as a fallback when `eqPairs` exceeds `maxDecideLeaves`.
The program-comparison equations here are valid more generally, but production
does not apply ARM to them.

The initial unsigned statements were true but missed signed intervals crossing
zero. The replacement covers them: `straddle_apart` handles the ordinary
ARM interval `[-1, 1]` for `ite(c, 254, 0) + 1` at width eight, separated from
`2`; no single unsigned interval can express that separation.

Validation:

```sh
lake build SeaMTest.Pointer.Decide.Intervals
```

The 13 declarations are audited; both modules have complete empty Lean diagnostics.
Examples include compiled byte skip, a wrapping common base, overflow invalidating
ordinary sum bounds, and a shared endpoint that cannot establish disequality.
No production firing or conformance run is claimed; existing semantics are unchanged.
