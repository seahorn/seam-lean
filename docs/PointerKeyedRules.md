# Keyed-memory rewrite laws

Whole-cell memory has ordinary read-over-write laws, but copying requires a
range decision. A hit reads the source snapshot at `s + (q - d)`; a miss reads
the destination at `q`. `KeyedMemory.copy_hit` and `copy_skip` state these laws
under circular membership and nonmembership respectively. They hold for any
cell type and preserve the entire cell, not just its address.

`copy_zero`, `store_absorb` and `join_same` simplify memories: zero-length copy
leaves the destination unchanged, two stores at one key retain the newest
value, and choosing between identical memories changes nothing. Store
absorption requires the same address key, not equality of the stored values.

The corresponding `KeyedExpr` theorems connect every law to read compilation.
Copy hit/skip use `compileRead_correct`; the other three use `rewrite_read`.
Compiled conclusions preserve addresses because that is the target's
observation. They do not establish historical provenance, even though the
source laws preserve complete records.

## Premises and production

These are the logical equations used by generic whole-cell copy/read and
store/ITE rules. Production reference: sea-mlir 0870370, `SeaMRules.hh:4135-4151` (decided copy), `:4160-4163` (ROW), and
`OpSem.cpp:1351` (join dedup). Production can use A-INB-backed decisions
where these laws require the resulting semantic membership fact. A decided copy step must justify its membership
fact under the recorded path and assumptions. The theorems do not infer that
fact, inspect object metadata, or verify the production decision procedure.
All cells are keyed by byte addresses; copy length is in address units and
has n bits, so length 2^n is not expressible.

This increment does not change the scalar language. One-level integration of
companion reads into the load/guard is the next approved step; arbitrary
nesting is outside that decision.

## Checks

The examples instantiate compiled hit/skip on a wrapping range, refute the
unconditional versions of both rules, and check that absorption retains the
newest record's metadata even when both stored addresses agree. Earlier keyed
examples cover snapshot overlap and self-copy.

```sh
lake build SeaMTest.Pointer.Keyed.Rules
```

All 17 new theorem declarations are audited with only standard Lean axioms.
Both modules have complete empty Lean diagnostics. No executable conformance
or production firing is claimed for these keyed laws.
