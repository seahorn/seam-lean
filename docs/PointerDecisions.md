# Address decisions

An address comparison can become simpler without knowing the addresses. A shared
summand cancels. A known modular difference decides equality. A linear difference
whose variable part is divisible by eight and whose constant part is not cannot
be zero. Layout decisions take a different route: they use explicit equations
that identify the addresses with placed values.

`SeaM/Pointer/Decide/Equality.lean` proves these logical schemas. It takes any extracted
view or linear form as a semantic premise; it does not implement or verify the
procedure that extracts it.

## Cancellation and layout

`Term.eq_of_common_summand` states cancellation under two semantic equations
for the input sums, covering flattened or reordered forms. `Term.eq_cancel_numeral`
shows the numeral-moving form `S₁+c₁ = S₂+c₂` becoming `S₁+(c₁-c₂) = S₂`.
`Term.eq_cancel_add` proves `(b+x = b+y) = (x=y)` as a Boolean equation for
arbitrary bit-vector width. Addition is modular, so no no-wrap promise is needed.
`Term.ptrEq_common_address` applies the same equation to pointers under the two
premises `addr(p)=b+x` and `addr(q)=b+y`. Only addresses matter; pointer records
and metadata need not agree.

`Term.ptrEq_constant_difference` decides pointer equality under the premise
`addr(p)-addr(q)=d`, returning whether `d` is zero. This covers both equal and
unequal constant differences, including wraparound.

`Term.ptrEq_layout` assumes both layout equations, `addr(p)=a` and `addr(q)=b`,
and returns the Boolean comparison of their placed bit-vector values. It does
not infer placement from pointer metadata or from the fact that terms name
different objects. The registry and any offset calculations must justify those
equations separately. Each production premise combines a view equation
`addr(p)=base+offset` with the registry placement `base=numeral`; the placed
address includes the modular offset. Production only uses this decision on
eligible ROW comparisons, but those strategy restrictions are not needed by the
logical theorem.

## Congruence

Suppose the modular difference is

```
addr(p) - addr(q) = Σ cᵢ*xᵢ + d.
```

Choose a natural number `k` such that:

1. `k` divides the address-space size `2^n`;
2. `k` divides every coefficient's unsigned value;
3. `k` does not divide the constant's unsigned value.

Then `addr(p) ≠ addr(q)`. The first condition ensures that reduction modulo
`2^n` preserves divisibility by `k`. Each product and their sum stay divisible;
adding `d` gives a nonzero residue. Equal addresses would instead have difference
zero, a contradiction.

`linearValue` denotes the finite modular sum. `linearValue_dvd` proves the
variable-part divisibility, and `address_ne_of_linear_difference` proves the
result above. `Term.ptrEq_linear_apart` lifts it to the typed Boolean rewrite.
Coefficients are bit-vectors; negative integer coefficients use their modular
representatives. Repeated variables and zero coefficients need no special case.

Production fires with `k = 2^t`, `1 ≤ t ≤ n-1`, using trailing zeros of the
coefficients. It excludes the constant-only endpoint `t=n` and the vacuous
endpoint `t=0`. The divisor condition is sufficient for this theorem, not a
claim of the weakest possible assumptions in degenerate cases (for example,
coefficients forced to zero by a divisor larger than the modulus). The theorem admits any divisor of `2^n` and needs no
proof of that selection strategy. It is a sufficient condition for disequality,
not a complete equality decision procedure.

## Production correspondence

Reference: sea-mlir `0870370`,
`include/sea/Expr/SeaMRules.hh`: `eq`, `decidePairUncached`, `incongruent`.

| Production schema | Logical result |
|---|---|
| `cmp.same-base` | `ptrEq_common_address` under address-view equations |
| `cmp.cancel` (residual comparison) | `eq_of_common_summand` under two sum equations; `eq_cancel_numeral` for numeral movement |
| `cmp.cancel` (constant decision) | `ptrEq_constant_difference` |
| `cmp.layout` | `ptrEq_layout` under both placement equations |
| `cmp.congruence` | `ptrEq_linear_apart` under the linear-difference equation and numerical conditions |

The semantic equations in these premises are obligations, not automatically
trusted consequences of an exported view. A future universal firing checker
must justify them universally. Evaluating them at selected valuations provides
conformance evidence only. No C++ normalization, recognizer, cache, trailing-zero
algorithm or firing exporter is verified here.

This is separate from wide read-over-write congruence: that theorem uses a known
alignment residue to replace a wide overlap question with start equality. The
new congruence theorem establishes that two addresses cannot be equal.

## Validation and remaining scope

```sh
lake build SeaMTest.Pointer.Decide.Equality
```

All 23 theorem declarations are audited. The examples include a symbolic,
compiled `8*x+1 ≠ 0` result at width eight, modular cancellation, constant-difference
decision and equal layout values. Counterexamples show that a divisor of the
coefficients which does not divide `2^n` is insufficient (`3*85+1` wraps to zero
at width eight), and a divisible constant does not establish disequality. The no-apart theorems
explicitly refute the universal statement with each condition removed. A
two-atom example proves `b+8x+1 != b+8y` using coefficient 248 for -8, and the
constant-difference examples exercise both Boolean outcomes.

The two new modules have complete, empty Lean diagnostics. No semantics changed;
no new production firing or conformance run is claimed. The evidence directory
contains the audit, diagnostics and source hashes.

This increment covers the cancellation, layout and linear-congruence logical
schemas. It does not complete ARM interval reasoning, shadow/keyed-memory rules,
conditional index promises or R-STRIDE. Address-equality completeness remains
parked, as does verification of C++ implementation details.
