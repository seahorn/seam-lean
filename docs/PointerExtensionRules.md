# Zero and sign extension

The canonical erased-target statements now live in TargetExtensionRules.lean.
This page also describes the retained source-level lemmas. See
TargetScalarRules.md for the representation and review boundary.

Extension adds high bits while preserving the original low bits. Zero extension
adds zeros. Sign extension repeats the original sign bit. These operations have
small views in the existing language, so this increment adds no AST constructor.

zeroExtendBy extra x concatenates an extra-bit zero with x. signExtendBy extra x
uses a Boolean test of the one-bit sign extract to choose an extra-bit all-ones
or zero prefix, then concatenates x. Both return width extra + sourceWidth.
The parameter is a number of added bits, not an unchecked target width.

## Meaning and edge cases

signBit_eval equates the extracted sign-bit test with BitVec.msb.
zeroExtendBy_eval and signExtendBy_eval equate the views with BitVec.setWidth
and BitVec.signExtend at the result width. These hold for arbitrary source
terms and environments.

The literal equations then justify folding the views to the corresponding
BitVec numeral. Separate equations show that adding zero bits is identity
(up to the width cast), and that reading the original low bits recovers x.

The mathematical model also permits width zero. Its sign bit is false and
both extensions of the empty source yield zero. This convention is explicit;
it does not claim that production admits width-zero BVs. A concrete boundary
example distinguishes 0x80 extended to sixteen bits: zero extension gives
0x0080 and sign extension gives 0xff80.

## Production correspondence

At sea-mlir 0870370, BvRules.hh:148–177 implements bv.zext.num and bv.sext.num.
The output numeral is computed at the requested target width; sign extension
first interprets the source numeral as signed. The new literal equations state
the required results for non-narrowing extensions.

Production stores the target width, whereas the views take extra bits. A
future importer must require targetWidth ≥ sourceWidth, use their difference,
and insert the corresponding width cast. For sign extension it must also
enforce the production source-width validity condition before interpreting the
sign bit. This increment does not add that importer, prove its checks, or
verify the C++ numeral computation.

The general evaluation equations support such a translation, but they do not
by themselves connect an exported extension node to the view. No checked
production firing or executable conformance is claimed.

## Checks

```sh
lake build SeaM.Pointer.Scalar.Extension
```

All eleven declarations have axiom audit output and complete Lean diagnostics.
Only existing syntax, semantics and compilation transport are used.

Target.zeroExtendTo and signExtendTo now take the recorded target width and
a proof that sourceWidth ≤ targetWidth; their evaluation and literal-fold
lemmas state the result directly at that width. Production checks the inequality
in ExprOpBv.hh:348–355 (0870370). At 0870370 the rule itself refuses sourceWidth < 1 or targetWidth < sourceWidth.
The zero-width model convention does not claim a production firing at width zero.
