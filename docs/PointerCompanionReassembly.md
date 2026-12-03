# Reassembling companion pointers

A split load may leave slices of a pointer joined by concat. The earlier
SliceAssembly certificate handles old Term syntax. CompanionSliceAssembly
supplies the same interval argument for CompanionExpr, where the original
pointer may come from a keyed read or a conditional reconstruction.

The certificate records one original bit-vector, an interval, and a tree
representing that interval. A leaf extracts the interval; whole uses the
original value; join places the higher adjacent interval above the lower
one; cast changes only a proved equality of widths. The sound theorem uses
the same BitVec adjacent-extract identity as the earlier certificate.
No new memory semantics or traversal algorithm is introduced.

A certificate covering exactly the pointer width proves that fromBits of
the tree has the original address. compiled transports this equation through
the existing companion compiler. Neither theorem equates pointer records:
fromBits produces a raw pointer, and the original may carry metadata.
A concrete keyed-read example has equal reconstructed addresses and unequal
records.

## Conditional reconstruction

CompanionExpr.resolve_cases splits on a Boolean companion expression.
Each branch gets the caller’s premise and the branch condition, over both
the scalar and keyed environments. Branch proofs can therefore simplify
repeated conditions before supplying interval certificates. Nested uses
retain the outer premise. A repeated-condition example proves the resolved
address and its compiled equality.

The certificates describe equations. They do not implement condition
selection, the production split budget, or recognition of contiguous
extracts. Nor does an arbitrary byte load automatically acquire a certificate:
prior memory equations must establish that the bytes are slices of the
same original value. Metadata recovery remains outside this theorem.

## Checks and coverage

Examples cover two-byte reconstruction of a keyed pointer, a nested
24-bit tree with unequal chunks, a repeated conditional, and negative
certificates for swapped bytes and a missing bit. The metadata example
guards against reading address equality as record equality.

The source syntax and compiler are unchanged in this increment.
PointerCompanionReassemblyAudit audits all twelve theorem declarations;
the default build imports the examples. These are universal logical equations
and Lean examples, not a new production conformance run.

This supplies the general wrapper interval-certificate connection.
Ranges and store-map entries through loaded pointers remain open. Final keyed-address substitution and root elimination
remain external, as in the underlying companion compiler.
