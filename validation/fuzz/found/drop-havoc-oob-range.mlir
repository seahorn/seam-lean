// CHECK-GAP (numeral): sea-drop-fresh-memhavoc erases a memhavoc whose range
// leaves its object (length 12 on a 2-byte malloc; 8 before sea-mlir v0.6.1,
// whose placement puts heap.2 at +8). The drop is counted as
// A-SEP reliance (sea-mlir 0997b89 lib/Transforms/DropFreshMemHavoc.cpp:
// 282-284, rangeInObject false) and reported as `assume.a-sep:
// drop-fresh-memhavoc=1`, but the static out-of-object report runs on the
// lowered program, where the havoc is gone: no warning, although the
// violation is numeral (the pass itself knows the range is not in the
// object). On the placed program (no drop) `--seam` warns
// `seam.out-of-object-at: ... memhavoc ... lands=object`.
// Execution: the havoc through heap.1 rewrites heap.2's cell, read through
// heap.2 before and after: A-SEP fails.
//   sea-vc F --lower                     -> unsat, assume.a-sep: drop-fresh-memhavoc=1
//   sea-vc F --lower --seam --seam-stats -> unsat, a-sep seam=0 drop-fresh-memhavoc=1,
//                                           no vc.seam-out-of-object warning
//   P=placed: sea-opt --sea-lower-tracking --sea-lower-fat-pointers --sea-place-static F
//   sea-vc P --lower                     -> sat, replay assert-failed
//   sea-vc P --lower --seam              -> unsat with the out-of-object warning (lands=object)
//   sea-run F --missing=zero             -> error: memory access out of bounds (offset 11 in heap.1)
// Found by validation/fuzz (mode memop, seed 601172, lower-only), reduced by hand.
!m = !sea.mem<!sea.ptr<64>, i8>
sea.program @main {
  %c2 = sea.const 2 : i64
  %a = sea.malloc %c2 align 1 [1] : i64 -> !sea.ptr<64>
  %c4 = sea.const 4 : i64
  %b = sea.malloc %c4 align 4 [2] : i64 -> !sea.ptr<64>
  %m0 = sea.mem.nondet "m" [3] : !m
  %x = sea.load %m0[%b] : !m -> i8
  %c8 = sea.const 12 : i64
  %m1 = sea.memhavoc %m0[%a], %c8 [4] inplace : !m
  %y = sea.load %m1[%b] : !m -> i8
  %ok = sea.icmp eq, %x, %y : i8
  sea.assert %ok
  sea.halt
}
// plain: placed
