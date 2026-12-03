// Rediscovered by the memop mode (seed 200024): a read through heap.1
// at +16 reaches heap.2's cell (placed; +8 before sea-mlir v0.6.1, whose
// placement puts heap.2 at +16), then memhavoc(heap.2, 1), the read
// again. The havoc is dropped under A-SEP: sea-vc F --lower -> unsat,
// reporting assume.a-sep: drop-fresh-memhavoc=1; the placed program ->
// sat, replay assert-failed.
!m = !sea.mem<!sea.ptr<64>, i8>
sea.program @havoc {
  %c2 = sea.const 1 : i64
  %a1 = sea.malloc %c2 align 8 [1] : i64 -> !sea.ptr<64>
  %c4 = sea.const 8 : i64
  %a3 = sea.malloc %c4 align 8 [2] : i64 -> !sea.ptr<64>
  %m5 = sea.mem.nondet "m" [3] : !m
  %c7 = sea.const 16 : i64
  %p6 = sea.ptr.add %a1, %c7 : !sea.ptr<64>, i64
  %x8 = sea.load %m5[%p6] : !m -> i8
  %c9 = sea.const 1 : i64
  %m10 = sea.memhavoc %m5[%a3], %c9 [4] inplace : !m
  %x11 = sea.load %m10[%p6] : !m -> i8
  %ok12 = sea.icmp eq, %x8, %x11 : i8
  sea.assert %ok12
  sea.halt
}
// plain: placed
