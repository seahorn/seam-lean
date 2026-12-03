// Rediscovered by the memop mode (seed 600560): a read of a fresh malloc,
// memhavoc of it, a read again. sea-drop-fresh-memhavoc drops the havoc
// (fresh() walks updates only), no premise is reported. sea-vc F --lower
// -> unsat; the placed program (no drop) -> sat, replay assert-failed.
!m = !sea.mem<!sea.ptr<64>, i8>
sea.program @havoc {
  %c2 = sea.const 4 : i64
  %a1 = sea.malloc %c2 align 1 [1] : i64 -> !sea.ptr<64>
  %m3 = sea.mem.nondet "m" [2] : !m
  %x4 = sea.load %m3[%a1] : !m -> i8
  %c5 = sea.const 4 : i64
  %m6 = sea.memhavoc %m3[%a1], %c5 [3] inplace : !m
  %x7 = sea.load %m6[%a1] : !m -> i8
  %ok8 = sea.icmp eq, %x4, %x7 : i8
  sea.assert %ok8
  sea.halt
}
// plain: placed
