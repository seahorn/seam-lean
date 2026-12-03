// CHECK-GAP (symbolic): an access whose offset is symbolic (a nondet fixed
// only by an assume) leaves its object into another object. sea-vc --seam
// answers unsat on A-SEP; the static out-of-object report sees numeral
// offsets only, --seam-check-inb-premise does not warn, and --seam-check
// checks under the in-bounds conditions (all firings valid).
// i = 8: p = heap.1 + 8 = 24 = heap.2[0]; the store through heap.1 and the
// load through heap.2 meet in cell 24: A-SEP fails.
//   sea-vc F                     -> sat (replay assert-failed)
//   sea-vc F --seam --seam-stats -> unsat (assume.a-sep: seam=1, no warning)
//   sea-run F --input=1=8        -> assert-failed
// The class of the fuzzer's `gap=symbolic` hits (by far the most common).
!am = !sea.mem<!sea.addr<8>, i8>
sea.program @sym_oob {
  %o1 = sea.segment "heap.1" base 16 : i8 size 8 : i8 align 1 kind "heap" : !sea.addr<8>
  %o2 = sea.segment "heap.2" base 24 : i8 size 8 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %i = sea.nondet "i" [1] : i8
  %c8 = sea.const 8 : i8
  %e = sea.icmp eq, %i, %c8 : i8
  sea.assume %e
  %p = sea.addr.add %o1, %i : !sea.addr<8>, i8
  %v = sea.const 7 : i8
  %m1 = sea.store %m0[%p], %v inplace : !am, i8
  %x = sea.load %m1[%o2] : !am -> i8
  %ok = sea.icmp eq, %x, %z : i8
  sea.assert %ok
  sea.halt
}
