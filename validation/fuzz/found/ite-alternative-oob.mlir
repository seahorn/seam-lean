// CHECK-GAP (numeral-ite): an access out of its object on one ite
// alternative only. sea-vc --seam answers unsat on A-SEP; the static
// out-of-object report covers only accesses outside on every alternative
// (path-insensitive, sea-mlir 0997b89 tools/sea-vc/sea-vc.cpp:5608-5613),
// so nothing is reported; --seam-check checks under the in-bounds
// conditions and finds every firing valid.
// g = 1: q = heap.3 - 2 = 51 = heap.2[1]. The store through heap.3's
// provenance and the memset through heap.2 meet in cell 51: A-SEP fails.
//   sea-vc F                     -> sat (replay assert-failed)
//   sea-vc F --seam --seam-stats -> unsat (assume.a-sep: seam=1, no warning)
//   sea-vc F --seam --seam-check -> unsat, invalid=0
//   sea-run F --input=1=1        -> assert-failed
// Found by validation/fuzz (seed 30718, mode keyed), minimized by hand.
!am = !sea.mem<!sea.addr<8>, i8>
sea.program @ite_alt {
  %o2 = sea.segment "heap.2" base 50 : i8 size 2 : i8 align 1 kind "heap" : !sea.addr<8>
  %o3 = sea.segment "heap.3" base 53 : i8 size 16 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %cm2 = sea.const -2 : i8
  %p = sea.addr.add %o3, %cm2 : !sea.addr<8>, i8
  %g = sea.nondet "g" [1] : i1
  %q = sea.select %g, %p, %o3 : !sea.addr<8>
  %v = sea.const 117 : i8
  %m1 = sea.store %m0[%q], %v inplace : !am, i8
  %c2 = sea.const 2 : i8
  %w = sea.const -90 : i8
  %m2 = sea.memset %m1[%o2], %w, %c2 inplace : !am
  %x = sea.load %m2[%q] : !am -> i8
  %ok = sea.icmp eq, %x, %v : i8
  sea.assert %ok
  sea.halt
}
