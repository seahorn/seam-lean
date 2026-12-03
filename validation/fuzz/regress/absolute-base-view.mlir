// A ptr.index over an absolute base (addr.from_int 1) whose stride-1
// index is to_bits(heap.1): the flat form 1 + heap.1 is heap.1 + 1 = 28,
// heap.2[0]. cmp.diff-base separates it from the store through heap.2 on
// A-SEP; no static out-of-object report; --seam-check warns only of a
// vacuous premise (not counted). The arm-nodebase.mlir class without the
// ite (the view route).
!am = !sea.mem<!sea.addr<8>, i8>
sea.program @n1 {
  %o1 = sea.segment "heap.1" base 27 : i8 size 1 : i8 align 1 kind "heap" : !sea.addr<8>
  %o2 = sea.segment "heap.2" base 28 : i8 size 8 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v = sea.const 7 : i8
  %m1 = sea.store %m0[%o2], %v inplace : !am, i8
  %x = sea.addr.to_bits %o1 : !sea.addr<8> to i8
  %c1 = sea.const 1 : i8
  %zp = sea.addr.from_int %c1 : i8 to !sea.addr<8>
  %q = sea.ptr.index %zp [%x] strides [1] offset 0 : !sea.addr<8>, i8
  %r = sea.load %m1[%q] : !am -> i8
  %ok = sea.icmp eq, %r, %z : i8
  sea.assert %ok
  sea.halt
}
