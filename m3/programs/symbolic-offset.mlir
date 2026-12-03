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
