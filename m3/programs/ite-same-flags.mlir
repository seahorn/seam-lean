!am = !sea.mem<!sea.addr<8>, i8>
sea.program @itesame {
  %a = sea.segment "heap.1" base 16 : i8 size 16 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %o = sea.const 1 : i8
  %p = sea.addr.add %a, %o : !sea.addr<8>, i8
  %m1a = sea.store %m0[%p], %v7 inplace : !am, i8
  %o2 = sea.const 2 : i8
  %p2 = sea.addr.add %a, %o2 : !sea.addr<8>, i8
  %m1 = sea.store %m1a[%p2], %v7 inplace : !am, i8
  %x = sea.nondet "x" [1] : i8
  %c = sea.nondet "c" [2] : i1
  %n = sea.ptr.index %a [%x] strides [3] offset 0 nusw : !sea.addr<8>, i8
  %u = sea.ptr.index %a [%x] strides [3] offset 0 : !sea.addr<8>, i8
  %q = sea.select %c, %n, %u : !sea.addr<8>
  %y = sea.load %m1[%q] : !am -> i8
  %ok = sea.icmp eq, %y, %z : i8
  sea.assert %ok
  sea.halt
}
