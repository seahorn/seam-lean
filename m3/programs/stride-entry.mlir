!am = !sea.mem<!sea.addr<8>, i8>
sea.program @oob {
  %a = sea.segment "heap.1" base 16 : i8 size 16 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %o = sea.const 120 : i8
  %p = sea.addr.add %a, %o : !sea.addr<8>, i8
  %m1a = sea.store %m0[%p], %v7 inplace : !am, i8
  %o2 = sea.const 1 : i8
  %p2 = sea.addr.add %a, %o2 : !sea.addr<8>, i8
  %m1 = sea.store %m1a[%p2], %v7 inplace : !am, i8
  %i = sea.nondet "i" [1] : i8
  %m1c = sea.const -1 : i8
  %ie = sea.icmp eq, %i, %m1c : i8
  sea.assume %ie
  %n = sea.ptr.index %a [%i] strides [24] offset 8 nusw : !sea.addr<8>, i8
  %k = sea.const -120 : i8
  %q = sea.addr.add %n, %k : !sea.addr<8>, i8
  %x = sea.load %m1[%q] : !am -> i8
  %ok = sea.icmp eq, %x, %z : i8
  sea.assert %ok
  sea.halt
}
