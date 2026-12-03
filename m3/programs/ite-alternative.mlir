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
