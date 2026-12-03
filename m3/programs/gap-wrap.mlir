!am = !sea.mem<!sea.addr<8>, i8>
sea.program @gapwrap {
  %a = sea.segment "heap.1" base 16 : i8 size 16 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %o = sea.const -32 : i8
  %p = sea.addr.add %a, %o : !sea.addr<8>, i8
  %m1 = sea.store %m0[%p], %v7 inplace : !am, i8
  %x = sea.load %m1[%p] : !am -> i8
  %ok = sea.icmp eq, %x, %v7 : i8
  sea.assert %ok
  sea.halt
}
