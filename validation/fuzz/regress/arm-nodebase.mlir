!am = !sea.mem<!sea.addr<64>, i8>
sea.program @c1c {
  %b1 = sea.segment "heap.1" base 4096 : i64 size 16 : i64 align 1 kind "heap" : !sea.addr<64>
  %b2 = sea.segment "heap.2" base 4112 : i64 size 16 : i64 align 1 kind "heap" : !sea.addr<64>
  %b3 = sea.segment "heap.3" base 8192 : i64 size 16 : i64 align 1 kind "heap" : !sea.addr<64>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %c16 = sea.const 16 : i64
  %zp = sea.addr.from_int %c16 : i64 to !sea.addr<64>
  %c = sea.nondet "c" [1] : i1
  %pb = sea.select %c, %b1, %b3 : !sea.addr<64>
  %x = sea.addr.to_bits %pb : !sea.addr<64> to i64
  %q = sea.ptr.index %zp [%x] strides [1] offset 0 : !sea.addr<64>, i64
  %m1 = sea.store %m0[%q], %v7 inplace : !am, i8
  %r = sea.load %m1[%b2] : !am -> i8
  %ok = sea.icmp eq, %r, %z : i8
  sea.assert %ok
  sea.halt
}
