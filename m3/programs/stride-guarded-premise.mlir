// From sea-mlir test/VC/seam/seam-stride-guarded-premise.mlir at 0997b89.

!am = !sea.mem<!sea.addr<8>, i8>
sea.program @vac {
  %a = sea.segment "heap.1" base 1 : i8 size 200 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %o = sea.const 50 : i8
  %p = sea.addr.add %a, %o : !sea.addr<8>, i8
  %m1a = sea.store %m0[%p], %v7 inplace : !am, i8
  %o2 = sea.const 100 : i8
  %p2 = sea.addr.add %a, %o2 : !sea.addr<8>, i8
  %m1 = sea.store %m1a[%p2], %v7 inplace : !am, i8
  %i = sea.nondet "i" [1] : i8
  %h = sea.const 100 : i8
  %j = sea.add %i, %h : i8
  %b43 = sea.const 43 : i8
  %c = sea.icmp ult, %i, %b43 : i8
  %n1 = sea.ptr.index %a [%i] strides [3] offset 0 nusw : !sea.addr<8>, i8
  %n2 = sea.ptr.index %a [%j] strides [3] offset 0 nusw : !sea.addr<8>, i8
  %q = sea.select %c, %n1, %n2 : !sea.addr<8>
  %x = sea.load %m1[%q] : !am -> i8
  %ok = sea.icmp eq, %x, %z : i8
  sea.assert %ok
  sea.halt
}

