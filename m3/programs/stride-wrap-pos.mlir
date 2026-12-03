// From sea-mlir test/VC/seam/seam-stride-k-wrap-pos.mlir at 0997b89.

!am = !sea.mem<!sea.addr<8>, i8>
sea.program @posk {
  %a = sea.segment "heap.1" base 1 : i8 size 100 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %m1 = sea.store %m0[%a], %v7 inplace : !am, i8
  %o2 = sea.const 50 : i8
  %p2 = sea.addr.add %a, %o2 : !sea.addr<8>, i8
  %m2 = sea.store %m1[%p2], %v7 inplace : !am, i8
  %i = sea.nondet "i" [1] : i8
  %c84 = sea.const 84 : i8
  %ie = sea.icmp eq, %i, %c84 : i8
  sea.assume %ie
  %n = sea.ptr.index %a [%i] strides [3] offset 0 nuw : !sea.addr<8>, i8
  %k = sea.const 4 : i8
  %q = sea.addr.add %n, %k : !sea.addr<8>, i8
  %x = sea.load %m2[%q] : !am -> i64
  %z64 = sea.const 0 : i64
  %ok = sea.icmp eq, %x, %z64 : i64
  sea.assert %ok
  sea.halt
}

