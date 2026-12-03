// R-STRIDE with an entry outside the object (o = 120 >= size = 16).
// b = 16, size 16, n = 8. N = PTR_INDEX_NUSW(a, i, 24, c=8, K=-120).
// i = -1: O = 8 - 24 = -16, b + O = 0 (P3 ok). Address = 0 - 120 = -120
// = 136 (mod 256) = a + 120, the entry holding 7. Correct answer: sat.
// R-STRIDE: K = -120 in [16+16-256, 16] = [-224, 16]; d = 120 - 8 + 120 =
// 232, gcd 24 does not divide 232 -> skip -> reads 0 -> unsat (wrong).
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
