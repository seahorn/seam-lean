// R-STRIDE after ptrindex.merge (mod 2^8) + pull-ite + absorb-k.
// q = ite(g, a[3i], load(slot)) + 100 + 100 with load(slot) = a[3h]; the two
// addr.adds fold mod 256 into c = 200 at construction, the loaded leaf resolves
// to a promised node, the node is pushed into the ite, and absorb-k writes
// K = signed(200) = -56 on both promised leaves. Every leaf is then a promised
// node over a: R-STRIDE eligible with K = -56 in the window [-224, 16].
// At i = 1, g true: q = 16 + 3 + 200 = 219 = a + 203 (integer, no wrap), the
// cell of the 7 store (written as a + 100 + 103). Correct: x = 7, the
// assert fails: sat. Every access has integer offset (components read signed,
// summed in Z) inside [0, 256 - base): integer A-NOWRAP holds.
!am = !sea.mem<!sea.addr<8>, i8>
sea.program @absorbk3 {
  %a = sea.segment "heap.1" base 16 : i8 size 16 : i8 align 1 kind "heap" : !sea.addr<8>
  %sl = sea.segment "slot" base 100 : i8 size 1 : i8 align 1 kind "heap" : !sea.addr<8>
  %z = sea.const 0 : i8
  %m0 = sea.mem.const %z : !am
  %v7 = sea.const 7 : i8
  %oa = sea.const 100 : i8
  %ob = sea.const 103 : i8
  %pa = sea.addr.add %a, %oa : !sea.addr<8>, i8
  %p = sea.addr.add %pa, %ob : !sea.addr<8>, i8
  %m1a = sea.store %m0[%p], %v7 inplace : !am, i8
  %o2 = sea.const 1 : i8
  %p2 = sea.addr.add %a, %o2 : !sea.addr<8>, i8
  %m1 = sea.store %m1a[%p2], %v7 inplace : !am, i8
  %i = sea.nondet "i" [1] : i8
  %one = sea.const 1 : i8
  %ie = sea.icmp eq, %i, %one : i8
  sea.assume %ie
  %h = sea.nondet "h" [3] : i8
  %j = sea.nondet "j" [2] : i8
  %g = sea.icmp eq, %j, %z : i8
  sea.assume %g
  %n = sea.ptr.index %a [%i] strides [3] offset 0 nusw : !sea.addr<8>, i8
  %n2 = sea.ptr.index %a [%h] strides [3] offset 0 nusw : !sea.addr<8>, i8
  %pm0 = sea.mem.nondet "pm" [4] : !am
  %pm1 = sea.store %pm0[%sl], %n2 inplace : !am, !sea.addr<8>
  %u = sea.load %pm1[%sl] : !am -> !sea.addr<8>
  %s = sea.select %g, %n, %u : !sea.addr<8>
  %k = sea.const 100 : i8
  %q1 = sea.addr.add %s, %k : !sea.addr<8>, i8
  %q = sea.addr.add %q1, %k : !sea.addr<8>, i8
  %x = sea.load %m1[%q] : !am -> i8
  %ok = sea.icmp eq, %x, %z : i8
  sea.assert %ok
  sea.halt
}
