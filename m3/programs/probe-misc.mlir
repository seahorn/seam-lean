!m = !sea.mem<!sea.addr<8>, i8>
!a = !sea.addr<8>
sea.program @main {
  %x = sea.nondet "x" [0] : i8 loc("x")
  %y = sea.nondet "y" [1] : i8 loc("y")
  %b = sea.nondet "b" [2] : i1 loc("b")
  %v = sea.nondet "v" [3] : i8 loc("v")
  %w = sea.nondet "w" [4] : i8 loc("w")
  %c0 = sea.const 0 : i8
  %c1 = sea.const 1 : i8
  %c2 = sea.const 2 : i8
  %c3 = sea.const 3 : i8
  %c5 = sea.const 5 : i8
  %g = sea.segment "g" base 16 : i8 size 32 : i8 align 1 kind "stack" : !a loc("g")
  %h = sea.segment "h" base 64 : i8 size 16 : i8 align 1 kind "stack" : !a loc("h")
  %m0 = sea.mem.const %c0 : !m
  %g1 = sea.addr.add %g, %c1 : !a, i8
  %g2 = sea.addr.add %g, %c2 : !a, i8
  %g3 = sea.addr.add %g, %c3 : !a, i8
  %g5 = sea.addr.add %g, %c5 : !a, i8
  %s1 = sea.store %m0[%g1], %v : !m, i8
  %s2 = sea.store %s1[%g2], %w : !m, i8
  %s3 = sea.store %s2[%g3], %v : !m, i8
  %r1 = sea.load %s2[%g5] : !m -> i8 loc("r1")
  %s4 = sea.store %s2[%g5], %w : !m, i8
  %r2 = sea.load %s4[%g5] : !m -> i8 loc("r2")
  %px = sea.addr.add %g, %x : !a, i8
  %r3 = sea.load %s3[%px] : !m -> i8 loc("r3")
  %xx = sea.sub %c1, %x : i8
  %pk = sea.addr.add %px, %xx : !a, i8
  %r4 = sea.load %s3[%pk] : !m -> i8 loc("r4")
  %ix = sea.ptr.index %g [%x] strides [1] offset 0 inbounds : !a, i8 loc("ix")
  %ik = sea.addr.add %ix, %c3 : !a, i8 loc("ik")
  %iy = sea.ptr.index %px [%y] strides [2] offset 3 : !a, i8 loc("iy")
  %n1 = sea.ptr.index %g [%c5] strides [100] offset 0 nusw : !a, i8 loc("n1")
  %sel = sea.select %b, %g, %h : !a
  %nn = sea.ptr.index %sel [%x] strides [1] offset 0 : !a, i8 loc("nn")
  %s5 = sea.store %m0[%g], %v : !m, i8
  %r5 = sea.load %s5[%nn] : !m -> i8 loc("r5")
  %ti = sea.addr.to_int %ix : !a to i8
  %t2 = sea.add %ti, %c2 : i8
  %pt = sea.addr.from_int %t2 : i8 to !a
  %r6 = sea.load %s3[%pt] : !m -> i8 loc("r6")
  %e1 = sea.icmp eq, %x, %y : i8
  sea.assume %e1
  %e2 = sea.icmp ult, %x, %c5 : i8
  sea.assert %e2
  %sv = sea.select %b, %x, %y : i8
  %sv2 = sea.add %sv, %c1 : i8 loc("sv2")
  %sp = sea.select %b, %g1, %g2 : !a
  %sp2 = sea.addr.add %sp, %x : !a, i8 loc("sp2")
  %r7 = sea.load %s3[%sp2] : !m -> i8 loc("r7")
  sea.halt
}
