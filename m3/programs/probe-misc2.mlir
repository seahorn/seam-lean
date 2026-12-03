!m = !sea.mem<!sea.addr<8>, i8>
!a = !sea.addr<8>
sea.program @main {
  %x = sea.nondet "x" [0] : i8 loc("x")
  %y = sea.nondet "y" [1] : i8 loc("y")
  %b = sea.nondet "b" [2] : i1 loc("b")
  %v = sea.nondet "v" [3] : i32 loc("v")
  %c0 = sea.const 0 : i8
  %c1 = sea.const 1 : i8
  %c3 = sea.const 3 : i8
  %c4 = sea.const 4 : i8
  %g = sea.segment "g" base 16 : i8 size 32 : i8 align 1 kind "stack" : !a loc("g")
  %h = sea.segment "h" base 64 : i8 size 16 : i8 align 1 kind "stack" : !a loc("h")
  %m0 = sea.mem.const %c0 : !m
  %ix = sea.ptr.index %g [%x] strides [4] offset 0 inbounds : !a, i8 loc("ix")
  %iy = sea.ptr.index %g [%y] strides [4] offset 0 inbounds : !a, i8 loc("iy")
  %w1 = sea.store %m0[%ix], %v : !m, i32 loc("w1")
  %r1 = sea.load %w1[%iy] : !m -> i16 loc("r1")
  %r2 = sea.load %w1[%iy] : !m -> i8 loc("r2")
  %sel = sea.select %b, %ix, %h : !a
  %r3 = sea.load %w1[%sel] : !m -> i32 loc("r3")
  %ik = sea.addr.add %ix, %c3 : !a, i8 loc("ik")
  %sk = sea.select %b, %ik, %iy : !a
  %r4 = sea.load %w1[%sk] : !m -> i8 loc("r4")
  %px = sea.addr.add %g, %x : !a, i8
  %ti = sea.addr.to_int %px : !a to i8
  %t3 = sea.sub %ti, %c3 : i8
  %pt = sea.addr.from_int %t3 : i8 to !a
  %q = sea.ptr.index %pt [%y] strides [2] offset 1 : !a, i8 loc("q")
  %r5 = sea.load %w1[%q] : !m -> i8 loc("r5")
  %ss = sea.select %b, %g, %h : !a
  %sq = sea.addr.add %ss, %c4 : !a, i8 loc("sq")
  %r6 = sea.load %w1[%sq] : !m -> i32 loc("r6")
  sea.halt
}
