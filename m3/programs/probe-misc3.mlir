!m = !sea.mem<!sea.addr<8>, i8>
!a = !sea.addr<8>
sea.program @main {
  %x = sea.nondet "x" [0] : i8
  %y = sea.nondet "y" [1] : i8
  %b = sea.nondet "b" [2] : i1
  %v = sea.nondet "v" [3] : i8
  %c0 = sea.const 0 : i8
  %c1 = sea.const 1 : i8
  %c2 = sea.const 2 : i8
  %g = sea.segment "g" base 16 : i8 size 32 : i8 align 1 kind "stack" : !a
  %h = sea.segment "h" base 64 : i8 size 16 : i8 align 1 kind "stack" : !a
  %m0 = sea.mem.const %c0 : !m
  %ti = sea.addr.to_int %g : !a to i8
  %o = sea.select %b, %c1, %c2 : i8
  %s = sea.add %ti, %o : i8 loc("s")
  %sx = sea.add %s, %x : i8 loc("sx")
  %pf = sea.addr.from_int %sx : i8 to !a
  %st = sea.store %m0[%pf], %v : !m, i8
  %r1 = sea.load %st[%g] : !m -> i8 loc("r1")
  %tx = sea.add %ti, %x : i8
  %ty = sea.add %ti, %y : i8
  %e = sea.icmp eq, %tx, %ty : i8 loc("e")
  %d = sea.sub %tx, %ti : i8 loc("d")
  %th = sea.addr.to_int %h : !a to i8
  %sel = sea.select %b, %tx, %th : i8
  %e2 = sea.icmp eq, %sel, %ty : i8 loc("e2")
  %py = sea.addr.add %g, %y : !a, i8
  %r2 = sea.load %st[%py] : !m -> i8 loc("r2")
  sea.halt
}
