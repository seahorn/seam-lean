sea.program @main {
  %g = sea.nondet "choose" [0] : i1 loc("g")
  %p = sea.segment "p" base 18 : i8 size 1 : i8 align 1 kind "stack" : !sea.addr<8> loc("p")
  %q = sea.segment "q" base 52 : i8 size 1 : i8 align 1 kind "stack" : !sea.addr<8> loc("q")
  %pb = sea.addr.to_bits %p : !sea.addr<8> to i8 loc("pb")
  %qb = sea.addr.to_bits %q : !sea.addr<8> to i8 loc("qb")
  %ph = sea.extract %pb[4] : i8 -> i4 loc("ph")
  %pl = sea.extract %pb[0] : i8 -> i4 loc("pl")
  %qh = sea.extract %qb[4] : i8 -> i4 loc("qh")
  %ql = sea.extract %qb[0] : i8 -> i4 loc("ql")
  %nested = sea.select %g, %ph, %qh : i4 loc("nested")
  %hi = sea.select %g, %nested, %qh : i4 loc("hi")
  %lo = sea.select %g, %pl, %ql : i4 loc("lo")
  %bits = sea.concat %hi, %lo : i4, i4 -> i8 loc("bits")
  %result = sea.addr.from_bits %bits : i8 to !sea.addr<8> loc("result")
  sea.halt
}
