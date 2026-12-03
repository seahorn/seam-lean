sea.program @main {
  %g = sea.nondet "choose" [0] : i1 loc("g")
  %raw = sea.nondet "raw" [1] : i8 loc("raw")
  %p = sea.segment "p" base 2 : i8 size 1 : i8 align 1 kind "stack" : !sea.addr<8> loc("p")
  %bits = sea.addr.to_bits %p : !sea.addr<8> to i8 loc("bits")
  %choice = sea.select %g, %bits, %raw : i8 loc("choice")
  %q = sea.addr.from_bits %choice : i8 to !sea.addr<8> loc("q")
  sea.halt
}
