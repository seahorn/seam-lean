sea.program @main {
  %raw = sea.nondet "p" [0] : i8 loc("raw")
  %p = sea.addr.from_bits %raw : i8 to !sea.addr<8> loc("p")
  %i = sea.nondet "i" [1] : i8 loc("i")
  %one = sea.const 1 : i8 loc("one")
  %q = sea.ptr.index %p [%i, %one] strides [-2, 4] offset -1 : !sea.addr<8>, i8, i8 loc("q")
  %a = sea.addr.add %q, %one : !sea.addr<8>, i8 loc("a")
  %d = sea.addr.diff %a, %p : !sea.addr<8> -> i8 loc("d")
  %e = sea.addr.cmp eq, %a, %p : !sea.addr<8> loc("eq")
  %u = sea.addr.cmp ult, %a, %p : !sea.addr<8> loc("ult")
  %v = sea.addr.to_int %q : !sea.addr<8> to i8 loc("escaped")
  %b = sea.addr.to_bits %q : !sea.addr<8> to i8 loc("bits")
  %r = sea.addr.from_bits %b : i8 to !sea.addr<8> loc("reloaded")
  %s = sea.select %e, %p, %r : !sea.addr<8> loc("chosen")
  sea.halt
}
