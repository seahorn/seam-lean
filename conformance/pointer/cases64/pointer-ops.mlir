sea.program @main {
  %raw = sea.nondet "p" [0] : i64 loc("raw")
  %p = sea.addr.from_bits %raw : i64 to !sea.addr<64> loc("p")
  %i = sea.nondet "i" [1] : i64 loc("i")
  %one = sea.const 1 : i64 loc("one")
  %q = sea.ptr.index %p [%i, %one] strides [-2, 4] offset -1 : !sea.addr<64>, i64, i64 loc("q")
  %a = sea.addr.add %q, %one : !sea.addr<64>, i64 loc("a")
  %d = sea.addr.diff %a, %p : !sea.addr<64> -> i64 loc("d")
  %e = sea.addr.cmp eq, %a, %p : !sea.addr<64> loc("eq")
  %u = sea.addr.cmp ult, %a, %p : !sea.addr<64> loc("ult")
  %v = sea.addr.to_int %q : !sea.addr<64> to i64 loc("escaped")
  %b = sea.addr.to_bits %q : !sea.addr<64> to i64 loc("bits")
  %r = sea.addr.from_bits %b : i64 to !sea.addr<64> loc("reloaded")
  %s = sea.select %e, %p, %r : !sea.addr<64> loc("chosen")
  sea.halt
}
