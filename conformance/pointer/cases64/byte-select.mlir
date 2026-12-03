sea.program @main {
  %zero = sea.const 0 : i8 loc("zero")
  %m = sea.mem.const %zero : !sea.mem<!sea.addr<64>, i8>
  %a = sea.nondet "a" [0] : i64 loc("a")
  %b = sea.nondet "b" [1] : i64 loc("b")
  %v = sea.nondet "v" [2] : i8 loc("v")
  %p = sea.addr.from_int %a : i64 to !sea.addr<64>
  %q = sea.addr.from_int %b : i64 to !sea.addr<64>
  %m1 = sea.store %m[%p], %v inplace : !sea.mem<!sea.addr<64>, i8>, i8
  %x = sea.load %m1[%q] : !sea.mem<!sea.addr<64>, i8> -> i8 loc("x")
  %c = sea.icmp eq, %a, %b : i64 loc("c")
  %y = sea.select %c, %v, %zero : i8 loc("y")
  %ok = sea.icmp eq, %x, %y : i8 loc("ok")
  sea.assert %ok
  sea.halt
}
