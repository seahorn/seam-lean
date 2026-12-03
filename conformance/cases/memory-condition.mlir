sea.program @main {
  %v0 = sea.mem.nondet "memory" [3] : !sea.mem<!sea.addr<8>, i8> loc("v0")
  %v1 = sea.nondet "input" [0] : i8 loc("v1")
  %v2 = sea.nondet "input" [1] : i8 loc("v2")
  %v3 = sea.nondet "input" [2] : i8 loc("v3")
  %v4 = sea.addr.from_int %v1 : i8 to !sea.addr<8> loc("v4")
  %v5 = sea.load %v0[%v4] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("v5")
  %v6 = sea.icmp eq, %v5, %v3 : i8 loc("v6")
  %v7 = sea.select %v6, %v1, %v2 : i8 loc("v7")
  %v8 = sea.addr.from_int %v7 : i8 to !sea.addr<8> loc("v8")
  %v9 = sea.store %v0[%v8], %v3 inplace : !sea.mem<!sea.addr<8>, i8>, i8 loc("v9")
  %v10 = sea.load %v9[%v4] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("v10")
  %v11 = sea.load %v9[%v8] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("v11")
  %v12 = sea.const 1 : i1 loc("v12")
  sea.assert %v12
  sea.halt
}
