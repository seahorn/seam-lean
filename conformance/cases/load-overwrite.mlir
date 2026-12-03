sea.program @main {
  %v0 = sea.const 17 : i8 loc("v0")
  %v1 = sea.mem.const %v0 : !sea.mem<!sea.addr<8>, i8> loc("v1")
  %v2 = sea.nondet "input" [0] : i8 loc("v2")
  %v3 = sea.nondet "input" [2] : i8 loc("v3")
  %v4 = sea.addr.from_int %v2 : i8 to !sea.addr<8> loc("v4")
  %v5 = sea.load %v1[%v4] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("v5")
  %v6 = sea.store %v1[%v4], %v3 inplace : !sea.mem<!sea.addr<8>, i8>, i8 loc("v6")
  %v7 = sea.load %v6[%v4] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("v7")
  %v8 = sea.const 1 : i1 loc("v8")
  sea.assert %v8
  sea.halt
}
