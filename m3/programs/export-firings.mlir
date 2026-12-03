// From sea-mlir test/SeamExport/firings.mlir at 0997b89.
sea.program @main {
  %zero = sea.const 0 : i8 loc("zero")
  %m0 = sea.mem.const %zero : !sea.mem<!sea.addr<8>, i8> loc("m0")
  %a = sea.segment "a" base 16 : i8 size 4 : i8 align 1 kind "stack" : !sea.addr<8> loc("a")
  %b = sea.segment "b" base 32 : i8 size 4 : i8 align 1 kind "stack" : !sea.addr<8> loc("b")
  %raw = sea.nondet "p" [0] : i8 loc("raw")
  %p = sea.addr.from_bits %raw : i8 to !sea.addr<8> loc("p")
  %m1 = sea.store %m0[%a], %p inplace : !sea.mem<!sea.addr<8>, i8>, !sea.addr<8> loc("m1")
  %k = sea.nondet "k" [1] : i8 loc("k")
  %bk = sea.addr.add %b, %k : !sea.addr<8>, i8 loc("bk")
  %five = sea.const 5 : i8 loc("five")
  %m2 = sea.store %m1[%bk], %five inplace : !sea.mem<!sea.addr<8>, i8>, i8 loc("m2")
  %q = sea.load %m2[%a] : !sea.mem<!sea.addr<8>, i8> -> !sea.addr<8> loc("q")
  %x = sea.load %m2[%q] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("x")
  sea.halt
}

