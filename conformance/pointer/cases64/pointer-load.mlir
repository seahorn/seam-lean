sea.program @main {
  %raw = sea.nondet "p" [0] : i64 loc("raw")
  %p = sea.addr.from_bits %raw : i64 to !sea.addr<64> loc("p")
  %slot = sea.segment "slot" base 2 : i64 size 1 : i64 align 1 kind "stack" : !sea.addr<64> loc("slot")
  %zero = sea.const 0 : i8 loc("zero")
  %value = sea.const 42 : i8 loc("value")
  %mem = sea.mem.const %zero : !sea.mem<!sea.addr<64>, i8>
  %written = sea.store %mem[%slot], %p inplace : !sea.mem<!sea.addr<64>, i8>, !sea.addr<64>
  %q = sea.load %written[%slot] : !sea.mem<!sea.addr<64>, i8> -> !sea.addr<64> loc("q")
  %data = sea.mem.const %zero : !sea.mem<!sea.addr<64>, i8>
  %filled = sea.store %data[%p], %value inplace : !sea.mem<!sea.addr<64>, i8>, i8
  %read = sea.load %filled[%q] : !sea.mem<!sea.addr<64>, i8> -> i8 loc("read")
  sea.halt
}
