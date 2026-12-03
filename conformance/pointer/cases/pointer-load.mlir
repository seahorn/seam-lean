sea.program @main {
  %raw = sea.nondet "p" [0] : i8 loc("raw")
  %p = sea.addr.from_bits %raw : i8 to !sea.addr<8> loc("p")
  %slot = sea.segment "slot" base 2 : i8 size 1 : i8 align 1 kind "stack" : !sea.addr<8> loc("slot")
  %zero = sea.const 0 : i8 loc("zero")
  %value = sea.const 42 : i8 loc("value")
  %mem = sea.mem.const %zero : !sea.mem<!sea.addr<8>, i8>
  %written = sea.store %mem[%slot], %p inplace : !sea.mem<!sea.addr<8>, i8>, !sea.addr<8>
  %q = sea.load %written[%slot] : !sea.mem<!sea.addr<8>, i8> -> !sea.addr<8> loc("q")
  %data = sea.mem.const %zero : !sea.mem<!sea.addr<8>, i8>
  %filled = sea.store %data[%p], %value inplace : !sea.mem<!sea.addr<8>, i8>, i8
  %read = sea.load %filled[%q] : !sea.mem<!sea.addr<8>, i8> -> i8 loc("read")
  sea.halt
}
