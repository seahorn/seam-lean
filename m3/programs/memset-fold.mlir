// From sea-mlir test/Transforms/expand-memset-fold.mlir at 0997b89.

sea.program @main {
  %m0 = sea.mem.nondet "r" [0] : !sea.mem<!sea.addr<8>, i8>
  %a = sea.const 5 : i8
  %b = sea.const 4 : i8
  %n = sea.mul %a, %b : i8
  %p = sea.const 16 : i8
  %pa = sea.addr.from_int %p : i8 to !sea.addr<8>
  %v = sea.const 0 : i8
  %m1 = sea.memset %m0[%pa], %v, %n inplace : !sea.mem<!sea.addr<8>, i8>
  %q = sea.const 35 : i8
  %qa = sea.addr.from_int %q : i8 to !sea.addr<8>
  %x = sea.load %m1[%qa] : !sea.mem<!sea.addr<8>, i8> -> i8
  %ok = sea.icmp eq, %x, %v : i8
  sea.assert %ok
  sea.halt
}

