// Companion access kinds are not mirrored. Each keyed access below has a
// data access at the same address term in its block (the mirror check of
// SeaOpSem::settleKeyed passes), but every data access is a READ. A-SEP
// (SeaMRules.hh:24-27) exempts read/read pairs, so A-SEP, A-NULL and
// A-NOWRAP hold on every program access of this execution (q = A + 8 is B's
// first cell, read through A and through B, never written). The companion
// write at B and the companion read at q are still separated by
// cmp.diff-base (uses: A-SEP): sea-vc answers unsat, the execution fails.
// At sea-mlir 5d4c546 the mirror ignored the kind (a wrong answer); at 56a6d75
// the keyed accesses are counted as program accesses (vc.seam-companion-unmirrored),
// so A-SEP is broken by counted accesses and the oracle classes it EXPECTED.
!m = !sea.mem<!sea.addr<64>, i8>
!k = !sea.mem<!sea.addr<64>, i64, keyed>
sea.program @kind {
  %A = sea.segment "heap.1" base 4096 : i64 size 8 : i64 align 8 kind "heap" : !sea.addr<64>
  %B = sea.segment "heap.2" base 4104 : i64 size 8 : i64 align 8 kind "heap" : !sea.addr<64>
  %m0 = sea.mem.nondet "m" [1] : !m
  %k0 = sea.mem.nondet "k" [2] : !k
  %i = sea.nondet "i" [3] : i64
  %c8 = sea.const 8 : i64
  %ieq = sea.icmp eq, %i, %c8 : i64
  sea.assume %ieq
  %q = sea.addr.add %A, %i : !sea.addr<64>, i64
  %a = sea.const 1 : i64
  %b = sea.const 2 : i64
  %d0 = sea.load %m0[%B] : !m -> i8
  %d1 = sea.load %m0[%q] : !m -> i8
  %k1 = sea.store %k0[%q], %b inplace : !k, i64
  %k2 = sea.store %k1[%B], %a inplace : !k, i64
  %x = sea.load %k2[%q] : !k -> i64
  %ok = sea.icmp eq, %x, %b : i64
  sea.assert %ok
  sea.halt
}
