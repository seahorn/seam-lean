#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Program generator for the premise-oracle fuzzer (8-bit addresses).

Placed programs (sea.segment) with a compact layout, so offsets fold mod 2^8
(the idea of sea-mlir utils/fuzz-place.py, PW = 8). The shapes come from the
Lean negative controls and the offset-keeping table of
SeaM/Pointer/ViewRewrites.lean:

  oob     out-of-object pointers into gaps, other objects and across the
          wrap, offsets split over nested addr.add, ite and load-through-slot
  index   ptr.index with strides {1, 3, 24}, nusw / nuw / inbounds / plain,
          constants near +-2^(n-1), then a byte offset (run with
          --seam-stride)
  pair    read/read and read/write pairs on one cell through two
          provenances
  keyed   companion (keyed) accesses mirrored by data accesses of either kind
  havoc   memhavoc (repeated, through ite), memset / memmove, widths 0, 1, 2,
          the object size and 255 (the largest i8 length)
  mix     all of the above
  band    every nondet fixed by an assume (one execution), offsets only in
          the object, at its end, into gaps or wrapped back into the object
          (integer offset +-256); fuzz.py keeps a band program only if the
          premises hold on its execution (A-INB may fail), so a --seam
          answer that differs from plain is a candidate BUG
  alias   band-like (fixed nondets, premises kept by rejection): stores at
          chosen cells of one object (in it, at its end, in a gap, wrapped),
          each written and read back through different routes to the same
          cell: split addr.add numerals, a ptr.index node (strides 1/3/24,
          flags, constant near +-2^(n-1)) plus a byte offset K, an ite of two
          routes, a pointer slot; the read may also be a neighbouring cell
  stride, memop, wide
          targeted modes (R-STRIDE, memory operations and DropFreshMemHavoc,
          mixed widths), see tgen.py
"""

import random

N = 8
MOD = 1 << N
A = f"!sea.addr<{N}>"
MEM = "!am"
KMEM = "!km"
MODES = ["oob", "index", "pair", "keyed", "havoc", "mix", "band", "alias", "stride", "memop", "wide"]
TARGETED = ("stride", "memop", "wide")  # tgen.py


class Gen:
    def __init__(self, rng, mode):
        self.rng = rng
        self.mode = mode
        self.lines = []
        self.n = 0
        self.site = 0
        self.objs = []  # (name, base, size, ssa)
        self.ptrs = []  # ssa names of pointers
        self.vals = []
        self.mem = None
        self.kmem = None
        self.stored = {}  # ptr ssa -> value ssa last stored through it
        self.inputs = []  # site=value of the nondets an assume fixes

    def fresh(self, p="v"):
        self.n += 1
        return f"%{p}{self.n}"

    def emit(self, s):
        self.lines.append("  " + s)

    def site_no(self):
        self.site += 1
        return self.site

    def const(self, v, w=N):
        x = self.fresh("c")
        if w > 1 and self.rng.random() < 0.5:
            v = v % (1 << w)
            if v >= 1 << (w - 1):
                v -= 1 << w
        elif w > 1:
            v = v % (1 << w)
        self.emit(f"{x} = sea.const {v} : i{w}")
        return x

    def nondet(self, w=N, name="i"):
        x = self.fresh(name)
        self.emit(f'{x} = sea.nondet "{name}" [{self.site_no()}] : i{w}')
        return x

    def nondet_eq(self, v):
        """A nondet assumed equal to v (the static check does not see it)."""
        x = self.nondet()
        self.inputs.append(f"{self.site}={v % MOD}")
        c = self.const(v)
        b = self.fresh("b")
        self.emit(f"{b} = sea.icmp eq, {x}, {c} : i{N}")
        self.emit(f"sea.assume {b}")
        return x

    def nondet_bool(self):
        g = self.nondet(1, "g")
        if self.mode in ("band", "alias"):
            c = self.fresh("c")
            bit = self.rng.randint(0, 1)
            self.inputs.append(f"{self.site}={bit}")
            self.emit(f"{c} = sea.const {bit} : i1")
            b = self.fresh("b")
            self.emit(f"{b} = sea.icmp eq, {g}, {c} : i1")
            self.emit(f"sea.assume {b}")
        return g

    # ---- layout

    def layout(self):
        r = self.rng
        k = r.randint(2, 4)
        sizes = [r.choice([0, 1, 2, 3, 4, 4, 8, 8, 16, 24]) for _ in range(k)]
        if r.random() < 0.3:
            # the last object at the top of the space (offsets wrap)
            top = True
        else:
            top = False
        base = r.randint(1, 40)
        for i, s in enumerate(sizes):
            if top and i == k - 1:
                base = max(base, MOD - s - r.randint(0, 3))
            if base + s > MOD - 1:
                break
            name = f"heap.{i + 1}"
            v = self.fresh("o")
            self.emit(
                f'{v} = sea.segment "{name}" base {base} : i{N} size {s} : i{N} '
                f'align 1 kind "heap" : {A}'
            )
            self.objs.append((name, base, s, v))
            self.ptrs.append(v)
            base += s + r.choice([0, 0, 1, 2, 3, 8])
        if r.random() < 0.4:
            # a one-cell slot for pointers
            b = min(base + r.randint(0, 4), MOD - 1)
            v = self.fresh("s")
            self.emit(
                f'{v} = sea.segment "slot" base {b} : i{N} size 1 : i{N} align 1 kind "heap" : {A}'
            )
            self.slot = v
        else:
            self.slot = None

    # ---- pointers

    def target_offset(self, obj):
        """An offset from obj's base: in the object, at its end, into a gap,
        into another object, or across the wrap."""
        r = self.rng
        name, base, size, _ = obj
        kind = r.choice(["in", "end", "gap", "other", "wrap", "far"])
        if self.mode == "band":
            kind = r.choice(["in", "in", "end", "gap", "selfwrap", "selfwrap", "far"])
        if kind == "selfwrap":
            return r.randint(0, max(0, size - 1)) + r.choice([MOD, -MOD])
        if kind == "in" and size > 0:
            return r.randint(0, size - 1)
        if kind == "end":
            return size
        if kind == "gap":
            return size + r.randint(0, 3)
        if kind == "other":
            o = r.choice(self.objs)
            return o[1] - base + r.randint(0, max(0, o[2] - 1))
        if kind == "wrap":
            # base + t outside [0, 256) as an integer, the same cell mod 256
            o = r.choice(self.objs)
            t = o[1] - base + r.randint(0, max(0, o[2] - 1))
            return t + r.choice([MOD, -MOD])
        return r.randint(-200, 200)

    def split(self, t):
        """t as 1-3 summands, each an i8 numeral (printed signed or not)."""
        r = self.rng
        k = r.choice([1, 2, 2, 3])
        parts = []
        for _ in range(k - 1):
            p = r.randint(-128, 127)
            parts.append(p)
            t -= p
        parts.append(t)
        return parts

    def addr_add(self, p, off_ssa):
        q = self.fresh("p")
        self.emit(f"{q} = sea.addr.add {p}, {off_ssa} : {A}, i{N}")
        return q

    def ptr_oob(self, obj=None):
        r = self.rng
        obj = obj or r.choice(self.objs)
        p = obj[3]
        t = self.target_offset(obj)
        for part in self.split(t):
            if r.random() < 0.2:
                o = self.nondet_eq(part)
            else:
                o = self.const(part)
            p = self.addr_add(p, o)
        return p

    def ptr_index(self, obj=None):
        r = self.rng
        obj = obj or r.choice(self.objs)
        s = r.choice([1, 3, 24, 24, 3])
        flag = r.choice(["", " nusw", " nuw", " inbounds", " nusw"])
        iv = r.choice([0, 1, 2, -1, -2, 5, 10, 127, -128, r.randint(-128, 127)])
        i = self.nondet_eq(iv) if r.random() < 0.8 or self.mode == "band" else self.nondet()
        c = r.choice([0, 0, 8, -8, 120, -120, 127, -128, r.randint(-128, 127)])
        idx, strides = [i], [s]
        if r.random() < 0.2:
            j = self.nondet_eq(r.randint(-3, 3))
            idx.append(j)
            strides.append(r.choice([1, 3, 24]))
        q = self.fresh("n")
        self.emit(
            f"{q} = sea.ptr.index {obj[3]} [{', '.join(idx)}] strides "
            f"[{', '.join(map(str, strides))}] offset {c}{flag} : {A}, "
            + ", ".join([f"i{N}"] * len(idx))
        )
        for part in self.split(r.choice([0, 0, -c, 100, -100, r.randint(-128, 127)])) if r.random() < 0.6 else []:
            q = self.addr_add(q, self.const(part))
        return q

    def ptr_ite(self):
        r = self.rng
        a = self.any_ptr(depth=1)
        b = self.any_ptr(depth=1)
        g = self.nondet_bool()
        q = self.fresh("q")
        self.emit(f"{q} = sea.select {g}, {a}, {b} : {A}")
        if r.random() < 0.6:
            for part in self.split(r.randint(-200, 200)):
                q = self.addr_add(q, self.const(part))
        return q

    def ptr_slot(self):
        r = self.rng
        p = self.any_ptr(depth=1)
        slot = self.slot
        if slot is None:
            return p
        if r.random() < 0.5:
            # a separate pointer memory
            pm = self.fresh("pm")
            self.emit(f'{pm} = sea.mem.nondet "pm" [{self.site_no()}] : {MEM}')
            pm1 = self.fresh("pm")
            self.emit(f"{pm1} = sea.store {pm}[{slot}], {p} inplace : {MEM}, {A}")
            mem = pm1
        else:
            m1 = self.fresh("m")
            self.emit(f"{m1} = sea.store {self.mem}[{slot}], {p} inplace : {MEM}, {A}")
            self.mem = m1
            mem = m1
        u = self.fresh("u")
        self.emit(f"{u} = sea.load {mem}[{slot}] : {MEM} -> {A}")
        if r.random() < 0.7:
            for part in self.split(r.randint(-200, 200)):
                u = self.addr_add(u, self.const(part))
        return u

    def ptr_absolute(self):
        """addr.from_int numeral indexed by to_bits of a pointer (the arm-nodebase.mlir shape)."""
        r = self.rng
        p = self.any_ptr(depth=1)
        x = self.fresh("x")
        self.emit(f"{x} = sea.addr.to_bits {p} : {A} to i{N}")
        c = self.const(r.choice([0, 1, 2, 4, 8, 16, r.randint(-128, 127)]))
        z = self.fresh("z")
        self.emit(f"{z} = sea.addr.from_int {c} : i{N} to {A}")
        q = self.fresh("n")
        self.emit(f"{q} = sea.ptr.index {z} [{x}] strides [1] offset 0 : {A}, i{N}")
        return q

    def any_ptr(self, depth=0):
        r = self.rng
        choices = ["base", "oob", "oob", "index"]
        if depth == 0:
            choices += ["ite", "ite", "slot"]
            if r.random() < 0.15:
                choices.append("abs")
        if self.mode == "index":
            choices += ["index"] * 4
        k = r.choice(choices)
        if k == "base":
            return r.choice(self.objs)[3]
        if k == "oob":
            return self.ptr_oob()
        if k == "index":
            return self.ptr_index()
        if k == "ite":
            return self.ptr_ite()
        if k == "slot":
            return self.ptr_slot()
        return self.ptr_absolute()

    def pick_ptr(self):
        if self.ptrs and self.rng.random() < 0.5:
            return self.rng.choice(self.ptrs)
        p = self.any_ptr()
        self.ptrs.append(p)
        return p

    # ---- memory ops

    def store(self, p=None):
        p = p or self.pick_ptr()
        v = self.const(self.rng.randint(1, 255), 8)
        m = self.fresh("m")
        self.emit(f"{m} = sea.store {self.mem}[{p}], {v} inplace : {MEM}, i8")
        self.mem = m
        self.stored[p] = v
        if self.kmem and self.rng.random() < 0.5:
            self.keyed(p)
        return p

    def load(self, p=None):
        p = p or self.pick_ptr()
        x = self.fresh("x")
        self.emit(f"{x} = sea.load {self.mem}[{p}] : {MEM} -> i8")
        self.vals.append((p, x))
        if self.kmem and self.rng.random() < 0.5:
            self.keyed(p)
        return x

    def keyed(self, p):
        r = self.rng
        if r.random() < 0.5:
            v = self.const(r.randint(1, 255), 8)
            k = self.fresh("k")
            self.emit(f"{k} = sea.store {self.kmem}[{p}], {v} inplace : {KMEM}, i8")
            self.kmem = k
            self.kstored[p] = v
        else:
            x = self.fresh("kx")
            self.emit(f"{x} = sea.load {self.kmem}[{p}] : {KMEM} -> i8")
            self.kvals.append((p, x))

    def length(self, p_size=None, symbolic=True):
        r = self.rng
        v = r.choice([0, 1, 2, 4, p_size or 3, 255, r.randint(0, 40)])
        if False and symbolic:  # symbolic lengths: vc.mem-op-symbolic-length
            x = self.nondet()
            k = self.const(r.choice([1, 3, 8, 17]))
            b = self.fresh("b")
            self.emit(f"{b} = sea.icmp ult, {x}, {k} : i{N}")
            self.emit(f"sea.assume {b}")
            return x
        return self.const(v)

    def memop(self):
        r = self.rng
        kind = r.choice(["memhavoc", "memhavoc", "memset", "memmove"])
        if self.mode == "havoc":
            kind = r.choice(["memhavoc", "memhavoc", "memhavoc", "memset", "memmove"])
        p = self.pick_ptr()
        n = self.length(r.choice(self.objs)[2], symbolic=kind == "memhavoc")
        m = self.fresh("m")
        if kind == "memhavoc":
            self.emit(f"{m} = sea.memhavoc {self.mem}[{p}], {n} [{self.site_no()}] inplace : {MEM}")
            if r.random() < 0.4:
                # repeated havoc of the same range
                self.mem = m
                m = self.fresh("m")
                self.emit(f"{m} = sea.memhavoc {self.mem}[{p}], {n} [{self.site_no()}] inplace : {MEM}")
        elif kind == "memset":
            v = self.const(r.randint(0, 255), 8)
            self.emit(f"{m} = sea.memset {self.mem}[{p}], {v}, {n} inplace : {MEM}")
        else:
            q = self.pick_ptr()
            self.emit(f"{m} = sea.memmove {self.mem}[{p}], {self.mem}[{q}], {n} inplace : {MEM}")
        self.mem = m

    def mem_ite(self):
        """memhavoc through an ite address, maybe twice."""
        p = self.ptr_ite()
        self.ptrs.append(p)
        for _ in range(self.rng.choice([1, 2])):
            n = self.length()
            m = self.fresh("m")
            self.emit(f"{m} = sea.memhavoc {self.mem}[{p}], {n} [{self.site_no()}] inplace : {MEM}")
            self.mem = m

    # ---- alias mode

    def route(self, obj, t, depth=0):
        """A pointer to obj's base + t (mod 2^n) through a random route; the
        integer offset (the view's reading) may differ from t by 2^n."""
        r = self.rng
        kinds = ["add", "index", "index", "index"]
        if depth == 0:
            kinds += ["ite", "slot"]
        k = r.choice(kinds)
        if k == "add":
            p = obj[3]
            for part in self.split(t + r.choice([0, 0, MOD, -MOD])):
                p = self.addr_add(p, self.const(part))
            return p
        if k == "index":
            s = r.choice([1, 3, 24])
            flag = r.choice(["", " nusw", " nuw", " inbounds"])
            signed_idx = flag in (" nusw", " inbounds")
            iv = r.choice([0, 1, 2, -1, -2, 3, 5, 10, -5])
            c = r.choice([0, 0, 8, -8, 120, -120, 127, -128, 100, -100])
            i = self.nondet_eq(iv)
            q = self.fresh("n")
            self.emit(f"{q} = sea.ptr.index {obj[3]} [{i}] strides [{s}] offset {c}{flag} : {A}, i{N}")
            ival = iv if signed_idx else iv % MOD
            kk = t - (ival * s + c)
            kk += r.choice([0, 0, MOD, -MOD])
            if kk % MOD != 0 or r.random() < 0.3:
                for part in self.split(kk):
                    q = self.addr_add(q, self.const(part))
            return q
        if k == "ite":
            g = self.nondet_bool()  # fixed by an assume in this mode
            a = self.route(obj, t, depth + 1)
            o2 = r.choice(self.objs)
            b = self.route(o2, r.randint(-4, o2[2] + 4), depth + 1)
            q = self.fresh("q")
            # the ite's taken side is not known here: both orders; rejection
            # keeps whichever execution keeps the premises
            if r.random() < 0.5:
                self.emit(f"{q} = sea.select {g}, {a}, {b} : {A}")
            else:
                self.emit(f"{q} = sea.select {g}, {b}, {a} : {A}")
            return q
        # slot
        p = self.route(obj, t, depth + 1)
        if self.slot is None:
            return p
        m1 = self.fresh("m")
        self.emit(f"{m1} = sea.store {self.mem}[{self.slot}], {p} inplace : {MEM}, {A}")
        self.mem = m1
        u = self.fresh("u")
        self.emit(f"{u} = sea.load {m1}[{self.slot}] : {MEM} -> {A}")
        return u

    def alias_program(self, z):
        r = self.rng
        cellv = []
        for _ in range(r.randint(1, 4)):
            obj = r.choice(self.objs)
            size = obj[2]
            t = r.choice([r.randint(0, max(0, size - 1)), size, size + r.randint(0, 3),
                          r.randint(-120, 120), r.randint(0, max(0, size - 1)) + r.choice([MOD, -MOD])])
            p = self.route(obj, t)
            v = self.const(r.randint(1, 255), 8)
            m = self.fresh("m")
            self.emit(f"{m} = sea.store {self.mem}[{p}], {v} inplace : {MEM}, i8")
            self.mem = m
            cellv.append((obj, t, v))
            if r.random() < 0.3:
                self.memop() if r.random() < 0.5 else self.load()
        obj, t, v = r.choice(cellv)
        t2 = t + r.choice([0, 0, 0, 1, -1, MOD, -MOD])
        q = self.route(obj, t2)
        x = self.fresh("x")
        self.emit(f"{x} = sea.load {self.mem}[{q}] : {MEM} -> i8")
        ok = self.fresh("ok")
        w = r.choice([v, v, z])
        self.emit(f"{ok} = sea.icmp {r.choice(['eq', 'eq', 'ne'])}, {x}, {w} : i8")
        self.emit(f"sea.assert {ok}")

    # ---- program

    def program(self):
        r = self.rng
        self.lines = [
            f"{MEM} = !sea.mem<{A}, i8>",
            f"{KMEM} = !sea.mem<{A}, i8, keyed>",
            "sea.program @fuzz {",
        ]
        self.layout()
        z = self.const(0, 8)
        self.mem = self.fresh("m")
        if r.random() < 0.6:
            self.emit(f"{self.mem} = sea.mem.const {z} : {MEM}")
        else:
            self.emit(f'{self.mem} = sea.mem.nondet "m" [{self.site_no()}] : {MEM}')
        self.kstored, self.kvals = {}, []
        if self.mode in ("keyed", "mix") and r.random() < (0.9 if self.mode == "keyed" else 0.2):
            self.kmem = self.fresh("k")
            self.emit(f'{self.kmem} = sea.mem.nondet "k" [{self.site_no()}] : {KMEM}')
        if self.mode == "alias":
            self.alias_program(z)
            self.emit("sea.halt")
            self.lines.append("}")
            self.lines.append("// inputs: " + ",".join(self.inputs))
            return "\n".join(self.lines) + "\n"
        weights = {
            "oob": [5, 3, 1, 0],
            "index": [5, 4, 1, 0],
            "pair": [5, 5, 1, 0],
            "keyed": [5, 4, 1, 0],
            "havoc": [3, 3, 4, 2],
            "mix": [4, 4, 2, 1],
            "band": [5, 5, 2, 1],
        }[self.mode]
        for _ in range(r.randint(2, 7)):
            k = r.choices(["store", "load", "memop", "havoc-ite"], weights=weights)[0]
            if k == "store":
                self.store()
            elif k == "load":
                self.load()
            elif k == "memop":
                self.memop()
            else:
                self.mem_ite()
        self.final(z)
        self.emit("sea.halt")
        self.lines.append("}")
        self.lines.append("// inputs: " + ",".join(self.inputs))
        return "\n".join(self.lines) + "\n"

    def final(self, z):
        r = self.rng
        opts = ["stored", "zero", "pair"]
        if self.kmem and self.kstored:
            opts += ["keyed"] * 3
        k = r.choice(opts)
        if k == "keyed":
            p, v = r.choice(list(self.kstored.items()))
            if r.random() < 0.5:
                # a data access between the companion store and the check
                self.store() if r.random() < 0.5 else self.load()
                q = self.pick_ptr()
                kk = self.fresh("k")
                self.emit(f"{kk} = sea.store {self.kmem}[{q}], {self.const(r.randint(1, 255), 8)} inplace : {KMEM}, i8")
                self.kmem = kk
            x = self.fresh("kx")
            self.emit(f"{x} = sea.load {self.kmem}[{p}] : {KMEM} -> i8")
            ok = self.fresh("ok")
            self.emit(f"{ok} = sea.icmp eq, {x}, {v} : i8")
            self.emit(f"sea.assert {ok}")
            return
        if k == "stored" and self.stored:
            p, v = r.choice(list(self.stored.items()))
            x = self.load(p)
            ok = self.fresh("ok")
            self.emit(f"{ok} = sea.icmp eq, {x}, {v} : i8")
        elif k == "pair" and self.vals:
            p, x0 = r.choice(self.vals)
            if r.random() < 0.6:
                self.store()
            x1 = self.load(r.choice([p, self.pick_ptr()]))
            ok = self.fresh("ok")
            self.emit(f"{ok} = sea.icmp eq, {x0}, {x1} : i8")
        else:
            x = self.load()
            ok = self.fresh("ok")
            self.emit(f"{ok} = sea.icmp eq, {x}, {z} : i8")
        self.emit(f"sea.assert {ok}")


def generate(seed, mode=None):
    rng = random.Random(seed)
    mode = mode or rng.choice(MODES)
    if mode in TARGETED:
        import tgen
        return mode, tgen.generate(rng, mode)
    return mode, Gen(rng, mode).program()


if __name__ == "__main__":
    import sys

    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    mode = sys.argv[2] if len(sys.argv) > 2 else None
    print(generate(seed, mode)[1], end="")
