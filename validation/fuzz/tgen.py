#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Targeted generator modes for the premise-oracle fuzzer.

The modes of gen.py spread their weight over every shape; these put it on
the rule families where the Lean model found shape-sensitive conditions.
Every placed program here fixes its nondets by assumes (one execution,
recorded as `// inputs:`; fuzz.py keeps it only if the premises hold there,
as for band / alias) and tracks the concrete value of every address, so the
final assertion compares a load with a value the program does NOT produce
(the "alternative"): the value the load would have if one write were skipped
or moved to the read's address. Plain sea-vc is then sat, and a --seam unsat
means the rewriting decided that write away (skip / miss) or onto the read
(hit), on an execution where the premises hold: a BUG candidate.

  stride  R-STRIDE (C++ strideApartEntry, sea-mlir cfe9cc3
          include/sea/Expr/SeaMRules.hh:996-1041): numeral store-map entries
          b + o (in the object, at its end, beyond it, negative), one of them
          at the cell a promised ptr.index read reaches; the read is
          ptr.index b [i] strides [s] offset c (nusw / inbounds / nuw) plus a
          byte offset K split over addr.adds (folding mod 2^8), maybe under
          an ite with a second node, maybe through a pointer slot (pull-ite,
          absorb-k, the absorb-k shape)
  memop   memset / memmove / memhavoc with numeral and symbolic lengths
          (0, 1, the object size, near 2^n - 1), destinations through other
          provenances, ite addresses (row.m*-skip, wide.memop-leaf-*),
          reads before and after; plain uses --mem=lambda when a length is
          symbolic (the array encoding refuses it). One in three programs is
          abstract (sea.malloc, 64-bit) for sea-drop-fresh-memhavoc: plain is
          the placed program (sea-place-static, no drop), see oracle.reference
  wide    mixed-width stores and loads (i8 / i16 / i32 / i64) at overlapping
          and near-alias numeral offsets and ite addresses, a memop now and
          then (wide.sub / hit / skip / splice, wide.ite-leaf-*,
          wide.memop-*), store-map hit / miss at offsets +-1; plain is
          --lower (the VC needs split accesses), the variants --seam-wide

Program header comments read by oracle / fuzz:
  // plain: <flags>     the flags of the reference sea-vc run
  // inputs: s=v,...    the fixed nondets (the execution)
"""

N = 8
MOD = 1 << N
A = f"!sea.addr<{N}>"
MEM = "!am"


# the wide mode's address routes: mostly numeral sums (the wide decisions
# need comparable views; index / slot routes end in wide.split-read)
WIDE_ROUTES = ["add", "add", "add", "add", "add", "index", "slot"]


def le_bytes(v, w):
    return [(v >> (8 * j)) & 0xFF for j in range(w)]


class Sim:
    """Byte memory of 2^8 cells; None = unknown (nondet initial memory,
    havoc). Ops: ("store", addr, bytes) ("set", addr, n, byte)
    ("move", d, s, n) ("havoc", addr, n) ("read", addr, w)."""

    def __init__(self, init_known):
        self.init_known = init_known

    def run(self, ops, skip=None, redirect=None):
        mem = [0 if self.init_known else None] * MOD
        for k, op in enumerate(ops):
            if k == skip:
                continue
            if op[0] == "store":
                a = redirect[1] if redirect and redirect[0] == k else op[1]
                for j, b in enumerate(op[2]):
                    mem[(a + j) % MOD] = b
            elif op[0] == "set":
                for j in range(min(op[2], MOD)):
                    mem[(op[1] + j) % MOD] = op[3]
            elif op[0] == "move":
                src = [mem[(op[2] + j) % MOD] for j in range(min(op[3], MOD))]
                for j, b in enumerate(src):
                    mem[(op[1] + j) % MOD] = b
            elif op[0] == "havoc":
                for j in range(min(op[2], MOD)):
                    mem[(op[1] + j) % MOD] = None
        return mem

    @staticmethod
    def read(mem, a, w):
        bs = [mem[(a + j) % MOD] for j in range(w)]
        if any(b is None for b in bs):
            return None
        return sum(b << (8 * j) for j, b in enumerate(bs))


class TGen:
    def __init__(self, rng, mode):
        self.rng = rng
        self.mode = mode
        self.lines = []
        self.n = 0
        self.site = 0
        self.objs = []  # (name, base, size, ssa)
        self.cv = {}  # ssa -> concrete value (addresses mod 2^8)
        self.ops = []  # Sim ops, in program order
        self.inputs = []
        self.plain = []
        self.mem = None
        self.slot = None

    # ---- emission

    def fresh(self, p="v"):
        self.n += 1
        return f"%{p}{self.n}"

    def emit(self, s):
        self.lines.append("  " + s)

    def site_no(self):
        self.site += 1
        return self.site

    def const(self, v, w=N, signed_print=None):
        x = self.fresh("c")
        v %= 1 << w
        if (signed_print if signed_print is not None else self.rng.random() < 0.5) and v >= 1 << (w - 1):
            v -= 1 << w
        self.emit(f"{x} = sea.const {v} : i{w}")
        self.cv[x] = v % (1 << w)
        return x

    def nondet_eq(self, v, w=N, name="i"):
        x = self.fresh(name)
        self.emit(f'{x} = sea.nondet "{name}" [{self.site_no()}] : i{w}')
        self.inputs.append(f"{self.site}={v % (1 << w)}")
        c = self.const(v, w)
        b = self.fresh("b")
        self.emit(f"{b} = sea.icmp eq, {x}, {c} : i{w}")
        self.emit(f"sea.assume {b}")
        self.cv[x] = v % (1 << w)
        return x

    def bool_eq(self, bit):
        g = self.fresh("g")
        self.emit(f'{g} = sea.nondet "g" [{self.site_no()}] : i1')
        self.inputs.append(f"{self.site}={bit}")
        c = self.fresh("c")
        self.emit(f"{c} = sea.const {bit} : i1")
        b = self.fresh("b")
        self.emit(f"{b} = sea.icmp eq, {g}, {c} : i1")
        self.emit(f"sea.assume {b}")
        self.cv[g] = bit
        return g

    def num(self, v):
        """A numeral operand, sometimes a nondet fixed by an assume (the
        static check and the store-map see no numeral then)."""
        if self.rng.random() < 0.12:
            return self.nondet_eq(v)
        return self.const(v)

    # ---- layout

    def layout(self, k=None, sizes=None, slot=0.4):
        r = self.rng
        k = k or r.randint(2, 4)
        sizes = sizes or [r.choice([1, 2, 3, 4, 4, 8, 8, 16, 24]) for _ in range(k)]
        top = r.random() < 0.25
        base = r.choice([r.randint(1, 40), r.randint(1, 40), r.randint(60, 200)])
        for i, s in enumerate(sizes):
            if top and i == len(sizes) - 1:
                base = max(base, MOD - s - r.randint(0, 3))
            if base + s > MOD - 2:
                break
            v = self.fresh("o")
            name = f"heap.{i + 1}"
            self.emit(f'{v} = sea.segment "{name}" base {base} : i{N} size {s} : i{N} '
                      f'align 1 kind "heap" : {A}')
            self.objs.append((name, base, s, v))
            self.cv[v] = base
            base += s + r.choice([0, 0, 1, 2, 3, 8])
        if r.random() < slot:
            b = min(base + r.randint(0, 4), MOD - 1)
            v = self.fresh("s")
            self.emit(f'{v} = sea.segment "slot" base {b} : i{N} size 1 : i{N} '
                      f'align 1 kind "heap" : {A}')
            self.slot = v
            self.cv[v] = b

    def split(self, t):
        r = self.rng
        k = r.choice([1, 1, 2, 2, 3])
        parts = []
        for _ in range(k - 1):
            p = r.randint(-128, 127)
            parts.append(p)
            t -= p
        parts.append(t)
        return parts

    # ---- addresses (concrete value tracked)

    def add(self, p, k_ssa):
        q = self.fresh("p")
        self.emit(f"{q} = sea.addr.add {p}, {k_ssa} : {A}, i{N}")
        self.cv[q] = (self.cv[p] + self.cv[k_ssa]) % MOD
        return q

    def add_parts(self, p, t):
        for part in self.split(t):
            p = self.add(p, self.num(part))
        return p

    @staticmethod
    def promise_ok(b, ivs, strides, c, flag):
        """P1-P3 of the node (sea-mlir docs/design/PtrIndex.md section 1):
        nusw / inbounds signed, nuw unsigned; no flag: no promise."""
        if not flag:
            return True
        if flag == " nuw":
            if c < 0 or any(s <= 0 for s in strides):
                return False
            prods = [(i % MOD) * s for i, s in zip(ivs, strides)]
            O = sum(prods) + c
            return all(p < MOD for p in prods) and O < MOD and b + O < MOD
        prods = [i * s for i, s in zip(ivs, strides)]
        O = sum(prods) + c
        return (all(-128 <= p <= 127 for p in prods) and -128 <= O <= 127
                and 0 <= b + O < MOD)

    def pick_node(self, obj, flag, s_opts, c_opts, iv_opts, extra_p=0.0):
        """(iv, s, c, extra) of a node over obj whose promise holds."""
        r = self.rng
        for _ in range(60):
            s = r.choice(s_opts)
            c = r.choice(c_opts)
            iv = r.choice(iv_opts + [r.randint(-128, 127)])
            extra = (r.randint(-3, 3), r.choice([s * 2, s, 6])) if r.random() < extra_p else None
            ivs = [iv] + ([extra[0]] if extra else [])
            strides = [s] + ([extra[1]] if extra else [])
            if self.promise_ok(obj[1], ivs, strides, c, flag):
                return iv, s, c, extra
        return 0, r.choice(s_opts), 0, None

    def index(self, obj, iv, s, c, flag, extra=None):
        """ptr.index obj [i (, j)] strides [s (, s2)] offset c flag."""
        idx = [self.nondet_eq(iv)]
        strides = [s]
        if extra:
            idx.append(self.nondet_eq(extra[0]))
            strides.append(extra[1])
        q = self.fresh("n")
        self.emit(f"{q} = sea.ptr.index {obj[3]} [{', '.join(idx)}] strides "
                  f"[{', '.join(map(str, strides))}] offset {c}{flag} : {A}, "
                  + ", ".join([f"i{N}"] * len(idx)))
        tot = c + sum(self.cv[x] * st for x, st in zip(idx, strides))
        self.cv[q] = (self.cv[obj[3]] + tot) % MOD
        return q

    def select(self, a, b, bit=None):
        bit = self.rng.randint(0, 1) if bit is None else bit
        g = self.bool_eq(bit)
        q = self.fresh("q")
        self.emit(f"{q} = sea.select {g}, {a}, {b} : {A}")
        self.cv[q] = self.cv[a] if bit else self.cv[b]
        return q

    def through_slot(self, p):
        if self.slot is None:
            return p
        if self.rng.random() < 0.5:
            pm = self.fresh("pm")
            self.emit(f'{pm} = sea.mem.nondet "pm" [{self.site_no()}] : {MEM}')
            pm1 = self.fresh("pm")
            self.emit(f"{pm1} = sea.store {pm}[{self.slot}], {p} inplace : {MEM}, {A}")
            mem = pm1
        else:
            m1 = self.fresh("m")
            self.emit(f"{m1} = sea.store {self.mem}[{self.slot}], {p} inplace : {MEM}, {A}")
            self.mem = m1
            self.ops.append(("store", self.cv[self.slot], [self.cv[p]]))
            mem = m1
        u = self.fresh("u")
        self.emit(f"{u} = sea.load {mem}[{self.slot}] : {MEM} -> {A}")
        self.cv[u] = self.cv[p]
        return u

    def route(self, obj, t, depth=0, kinds=None):
        """A pointer to obj.base + t (mod 2^8)."""
        r = self.rng
        kinds = kinds or (["add", "add", "index"] + (["ite", "slot"] if depth == 0 else []))
        k = r.choice(kinds)
        if k == "add":
            return self.add_parts(obj[3], t + r.choice([0, 0, 0, MOD, -MOD]))
        if k == "index":
            flag = r.choice(["", " nusw", " nuw", " inbounds"])
            iv, s, c, _ = self.pick_node(obj, flag, [1, 2, 3, 4, 8, 24],
                                         [0, 0, 8, -8, 120, -120, 100, -100],
                                         [0, 1, 2, -1, -2, 3, 5, -5])
            q = self.index(obj, iv, s, c, flag)
            kk = (obj[1] + t - self.cv[q]) % MOD
            if kk or r.random() < 0.3:
                kk = kk - MOD if kk >= 128 and r.random() < 0.7 else kk
                q = self.add_parts(q, kk)
            return q
        if k == "ite":
            a = self.route(obj, t, depth + 1)
            o2 = r.choice(self.objs)
            b = self.route(o2, r.randint(-4, o2[2] + 4), depth + 1)
            return self.select(a, b, 1) if r.random() < 0.5 else self.select(b, a, 0)
        return self.through_slot(self.route(obj, t, depth + 1))

    def offset_choice(self, obj, near=None):
        r = self.rng
        size = obj[2]
        opts = [r.randint(0, max(0, size - 1))] * 3 + [size, size + r.randint(0, 3), -1,
                                                       r.randint(-120, 120)]
        if near is not None:
            opts += [near + d for d in (-3, -2, -1, 0, 0, 1, 2, 3)]
        return r.choice(opts)

    # ---- memory ops (Sim op recorded)

    def store(self, p, w=1, v=None):
        r = self.rng
        v = r.randint(1, (1 << (8 * w)) - 1) if v is None else v
        if w > 1:
            # every byte nonzero: a byte from the wrong store is visible
            v = sum(r.randint(1, 255) << (8 * j) for j in range(w))
        c = self.const(v, 8 * w)
        m = self.fresh("m")
        self.emit(f"{m} = sea.store {self.mem}[{p}], {c} inplace : {MEM}, i{8 * w}")
        self.mem = m
        self.ops.append(("store", self.cv[p], le_bytes(v, w)))
        return len(self.ops) - 1

    def load(self, p, w=1):
        x = self.fresh("x")
        self.emit(f"{x} = sea.load {self.mem}[{p}] : {MEM} -> i{8 * w}")
        self.ops.append(("read", self.cv[p], w))
        return x

    def length(self, size):
        r = self.rng
        v = r.choice([0, 1, 1, 2, size, size, max(0, size - 1), size + 1, 127, 128, 254, 255,
                      r.randint(0, 24)])
        if r.random() < 0.4:
            self.plain = sorted(set(self.plain + ["--mem=lambda"]))
            return self.nondet_eq(v, name="n"), v
        return self.const(v), v

    def memop(self, kind, p, n_ssa, n, q=None):
        m = self.fresh("m")
        if kind == "memset":
            b = self.rng.randint(0, 255)
            v = self.const(b, 8)
            self.emit(f"{m} = sea.memset {self.mem}[{p}], {v}, {n_ssa} inplace : {MEM}")
            self.ops.append(("set", self.cv[p], n, b))
        elif kind == "memmove":
            self.emit(f"{m} = sea.memmove {self.mem}[{p}], {self.mem}[{q}], {n_ssa} inplace : {MEM}")
            self.ops.append(("move", self.cv[p], self.cv[q], n))
        else:
            self.emit(f"{m} = sea.memhavoc {self.mem}[{p}], {n_ssa} [{self.site_no()}] inplace : {MEM}")
            self.ops.append(("havoc", self.cv[p], n))
        self.mem = m
        return len(self.ops) - 1

    # ---- the final check

    def final(self, p, w, z_ops=None):
        """Load w bytes at p; assert it equals an alternative value: the
        value with one write skipped, or one store moved onto the read."""
        r = self.rng
        x = self.load(p, w)
        sim = Sim(self.init_known)
        a = self.cv[p]
        real = Sim.read(sim.run(self.ops), a, w)
        writes = [k for k, op in enumerate(self.ops) if op[0] != "read"]
        if z_ops:
            writes = z_ops + [k for k in writes if k not in z_ops and r.random() < 0.3]
        alts = []
        for k in writes:
            v = Sim.read(sim.run(self.ops, skip=k), a, w)
            if v is not None and v != real:
                alts.append(v)
            op = self.ops[k]
            if op[0] == "store":
                for d in (0, 0, -1, 1):
                    v = Sim.read(sim.run(self.ops, redirect=(k, a + d)), a, w)
                    if v is not None and v != real:
                        alts.append(v)
        if not alts:
            if real is None or r.random() < 0.7:
                return False
            alts = [real]  # sanity: plain unsat; a --seam sat is an anomaly
        alt = alts[0] if z_ops and r.random() < 0.6 else r.choice(alts)
        c = self.const(alt, 8 * w)
        ok = self.fresh("ok")
        self.emit(f"{ok} = sea.icmp eq, {x}, {c} : i{8 * w}")
        self.emit("sea.assert " + ok)
        return True

    # ---- modes

    def stride_body(self):
        r = self.rng
        T = r.choice(self.objs)
        b, size = T[1], T[2]
        flag = r.choice([" nusw", " nusw", " inbounds", " nuw"])
        iv, s, c, extra = self.pick_node(
            T, flag, [2, 3, 3, 4, 5, 8, 12, 16, 24, 24, 40],
            [0, 0, 8, -8, 100, -100, 120, -120, 127, -128, r.randint(-128, 127)],
            [0, 1, 2, 3, -1, -2, 5, 10, -5], extra_p=0.15)
        q = self.index(T, iv, s, c, flag, extra)
        here = self.cv[q]  # (b + O) mod 2^8
        # K (the byte offset after the node, summed over 1-3 addr.adds):
        #  wrapdown  K in the R-STRIDE window with b + O + K < 0 (the R-STRIDE-window wrap shape)
        #  foldup    an integer K in [128, 2^8 - 1 - (b + O)] as summands of
        #            at most 127: the folded K' = K - 2^8 is in the window,
        #            the integer address does not wrap (the absorb-k fold shape)
        #  window / random / to-cell (lands in the object)
        lo_w, hi_w = max(b + size - MOD, -128), min(b, 127)
        kind = r.choice(["wrapdown", "wrapdown", "foldup", "foldup", "window", "random", "cell"])
        parts = None
        if kind == "wrapdown" and lo_w <= min(hi_w, -here - 1):
            K = r.randint(lo_w, min(hi_w, -here - 1))
        elif kind == "foldup" and 128 <= MOD - 1 - here:
            K = r.randint(128, MOD - 1 - here)
            a1 = r.randint(K - 127, 127)
            parts = [a1, K - a1]
        elif kind == "window" and lo_w <= hi_w:
            K = r.randint(lo_w, hi_w)
        elif kind == "cell":
            K = b + r.randint(0, max(0, size - 1)) - here
        else:
            K = r.randint(-128, 127)
        if r.random() < 0.3:
            # under an ite with a second node over T, maybe through a slot
            iv2, s2, c2, _ = self.pick_node(T, flag, [s, s * 2, 3], [0, c], [0, 1, -1, 2])
            q2 = self.index(T, iv2, s2, c2, flag)
            if r.random() < 0.5:
                q2 = self.through_slot(q2)
            q = self.select(q, q2, 1) if r.random() < 0.5 else self.select(q2, q, 0)
        elif r.random() < 0.2:
            q = self.through_slot(q)
        if parts is None:
            parts = self.split(K) if r.random() < 0.5 else [K]
        p = q
        for part in parts:
            p = self.add(p, self.const(part))
        hit = (self.cv[p] - b) % MOD  # the read's cell, as b + o with b + o < 2^8
        if b + hit >= MOD:
            hit -= MOD
        if r.random() < 0.3:
            hit -= MOD if hit >= 0 and b + hit - MOD >= 0 else 0
        # store-map entries at numeral offsets; one of them is the read's cell
        offs = [hit] + [self.offset_choice(T, near=hit) for _ in range(r.randint(0, 2))]
        r.shuffle(offs)
        hit_ops = []
        for o in offs:
            pe = self.add_parts(T[3], o + r.choice([0, 0, 0, MOD, -MOD]))
            k = self.store(pe, 1)
            if (b + o) % MOD == self.cv[p]:
                hit_ops.append(k)
        if r.random() < 0.3:
            # a store to another object between (smap.commute under A-SEP)
            o2 = r.choice(self.objs)
            self.store(self.add_parts(o2[3], r.randint(0, max(0, o2[2] - 1))))
        return self.final(p, 1, z_ops=hit_ops)

    def memop_body(self):
        r = self.rng
        for _ in range(r.randint(1, 3)):
            o = r.choice(self.objs)
            self.store(self.add_parts(o[3], r.randint(0, max(0, o[2] - 1))))
        if r.random() < 0.4:
            # a read through another provenance before the memops
            o = r.choice(self.objs)
            self.load(self.route(o, self.offset_choice(o)))
        nops = r.randint(1, 3)
        for _ in range(nops):
            kind = r.choice(["memset", "memmove", "memhavoc", "memhavoc"])
            o = r.choice(self.objs)
            t = self.offset_choice(o)
            if r.random() < 0.35:
                o2 = r.choice(self.objs)
                d = self.select(self.route(o, t, 1), self.route(o2, self.offset_choice(o2), 1))
            else:
                d = self.route(o, t)
            n_ssa, n = self.length(o[2] - max(0, min(t, o[2])) if r.random() < 0.5 else o[2])
            src = None
            if kind == "memmove":
                o3 = r.choice(self.objs)
                src = self.route(o3, self.offset_choice(o3))
            self.memop(kind, d, n_ssa, n, src)
            if r.random() < 0.3:
                self.store(self.route(o, self.offset_choice(o)))
            if r.random() < 0.2:
                o = r.choice(self.objs)
                self.load(self.route(o, self.offset_choice(o)))
        # the read: a cell some write touched
        cells = []
        for op in self.ops:
            if op[0] == "store":
                cells.append(op[1])
            elif op[0] in ("set", "havoc") and op[2]:
                cells += [op[1], (op[1] + min(op[2], 255) - 1) % MOD]
            elif op[0] == "move" and op[3]:
                cells.append(op[1])
        a = r.choice(cells) if cells else self.objs[0][1]
        o = min(self.objs, key=lambda x: (a - x[1]) % MOD)
        w = 1  # wide accesses: the wide mode
        if r.random() < 0.3:
            o2 = r.choice(self.objs)
            p = self.select(self.route(o, a - o[1], 1), self.route(o2, self.offset_choice(o2), 1))
        else:
            p = self.route(o, a - o[1])
        return self.final(p, w)

    def wide_body(self):
        r = self.rng
        cells = []
        stores = []
        for _ in range(r.randint(2, 5)):
            k = r.choices(["store", "load", "memop"], weights=[6, 2, 1])[0]
            o = r.choice(self.objs)
            t = self.offset_choice(o, near=(r.choice(cells) - o[1]) if cells else None)
            if r.random() < 0.3:
                o2 = r.choice(self.objs)
                p = self.select(self.route(o, t, 1, kinds=WIDE_ROUTES),
                                self.route(o2, self.offset_choice(o2), 1, kinds=WIDE_ROUTES))
            else:
                p = self.route(o, t, kinds=WIDE_ROUTES)
            w = r.choice([1, 2, 2, 4, 4, 8])
            if k == "store":
                self.store(p, w)
                cells.append(self.cv[p])
                stores.append((self.cv[p], w))
            elif k == "load":
                self.load(p, w)
            else:
                n_ssa, n = self.length(o[2])
                self.memop(r.choice(["memset", "memhavoc"]), p, n_ssa, n)
                cells.append(self.cv[p])
        a = r.choice(cells) if cells else self.objs[0][1]
        a = (a + r.choice([0, 0, -1, -2, -3, 1, 2])) % MOD
        w = r.choice([1, 2, 4, 4, 8])
        shape = r.random()
        if stores and shape < 0.35:
            a, w = r.choice(stores)  # wide.hit: the stored span
        elif stores and shape < 0.6:
            sa, sw = r.choice(stores)  # wide.sub: a narrower read inside it
            w = r.choice([x for x in (1, 2, 4) if x <= sw])
            a = (sa + r.randint(0, sw - w)) % MOD
        o = min(self.objs, key=lambda x: (a - x[1]) % MOD)
        if r.random() < 0.3:
            o2 = r.choice(self.objs)
            p = self.select(self.route(o, a - o[1], 1, kinds=WIDE_ROUTES),
                            self.route(o2, self.offset_choice(o2), 1, kinds=WIDE_ROUTES))
        else:
            p = self.route(o, a - o[1], kinds=WIDE_ROUTES)
        return self.final(p, w)

    def program(self):
        r = self.rng
        self.lines = [f"{MEM} = !sea.mem<{A}, i8>", f"sea.program @{self.mode} {{"]
        if self.mode == "stride":
            self.layout(k=r.randint(1, 3),
                        sizes=[r.choice([1, 2, 4, 8, 16, 16, 24, 32]) for _ in range(3)])
        elif self.mode == "wide":
            self.layout(sizes=[r.choice([2, 4, 4, 8, 8, 16]) for _ in range(r.randint(2, 4))])
            self.plain = ["--lower"]
        else:
            self.layout()
        self.init_known = r.random() < 0.8
        z = self.fresh("z")
        self.emit(f"{z} = sea.const 0 : i8")
        self.mem = self.fresh("m")
        if self.init_known:
            self.emit(f"{self.mem} = sea.mem.const {z} : {MEM}")
        else:
            self.emit(f'{self.mem} = sea.mem.nondet "m" [{self.site_no()}] : {MEM}')
        ok = {"stride": self.stride_body, "memop": self.memop_body, "wide": self.wide_body}[self.mode]()
        if not ok:
            return None
        self.emit("sea.halt")
        self.lines.append("}")
        if self.plain:
            self.lines.append("// plain: " + " ".join(self.plain))
        self.lines.append("// inputs: " + ",".join(self.inputs))
        return "\n".join(self.lines) + "\n"


# ---- abstract programs for sea-drop-fresh-memhavoc (memop mode)


def abstract_program(rng):
    """sea.malloc objects (64-bit), reads (through other provenances, at
    free offsets in [-16, 16)), memhavoc of an object or an ite of two, then
    a read of a havocked cell compared with an earlier read. The plain
    reference is the placed program (oracle.reference)."""
    r = rng
    L = ["!m = !sea.mem<!sea.ptr<64>, i8>", "sea.program @havoc {"]
    cnt = [0]
    site = [0]

    def fresh(p="v"):
        cnt[0] += 1
        return f"%{p}{cnt[0]}"

    def emit(s):
        L.append("  " + s)

    def sno():
        site[0] += 1
        return site[0]

    def const(v, w=64):
        x = fresh("c")
        emit(f"{x} = sea.const {v} : i{w}")
        return x

    objs = []
    for _ in range(r.randint(1, 3)):
        sz = r.choice([1, 2, 4, 4, 8])
        x = fresh("a")
        emit(f"{x} = sea.malloc {const(sz)} align {r.choice([1, 4, 8])} [{sno()}] : i64 -> !sea.ptr<64>")
        objs.append((x, sz))
    m = fresh("m")
    if r.random() < 0.7:
        emit(f'{m} = sea.mem.nondet "m" [{sno()}] : !m')
    else:
        z = const(0, 8)
        emit(f"{m} = sea.mem.const {z} : !m")

    def ptr():
        o, sz = r.choice(objs)
        k = r.choice(["base", "base", "num", "free", "ite"])
        if k == "base":
            return o
        if k == "num":
            q = fresh("p")
            emit(f"{q} = sea.ptr.add {o}, {const(r.choice([1, sz - 1, sz, -1, -4, -8, 8]))} : !sea.ptr<64>, i64")
            return q
        if k == "free":
            i = fresh("i")
            emit(f'{i} = sea.nondet "i" [{sno()}] : i64')
            b1, b2 = fresh("b"), fresh("b")
            emit(f"{b1} = sea.icmp sle, {const(-16)}, {i} : i64")
            emit(f"sea.assume {b1}")
            emit(f"{b2} = sea.icmp slt, {i}, {const(16)} : i64")
            emit(f"sea.assume {b2}")
            q = fresh("p")
            emit(f"{q} = sea.ptr.add {o}, {i} : !sea.ptr<64>, i64")
            return q
        o2, _ = r.choice(objs)
        g = fresh("g")
        emit(f'{g} = sea.nondet "g" [{sno()}] : i1')
        q = fresh("q")
        emit(f"{q} = sea.select {g}, {o}, {o2} : !sea.ptr<64>")
        return q

    reads = []
    sym = [False]
    for _ in range(r.randint(2, 6)):
        k = r.choices(["load", "havoc", "store", "memset"], weights=[4, 4, 1, 1])[0]
        p = ptr()
        if k == "load":
            x = fresh("x")
            emit(f"{x} = sea.load {m}[{p}] : !m -> i8")
            reads.append((p, x))
        elif k == "havoc":
            if r.random() < 0.3:
                sym[0] = True
                n = fresh("n")
                emit(f'{n} = sea.nondet "n" [{sno()}] : i64')
                b = fresh("b")
                emit(f"{b} = sea.icmp ult, {n}, {const(9)} : i64")
                emit(f"sea.assume {b}")
            else:
                n = const(r.choice([0, 1, 2, 4, 8]))
            m2 = fresh("m")
            emit(f"{m2} = sea.memhavoc {m}[{p}], {n} [{sno()}] inplace : !m")
            m = m2
        elif k == "store":
            m2 = fresh("m")
            emit(f"{m2} = sea.store {m}[{p}], {const(r.randint(1, 255), 8)} inplace : !m, i8")
            m = m2
        else:
            m2 = fresh("m")
            emit(f"{m2} = sea.memset {m}[{p}], {const(r.randint(0, 255), 8)}, "
                 f"{const(r.choice([1, 2, 4]))} inplace : !m")
            m = m2
    if not reads or r.random() < 0.3:
        x = fresh("x")
        emit(f"{x} = sea.load {m}[{ptr()}] : !m -> i8")
        reads.append(("", x))
    _, x0 = r.choice(reads)
    p = r.choice([q for q, _ in reads if q] or [ptr()]) if r.random() < 0.6 else ptr()
    x1 = fresh("x")
    emit(f"{x1} = sea.load {m}[{p}] : !m -> i8")
    ok = fresh("ok")
    emit(f"{ok} = sea.icmp eq, {x0}, {x1} : i8")
    emit(f"sea.assert {ok}")
    emit("sea.halt")
    L.append("}")
    L.append("// plain: placed" + (" --mem=lambda" if sym[0] else ""))
    return "\n".join(L) + "\n"


def generate(rng, mode):
    if mode == "memop" and rng.random() < 0.33:
        return abstract_program(rng)
    for _ in range(50):
        t = TGen(rng, mode).program()
        if t is not None:
            return t
    return TGen(rng, mode).program() or ""
