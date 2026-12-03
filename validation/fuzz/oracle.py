#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Premise oracle for `sea-vc --seam` wrong answers.

A *candidate* is a program on which a `sea-vc --seam ...` variant answers
unsat while plain `sea-vc` answers sat (its counterexample replays to a
failed assertion). The --seam answer is conditional on the premises it
reports (`assume.a-sep / a-null / a-nowrap: seam=<n>`, and the ptr.index
promises, `seam.rule.premise.ptr-index`). The oracle replays plain's
counterexample with `sea-run --trace --defer-memory-errors`, rebuilds the
access set of that execution, and decides the premises on it as defined in
SeaM/Core/Premises.lean (ASep, ANull, ANoWrap):

* provenance and integer offset follow the pointer view
  (SeaM/Pointer/View.lean, C++ view() at sea-mlir cfe9cc3
  include/sea/Expr/SeaMRules.hh:1284-1501): a registered base (sea.segment)
  is its own view at offset 0; a sum has a view when exactly one side has one
  and the other mentions no base, and the other side is read as one signed
  n-bit value; a ptr.index node adds its products read with the flag's
  reading (nusw / inbounds: signed, otherwise unsigned) plus its constant;
  conversions (from_int / to_int / to_bits / from_bits) are transparent; a
  select contributes its executed leaf (View.sel); a pointer loaded from
  memory is the stored pointer's view when the oracle's memory replay sees
  the store (the C++ store-map / load resolution), else data (no view).
  A ptr.index over a base without a view whose stride-1 index carries one
  is read through its flat form (C++ flatDeep), as ARM sees it.
* An access whose address has no view is not in the access set (as in
  View.accesses): no premise speaks about it.
* Keyed (companion) memories are not program accesses (not in the set).
* A-NOWRAP is decided in two readings: `int` (Lean: base + integer offset,
  whole span in [0, 2^n)) and `header` (the C++ header: the n-bit offset
  addr - base read as signed). They are incomparable
  (Premises.lean, ANoWrap docstring).

Classification of a candidate:
  BUG        every reported premise holds on the trace in some A-NOWRAP
             reading (`nowrap_ok` names which).
  CHECK-GAP  a reported premise fails and no sea-vc report covers it: the
             execution reaches no static out-of-object access whose landing
             sea-vc disclaims (object, shared, unknown, null; gap ones it
             claims keep A-SEP and A-NULL), and, for A-SEP,
             --seam-check-inb-premise does not warn.
  EXPECTED   a reported premise fails and sea-vc reported it.
  NO-REPLAY  the counterexample does not replay to a failed assertion.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get(
    "SEA_MLIR_BIN", os.path.join(HERE, "..", "..", "..", "sea-mlir", "build", "bin"))
TIMEOUT = int(os.environ.get("SEAM_FUZZ_TIMEOUT", "60"))


def tool(name):
    return os.path.join(BIN, name)


def run(cmd, timeout=TIMEOUT):
    try:
        p = subprocess.run(
            ["timeout", str(timeout)] + cmd, capture_output=True, text=True
        )
        return p.returncode, p.stdout, p.stderr
    except Exception as e:  # pragma: no cover
        return -1, "", str(e)


# --------------------------------------------------------------------------
# Program parsing (the op subset the generator and the known repros use)

def seam_check_class(code, text):
    """The class of a `sea-vc --seam-check` run. Exit 5 is an invalid rewrite
    or (sea-mlir 59f16cb, sea-vc.cpp:9317-9328) a firing whose premise is
    false on every execution (`seam-check-premise-false:`): premise-false,
    with +invalid when an invalid rewrite is also reported."""
    if code == 0:
        return "valid"
    if code == 5:
        if "seam-check-premise-false:" in text:
            return "premise-false" + ("+invalid" if "seam-check-invalid:" in text else "")
        return "invalid"
    return f"exit{code}"


OP_RE = re.compile(r"^\s*(?:(%[\w.$-]+)\s*=\s*)?(sea\.[\w.]+)\b(.*)$")
ALIAS_RE = re.compile(r"^\s*(![\w.]+)\s*=\s*(.*)$")
NAME_RE = re.compile(r"%[\w.$-]+")


class Op:
    def __init__(self, line, res, name, rest):
        self.line = line
        self.res = res
        self.name = name
        self.rest = rest
        body = rest.split(" : ")[0] if " : " in rest else rest
        self.body = body
        self.operands = NAME_RE.findall(body)
        self.types = rest.split(" : ", 1)[1] if " : " in rest else ""


def parse(text):
    aliases, ops = {}, []
    for i, ln in enumerate(text.splitlines(), 1):
        s = ln.split("//")[0]
        m = ALIAS_RE.match(s)
        if m and not s.strip().startswith("%"):
            aliases[m.group(1)] = m.group(2).strip()
            continue
        m = OP_RE.match(s)
        if m:
            ops.append(Op(i, m.group(1), m.group(2), m.group(3)))
    return aliases, ops


def resolve_type(t, aliases):
    t = t.strip()
    return aliases.get(t, t)


def type_bytes(t, aliases):
    t = resolve_type(t, aliases)
    m = re.match(r"i(\d+)$", t)
    if m:
        return max(1, int(m.group(1)) // 8)
    m = re.match(r"!sea\.(?:addr|ptr)<(\d+)>", t)
    if m:
        return max(1, int(m.group(1)) // 8)
    return None


def is_ptr_type(t, aliases):
    return resolve_type(t, aliases).startswith(("!sea.addr", "!sea.ptr"))


def mem_type(op, aliases):
    """The memory type of a memory op (first type after ':')."""
    t = op.types.split(",")[0].split("->")[0].strip()
    return resolve_type(t, aliases)


def signed(v, n):
    v %= 1 << n
    return v - (1 << n) if v >= 1 << (n - 1) else v


# --------------------------------------------------------------------------
# The access set of one traced execution


class View:
    __slots__ = ("prov", "off")

    def __init__(self, prov, off):
        self.prov, self.off = prov, off

    def __repr__(self):
        return f"{self.prov}{self.off:+d}"


def index_flag_signed(rest):
    flags = rest.split(" : ")[0]
    return " nusw" in flags or " inbounds" in flags


def build_accesses(text, values, stop_line, n, keyed=False):
    """values: line -> int (traced op results). Returns (registry, accesses,
    notes)."""
    aliases, ops = parse(text)
    defs = {}
    registry = {}
    notes = []
    vw = {}  # name -> View or None
    ment = {}  # name -> bool (mentions a base)
    sym = {}  # name -> bool (depends on a nondet or loaded data, select conditions aside)
    ite = {}  # name -> bool (an ite of two different values on the way)
    absb = set()  # names whose view comes through a node over a base without a view
    val = {}  # name -> int
    mems = {}  # mem name -> dict addr -> (View|None, mentions, width)
    accesses = []
    mod = 1 << n

    def V(x):
        return vw.get(x)

    def M(x):
        return ment.get(x, False)

    def add_view(a, b):
        va, vb = V(a), V(b)
        if va and not vb:
            return (View(va.prov, va.off + signed(val.get(b, 0), n)) if not M(b) else None)
        if vb and not va:
            return (View(vb.prov, vb.off + signed(val.get(a, 0), n)) if not M(a) else None)
        return None

    def span(addr, w):
        if w >= mod:
            return set(range(mod))
        return {(addr + j) % mod for j in range(w)}

    def mem_of(name):
        return mems.setdefault(name, {})

    def write_mem(src, dst, addr, w, tag=None):
        m = dict(mem_of(src))
        for c in span(addr, w):
            m.pop(c, None)
        if tag is not None:
            m[addr % mod] = tag
        mems[dst] = m

    def access(op, ptr, w, kind, memname):
        mt = resolve_type(memname, aliases)
        if "keyed" in mt and not keyed:
            return
        v = V(ptr)
        addr = val.get(ptr)
        if addr is None:
            notes.append(f"line {op.line}: no traced address for {ptr}")
            return
        if v is None:
            notes.append(f"line {op.line}: {op.name} address has no view (not in the set)")
            return
        accesses.append(
            dict(prov=v.prov, addr=addr % mod, width=w, kind=kind, off=v.off,
                 line=op.line, op=op.name, sym=sym.get(ptr, False), ite=ite.get(ptr, False),
                 absolute=ptr in absb, keyed="keyed" in mt)
        )

    loadsym = {}  # resolved pointer loads -> the stored pointer's sym

    for op in ops:
        if op.line >= stop_line:
            break
        r = op.res
        if r is not None and op.line in values:
            val[r] = values[op.line]
        o = op.operands
        nm = op.name
        if nm == "sea.segment":
            m = re.match(r'\s*"([^"]+)"\s+base\s+(-?\d+)\s*:\s*\w+\s+size\s+(\d+)', op.rest)
            name, base, size = m.group(1), int(m.group(2)), int(m.group(3))
            registry[name] = (base % mod, size)
            vw[r], ment[r] = View(name, 0), True
            val.setdefault(r, base % mod)
        elif nm in ("sea.addr.add", "sea.ptr.add", "sea.add"):
            vw[r], ment[r] = add_view(o[0], o[1]), M(o[0]) or M(o[1])
        elif nm in ("sea.addr.from_int", "sea.addr.to_int", "sea.addr.to_bits",
                    "sea.addr.from_bits", "sea.ptr.to_int", "sea.ptr.from_int"):
            vw[r], ment[r] = V(o[0]), M(o[0])
        elif nm == "sea.select":
            c, t, e = o[0], o[1], o[2]
            pick = t if val.get(c, 0) & 1 else e
            if pick in mems:
                mems[r] = mems[pick]
            vw[r], ment[r] = V(pick), M(pick)
        elif nm == "sea.ptr.index":
            m = re.match(r"\s*(%[\w.$-]+)\s*\[([^\]]*)\]\s*strides\s*\[([^\]]*)\]\s*offset\s*(-?\d+)", op.rest)
            b = m.group(1)
            idx = NAME_RE.findall(m.group(2))
            strides = [int(x) for x in m.group(3).split(",") if x.strip()]
            c = int(m.group(4))
            sgn = index_flag_signed(op.rest)

            def rd(x):
                return signed(val.get(x, 0), n) if sgn else val.get(x, 0) % mod

            vb = V(b)
            res = None
            if vb is not None:
                if not any(M(x) for x in idx):
                    res = View(vb.prov, vb.off + sum(rd(x) * s for x, s in zip(idx, strides)) + c)
            elif not M(b):
                withv = [k for k, x in enumerate(idx) if V(x) is not None]
                others = [k for k in range(len(idx)) if k not in withv]
                if (len(withv) == 1 and strides[withv[0]] == 1
                        and not any(M(idx[k]) for k in others)):
                    vx = V(idx[withv[0]])
                    absb.add(r)
                    res = View(vx.prov, signed(val.get(b, 0), n) + vx.off
                               + sum(rd(idx[k]) * strides[k] for k in others) + c)
            vw[r], ment[r] = res, M(b) or any(M(x) for x in idx)
        elif nm in ("sea.mem.const", "sea.mem.nondet"):
            mems[r] = {}
        elif nm == "sea.load":
            mem, p = o[0], o[1]
            rt = op.types.split("->")[-1].strip()
            w = type_bytes(rt, aliases) or 1
            access(op, p, w, "read", op.types.split("->")[0].strip())
            tag = mem_of(mem).get(val.get(p, -1) % mod) if p in val else None
            if is_ptr_type(rt, aliases) and tag and tag[2] == w:
                vw[r], ment[r] = tag[0], tag[1]
                loadsym[r] = tag[3]
                ite[r] = tag[4]
            else:
                vw[r], ment[r] = None, False
        elif nm == "sea.store":
            mem, p, v = o[0], o[1], o[2]
            vt = op.types.split(",")[-1].strip()
            w = type_bytes(vt, aliases) or 1
            access(op, p, w, "write", op.types.split(",")[0].strip())
            tag = (V(v), M(v), w, sym.get(v, False), ite.get(v, False)) if is_ptr_type(vt, aliases) and V(v) else None
            if p in val:
                write_mem(mem, r, val[p], w, tag)
        elif nm == "sea.memset":
            mem, p, _v, ln = o[0], o[1], o[2], o[3]
            w = val.get(ln, 0) % mod
            access(op, p, w, "write", op.types)
            if p in val:
                write_mem(mem, r, val[p], w)
        elif nm == "sea.memhavoc":
            mem, p, ln = o[0], o[1], o[2]
            w = val.get(ln, 0) % mod
            access(op, p, w, "write", op.types)
            if p in val:
                write_mem(mem, r, val[p], w)
        elif nm in ("sea.memmove", "sea.memcpy"):
            dm, d, sm, s, ln = o[0], o[1], o[2], o[3], o[4]
            w = val.get(ln, 0) % mod
            access(op, s, w, "read", op.types)
            access(op, d, w, "write", op.types)
            if d in val and s in val:
                src = mem_of(sm)
                m = dict(mem_of(dm))
                for c in span(val[d], w):
                    m.pop(c, None)
                for j in range(min(w, mod)):
                    t = src.get((val[s] + j) % mod)
                    if t:
                        m[(val[d] + j) % mod] = t
                mems[r] = m
        elif r is not None:
            vw[r], ment[r] = None, any(M(x) for x in o)
        if r is not None and nm in ("sea.addr.add", "sea.ptr.add", "sea.add", "sea.select",
                                    "sea.addr.from_int", "sea.addr.to_int", "sea.addr.to_bits",
                                    "sea.addr.from_bits", "sea.ptr.to_int", "sea.ptr.from_int"):
            src = [o[1] if val.get(o[0], 0) & 1 else o[2]] if nm == "sea.select" else o
            if any(x in absb for x in src):
                absb.add(r)
        if r is not None and r not in ite:
            ite[r] = (o[1] != o[2]) if nm == "sea.select" else any(ite.get(x, False) for x in o)
        if r is not None and r not in sym:
            if nm == "sea.load" and r in loadsym:
                sym[r] = loadsym[r]
            elif nm in ("sea.nondet", "sea.load", "sea.mem.nondet"):
                sym[r] = True
            elif nm == "sea.select":
                sym[r] = sym.get(o[1] if val.get(o[0], 0) & 1 else o[2], False)
            else:
                sym[r] = any(sym.get(x, False) for x in o)
        defs[r] = op
    return registry, accesses, notes


def cells(a, n):
    mod = 1 << n
    if a["width"] >= mod:
        return set(range(mod))
    return {(a["addr"] + j) % mod for j in range(a["width"])}


def check_premises(registry, accesses, n):
    """Returns dict premise -> list of violation descriptions; A-NOWRAP in
    both readings (a-nowrap.int, a-nowrap.header)."""
    mod = 1 << n
    out = {"a-sep": [], "a-null": [], "a-nowrap.int": [], "a-nowrap.header": []}
    for i, a in enumerate(accesses):
        for b in accesses[i + 1:]:
            if a["prov"] == b["prov"]:
                continue
            if a["kind"] != "write" and b["kind"] != "write":
                continue
            common = cells(a, n) & cells(b, n)
            if common:
                out["a-sep"].append(
                    f"{a['kind']}@{a['line']} via {a['prov']} and {b['kind']}@{b['line']} via "
                    f"{b['prov']} share cell {min(common)}"
                )
    for a in accesses:
        base, size = registry[a["prov"]]
        if size == 0 and a["width"] > 0:
            out["a-null"].append(
                f"{a['kind']}@{a['line']} width {a['width']} through {a['prov']} of size 0"
            )
        if a["width"] > 0:
            lo = base + a["off"]
            if not (0 <= lo and lo + a["width"] <= mod):
                out["a-nowrap.int"].append(
                    f"{a['kind']}@{a['line']} {a['prov']}: base {base} + int off {a['off']} "
                    f"width {a['width']} leaves [0,{mod})"
                )
            ho = signed(a["addr"] - base, n)
            lo = base + ho
            if not (0 <= lo and lo + a["width"] <= mod):
                out["a-nowrap.header"].append(
                    f"{a['kind']}@{a['line']} {a['prov']}: base {base} + signed off {ho} "
                    f"width {a['width']} leaves [0,{mod})"
                )
    return out


# --------------------------------------------------------------------------
# sea-vc / sea-run interface


def vc(path, flags, timeout=TIMEOUT):
    if "--seam" not in flags:
        # the stats need --seam (an abstract program's plain --lower variant)
        flags = [f for f in flags if f not in ("--seam-stats", "--seam-check-inb-premise")]
    code, out, err = run([tool("sea-vc"), path] + flags, timeout)
    res = None
    for ln in out.splitlines():
        if ln.startswith("result: "):
            res = ln.split(": ", 1)[1].strip()
    return dict(code=code, out=out, err=err, result=res)


def premises_reported(out):
    p = {}
    for ln in out.splitlines():
        m = re.match(r"assume\.(a-sep|a-null|a-nowrap): seam=(\d+)", ln)
        if m and int(m.group(2)) > 0:
            p[m.group(1)] = int(m.group(2))
        # the lowering's drops of fresh havocs rest on A-SEP (sea-vc.cpp:4362
        # at 15538fc: `assume.a-sep: seam=<n> [drop-fresh-memhavoc=<m>]`;
        # a --lower run without --seam prints `assume.a-sep: drop-fresh-memhavoc=<m>`)
        m = re.match(r"assume\.a-sep:.*drop-fresh-memhavoc=(\d+)", ln)
        if m and int(m.group(1)) > 0:
            p["a-sep"] = p.get("a-sep", 0) + int(m.group(1))
        m = re.match(r"seam\.rule\.premise\.ptr-index: (\d+)", ln)
        if m and int(m.group(1)) > 0:
            p["ptr-index"] = int(m.group(1))
    return p


def oob_reports(out, err):
    """[(line, landing, text)] of the static out-of-object report."""
    r = []
    for ln in (out + "\n" + err).splitlines():
        m = re.match(r"seam\.out-of-object-at: \S*?:(\d+):\d+ .* lands=(\w+)", ln)
        if m:
            r.append((int(m.group(1)), m.group(2), ln))
    return r


def rules_fired(out):
    s = set()
    for ln in out.splitlines():
        m = re.match(r"seam\.rule\.([\w.-]+): (\d+)", ln)
        if m and int(m.group(2)) > 0:
            s.add(m.group(1))
    return s


def dropped_havocs(path):
    """How many sea.memhavoc ops sea-drop-fresh-memhavoc removes."""
    code, out, _ = run([tool("sea-opt"), "--sea-drop-fresh-memhavoc", path])
    if code != 0:
        return 0
    return open(path).read().count("sea.memhavoc") - out.count("sea.memhavoc")


def known_bug(rep, acc, registry, seam, orig, n):
    """Tags of the known wrong answers (the
    repros are in regress/): None for a new one."""
    rules = rules_fired(seam["out"])
    if "row.smap-abort-stride" in rules:
        # R-STRIDE skipped a store-map entry outside its object (o >= size or
        # o < 0): the fix "0 <= o < size" rejects it (regress/rstride-oob-entry.mlir); after absorb-k
        # folded the offset mod 2^n (regress/absorbk-rstride.mlir)
        if any(a["kind"] == "write" and not (0 <= a["off"] < registry[a["prov"]][1])
               for a in acc if a["op"] == "sea.store"):
            return "rstride-absorb-k" if "ptrindex.absorb-k" in rules else "rstride-entry-oob"
    if orig[0] != rep["file"] and "sea.malloc" in open(orig[0]).read() and dropped_havocs(orig[0]):
        # sea-drop-fresh-memhavoc dropped a havoc whose cells an earlier
        # access read (fresh() walks updates only, DropFreshMemHavoc.cpp:168-205
        # at sea-mlir 5d4c546):
        # through the same object (regress/drop-havoc-reread.mlir) or another provenance (regress/drop-havoc-xprov-read.mlir)
        tags = set()
        for h in acc:
            if h["op"] != "sea.memhavoc":
                continue
            for r_ in acc:
                if r_["line"] < h["line"] and r_["kind"] == "read" and cells(r_, n) & cells(h, n):
                    tags.add("drop-havoc-reread" if r_["prov"] == h["prov"] else "drop-havoc-xprov-read")
        if tags:
            return ",".join(sorted(tags))
    return None


def cex_inputs(out):
    return [ln for ln in out.splitlines() if ln.startswith(("nondet: ", "memread: "))]


def address_width(text):
    m = re.search(r"!sea\.(?:addr|ptr)<(\d+)>", text)
    return int(m.group(1)) if m else 64


def replay(path, inputs, extra=()):
    with tempfile.NamedTemporaryFile("w", suffix=".in", delete=False) as f:
        f.write("\n".join(inputs) + "\n")
        inp = f.name
    try:
        code, out, err = run([tool("sea-run"), path, f"--input-file={inp}", "--missing=zero",
                              "--trace", "--defer-memory-errors", "--format=jsonl"] + list(extra))
    finally:
        os.unlink(inp)
    values, status, stop = {}, None, None
    for ln in out.splitlines():
        try:
            rec = json.loads(ln)
        except ValueError:
            continue
        if rec.get("kind") == "value" and "value" in rec:
            m = re.search(r":(\d+):(\d+)\)?$", rec.get("loc", ""))
            if m:
                v = rec["value"]
                values[int(m.group(1))] = int(v) if not isinstance(v, int) else v
        elif rec.get("kind") == "status":
            status = rec.get("status")
            m = re.search(r":(\d+):\d+$", rec.get("op", "") or "")
            if m:
                stop = int(m.group(1))
    promise = [ln for ln in err.splitlines() if "ptr-index-promise" in ln]
    return dict(status=status, values=values, stop=stop, promise=promise, err=err)


def plain_flags(text):
    """The reference run's flags: `// plain: <flags>` in the program (tgen.py:
    --lower for wide accesses, --mem=lambda for symbolic memop lengths,
    `placed` for an abstract program), else none."""
    m = re.search(r"^// plain: (.*)$", text, re.M)
    return m.group(1).split() if m else []


def variant_flags(text, flags):
    """A variant's flags on this program: without --seam, the array encoding
    refuses symbolic memop lengths, so it gets the plain run's --mem=lambda."""
    if "--mem=lambda" in plain_flags(text) and "--seam" not in flags:
        return flags + ["--mem=lambda"]
    return flags


def place(path):
    """An abstract (sea.malloc) program placed without sea-drop-fresh-memhavoc
    (the placement steps of sea-vc-lower): the reference of the drop."""
    out = path + ".placed.mlir"
    code, _, err = run([tool("sea-opt"), "--sea-lower-tracking", "--sea-lower-fat-pointers",
                        "--sea-place-static", path, "-o", out])
    return out if code == 0 else None


def reference(path, flags=None):
    """The plain (reference) sea-vc run of a program; for an abstract one the
    run on its placed form (no drop of fresh havocs), with `placed` set."""
    text = open(path).read()
    flags = plain_flags(text) if flags is None else flags
    if "placed" in flags:
        pl = place(path)
        if pl is None:
            return dict(code=-1, out="", err="placement failed", result=None)
        r = vc(pl, ["--lower"] + [f for f in flags if f != "placed"])
        r["placed"] = pl
        return r
    r = vc(path, flags)
    if r["result"] is None and not flags:
        r = vc(path, ["--lower"])
    return r


def classify(path, variant, plain=None, seam=None, source="plain", orig=None):
    """Decide one candidate. Returns a dict with 'class'.

    source="plain": the candidate is a --seam unsat against a plain sat; the
    execution is plain's counterexample (it fails the assertion).
    source="seam": the candidate is a --seam sat whose model does not replay
    (sea-vc exit 2, vc.replay-mismatch); the execution is the --seam model's
    (any status). A reported premise that holds there makes the --seam model
    wrong about a real execution: BUG. Classes get a "-SAT" suffix.
    The plain run is `reference` (the program's `// plain:` flags). An
    abstract program (sea.malloc) is judged on its placed form: the
    execution is the placed program's, the premises are the variant's on
    the abstract program (sea-drop-fresh-memhavoc runs there only)."""
    text = open(path).read()
    orig = orig or (path, variant)
    if "sea.malloc" in text and orig[0] == path:
        if plain is None or "placed" not in plain:
            pf = plain_flags(text)
            plain = reference(path, pf if "placed" in pf else ["placed"] + pf)
        if seam is None:
            seam = vc(path, variant_flags(text, variant) + ["--seam-stats"])
        if plain["result"] is None:
            return {"file": path, "variant": " ".join(variant), "class": "NO-PLACE",
                    "err": plain["err"][-300:]}
        try:
            rep = classify(plain["placed"], [f for f in variant if f != "--lower"], plain, seam,
                           source, orig=(path, variant))
        finally:
            os.unlink(plain["placed"])
        rep["file"], rep["variant"], rep["abstract"] = path, " ".join(variant), True
        return rep
    if "--lower" in variant:
        # the premises speak about the program sea-vc encodes: judge them on
        # the lowered program (the lowering may drop dead accesses), with
        # the variant's other flags; the --seam answer is the variant's on the
        # program itself (--seam-wide keeps wide accesses whole only there)
        pf = plain_flags(text)
        if seam is None:
            seam = vc(path, variant + ["--seam-stats"])
        low = path + ".lowered.mlir"
        code, out, err = run([tool("sea-opt"), path, "--sea-vc-lower", "-o", low])
        if code == 0:
            try:
                rest = [f for f in variant if f != "--lower"]
                pl = vc(low, [f for f in pf if f != "--lower"])
                rep = classify(low, rest, pl, seam, source, orig=(path, variant))
                rep["file"], rep["variant"] = path, " ".join(variant)
                return rep
            finally:
                os.unlink(low)
    n = address_width(text)
    if plain is None:
        plain = reference(path)
    if seam is None:
        seam = vc(path, variant + ["--seam-stats"])
    rep = dict(file=path, variant=" ".join(variant), plain=plain["result"],
               seam=seam["result"], source=source)
    sfx = "" if source == "plain" else "-SAT"
    if source == "plain":
        if not (plain["result"] == "sat" and seam["result"] == "unsat"):
            rep["class"] = "NO-CANDIDATE"
            return rep
        rr = replay(path, cex_inputs(plain["out"]))
        rep["replay"] = rr["status"]
        if rr["status"] != "assert-failed":
            rep["class"] = "NO-REPLAY"
            return rep
    else:
        if not (seam["result"] == "sat" and seam["code"] == 2):
            rep["class"] = "NO-CANDIDATE"
            return rep
        rr = replay(path, cex_inputs(seam["out"]))
        rep["replay"] = rr["status"]
        if rr["status"] in (None, "error"):
            rep["class"] = "NO-REPLAY" + sfx
            return rep
    registry, acc, notes = build_accesses(text, rr["values"], rr["stop"] or 10**9, n)
    # sea-mlir 19a433a: a keyed (companion) access with no program access of
    # its kind at the same address in its block is counted as a program
    # access (warning vc.seam-companion-unmirrored, at its location); 5d4c546
    # ignored the kind. The warning names those accesses.
    warned = {int(m) for m in re.findall(
        r'counted as a program access at loc\("[^"]*":(\d+):\d+\) \[vc\.seam-companion-unmirrored\]',
        seam["out"] + seam["err"])}
    if warned:
        _, kacc, _ = build_accesses(text, rr["values"], rr["stop"] or 10**9, n, keyed=True)
        acc = sorted(acc + [k for k in kacc if k["keyed"] and k["line"] in warned],
                     key=lambda k: k["line"])
    viol = check_premises(registry, acc, n)
    reported = premises_reported(seam["out"])
    rep["reported"] = reported
    rep["accesses"] = [
        f"{a['kind']}@{a['line']} {a['prov']}{a['off']:+d} addr={a['addr']} w={a['width']}"
        + (" sym" if a["sym"] else "") + (" ite" if a["ite"] else "")
        for a in acc
    ]
    rep["notes"] = notes
    failing = {}
    if "a-sep" in reported and viol["a-sep"]:
        failing["a-sep"] = viol["a-sep"]
    if "a-null" in reported and viol["a-null"]:
        failing["a-null"] = viol["a-null"]
    if "ptr-index" in reported and rr["promise"]:
        failing["ptr-index"] = rr["promise"]
    nowrap_ok = ["int", "header"]
    if "a-nowrap" in reported:
        nowrap_ok = [r for r in ("int", "header") if not viol["a-nowrap." + r]]
        if not nowrap_ok:
            failing["a-nowrap"] = viol["a-nowrap.int"] + viol["a-nowrap.header"]
    rep["nowrap_ok"] = nowrap_ok
    rep["failing"] = failing
    if not failing:
        rep["class"] = "BUG" + sfx
        kb = known_bug(rep, acc, registry, seam, orig, n)
        if kb:
            rep["known"] = kb
            return rep
        return rep
    # was the failure reported?
    oob = oob_reports(seam["out"], seam["err"])
    inb = vc(orig[0], orig[1] + ["--seam-check-inb-premise", "--seam-stats"])
    inb_warn = "inb-premise-unrecorded" in (inb["out"] + inb["err"])
    # sea-vc's claim (sea-vc.cpp:6507-6544 at 5d4c546): an execution that
    # reaches a static out-of-object access landing in another object,
    # shared, unknown or null is outside the unsat's guarantee; gap ones
    # "keep A-SEP and A-NULL ... the answer rests on the premises as
    # reported". --seam-check-inb-premise warns about unrecorded A-INB
    # conditions of cmp.diff-base (A-SEP).
    executed = {a["line"] for a in acc}
    disclaimed = [t for l, land, t in oob if land != "gap" and l in executed]
    unreported = []
    for prem in failing:
        # a violation through an access that vc.seam-companion-unmirrored
        # names is disclosed by that warning
        hit = (bool(disclaimed) or (prem == "a-sep" and inb_warn)
               or any(f"@{l} " in v for v in failing[prem] for l in warned))
        if not hit:
            unreported.append(prem)
    rep["disclaimed"] = disclaimed
    rep["oob"] = [t for _, _, t in oob]
    rep["inb_warn"] = inb_warn
    rep["unreported"] = unreported
    if not unreported:
        rep["class"] = "EXPECTED" + sfx
        return rep
    # gap kind of a violation: "numeral" when every access in it has a
    # numeral offset (no nondet or loaded data, select conditions aside), one
    # of them is outside its object and none goes through an ite: a static
    # check of numeral offsets sees all of it; "numeral-ite" the same with an
    # ite on the way (the static check is path-insensitive: it reports only
    # an access outside on every alternative); else "symbolic", the blind
    # spot of the numeral-only static check.
    def gap_kind(d):
        ks = [(k, int(l)) for k, l in re.findall(r"(read|write)@(\d+)", d)]
        ms = [a for a in acc if (a["kind"], a["line"]) in ks]
        if not ms or any(a["sym"] for a in ms) or not any(
                not (0 <= a["off"] and a["off"] + a["width"] <= registry[a["prov"]][1])
                for a in ms):
            return "symbolic"
        return "numeral-ite" if any(a["ite"] for a in ms) else "numeral"

    kinds = {gap_kind(d) for p in unreported for d in failing[p]}
    rep["gap"] = next(k for k in ("numeral", "numeral-ite", "symbolic") if k in kinds or k == "symbolic")
    sc = vc(orig[0], orig[1] + ["--seam-check"], timeout=TIMEOUT)
    rep["seam_check"] = seam_check_class(sc["code"], sc["out"] + sc["err"])
    # known: (SeaMRules.hh:2028 armNodeBase, OpSem static check): an
    # access through a ptr.index over an absolute (from_int) base gets no
    # static out-of-object report
    if any(a["absolute"] for a in acc if any(f"{a['kind']}@{a['line']} " in d + " "
                                              for p in unreported for d in failing[p])):
        rep["known"] = "absolute-base-node"
    # sea-drop-fresh-memhavoc erased a havoc whose range leaves its object
    # (counted as A-SEP reliance, DropFreshMemHavoc.cpp:282-284 at 5d4c546),
    # before the static out-of-object report could see it; the failing pair
    # has that havoc in it (found/drop-havoc-oob-range.mlir)
    if (not rep.get("known") and orig[0] != path and "a-sep" in unreported
            and dropped_havocs(orig[0])
            and any(a["op"] == "sea.memhavoc"
                    and not (0 <= a["off"] and a["off"] + a["width"] <= registry[a["prov"]][1])
                    and f"{a['kind']}@{a['line']} " in d + " "
                    for d in failing["a-sep"] for a in acc)):
        rep["known"] = "drop-havoc-oob-range"
    # known (memop skip never checked): row.m{set,copy,havoc}-skip decide in decideInPair, which
    # never calls checkInbPremise (SeaMRules.hh:5370-5410 at 5d4c546): a memop range
    # breaking A-SEP is neither checked nor warned about
    if (not rep.get("known") and "a-sep" in unreported
            and rules_fired(seam["out"]) & {"row.mset-skip", "row.mcopy-skip", "row.mhavoc-skip"}
            and any(re.search(r"(?:read|write)@(\d+)", d) and any(
                a["op"] in ("sea.memset", "sea.memmove", "sea.memhavoc")
                and f"{a['kind']}@{a['line']} " in d + " " for a in acc) for d in failing["a-sep"])):
        rep["known"] = "memop-skip-unchecked"
    rep["class"] = "CHECK-GAP" + sfx
    return rep


def premises_hold(path):
    """For band programs: the premises (A-SEP, A-NULL, A-NOWRAP in some
    reading, the ptr.index promises) hold on the execution with every
    unset input zero, and the run is not blocked."""
    text = open(path).read()
    n = address_width(text)
    m = re.search(r"^// inputs: (\S*)$", text, re.M)
    inputs = [f"--input={x}" for x in m.group(1).split(",") if x] if m else []
    rr = replay(path, [], extra=inputs)
    if rr["status"] in (None, "error", "assume-blocked") or rr["promise"]:
        return False
    registry, acc, _ = build_accesses(text, rr["values"], rr["stop"] or 10**9, n)
    v = check_premises(registry, acc, n)
    return (not v["a-sep"] and not v["a-null"]
            and (not v["a-nowrap.int"] or not v["a-nowrap.header"]))


def main(argv):
    import argparse

    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("file")
    ap.add_argument("flags", nargs="*", help="the --seam variant's sea-vc flags (default --seam)")
    args = ap.parse_args(argv)
    flags = args.flags or ["--seam"]
    rep = classify(args.file, flags)
    print(json.dumps(rep, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
