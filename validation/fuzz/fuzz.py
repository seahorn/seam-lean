#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Differential fuzzer of `sea-vc --seam` with the premise oracle.

  fuzz.py run [--time S] [--jobs J] [--seed K] [--out DIR] [--mode M]
      generate programs (gen.py), run plain sea-vc and the --seam variants
      (VARIANTS), classify every candidate (--seam unsat, plain sat) with
      oracle.classify, and keep BUG / CHECK-GAP / ANOMALY programs in DIR
      with a jsonl log and a summary by signature. J worker processes, each
      running one sea-vc / sea-run at a time (at most J tool processes).
  fuzz.py min FILE VARIANT... [--out F]
      line-deletion minimization that keeps FILE's class on the variant.
  fuzz.py regress
      the oracle on the known repros (regress/expected.txt).
  fuzz.py check FILE [VARIANT...]
      the oracle on every variant (default: all of VARIANTS).

The tool binaries come from $SEA_MLIR_BIN (default ../sea-mlir/build/bin next to this checkout);
every tool run is under `timeout $SEAM_FUZZ_TIMEOUT` (default 60 s).
"""

import argparse
import collections
import json
import multiprocessing as mp
import os
import re
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen  # noqa: E402
import oracle  # noqa: E402

VARIANTS = {
    "seam": ["--seam"],
    "arm1": ["--seam", "--seam-arm=1"],
    "stride": ["--seam", "--seam-stride"],
    "nosmap": ["--seam", "--seam-store-map=0"],
    "arm0": ["--seam", "--seam-arm=0"],
    "stride-nosmap": ["--seam", "--seam-stride", "--seam-store-map=0"],
    "lower": ["--lower", "--seam"],
    "lower-stride": ["--lower", "--seam", "--seam-stride"],
}
VARIANTS.update({
    "wide": ["--seam", "--seam-wide"],
    "lower-wide": ["--lower", "--seam", "--seam-wide"],
    "lower-only": ["--lower"],
})
# arm1 is the default spelled out; it is skipped by `run` (same flags as seam).
# The wide variants and lower-only (an abstract program's own lowering: the
# drop of fresh havocs) run only in the modes that need them.
RUN_VARIANTS = [k for k in VARIANTS if k not in ("arm1", "wide", "lower-wide", "lower-only")]
# the targeted modes (tgen.py) run the variants of their rule family
MODE_VARIANTS = {
    "stride": ["stride", "lower-stride", "seam"],
    "memop": ["seam", "nosmap", "arm0", "lower"],
    "memop-abstract": ["lower-only", "lower", "lower-stride"],
    "wide": ["lower-wide", "wide", "lower"],
}

KEY_RULES = [
    "row.smap-abort-stride", "ptrindex.absorb-k", "arm.skip", "arm.skip-diff-base",
    "cmp.diff-base", "row.smap-skip", "row.store-skip", "cmp.stride", "addr.prune-size0",
    "wow.commute", "smap.commute", "cmp.layout", "mem.in-layout", "row.leaf-split",
    "ptr.load-resolve", "ptrindex.pull-ite", "mem.skip", "mem.disjoint",
]


def rules_fired(out):
    s = set()
    for ln in out.splitlines():
        m = re.match(r"seam\.rule\.([\w.-]+): (\d+)", ln)
        if m and int(m.group(2)) > 0:
            s.add(m.group(1))
    return s


def signature(rep, seam_out):
    rules = sorted(r for r in rules_fired(seam_out) if r in KEY_RULES or r.startswith("mem."))
    prem = sorted(rep.get("unreported") or rep.get("failing") or rep.get("reported") or [])
    return "|".join([rep["class"], rep.get("known", ""), rep.get("gap", ""), ",".join(prem), "nowrap=" + "/".join(rep.get("nowrap_ok", [])),
                     ",".join(rules)])


def one(args):
    """Runs one generated program. Returns (seed, mode, text, [results])."""
    seed, mode, tmpdir = args
    mode, text = gen.generate(seed, mode)
    path = os.path.join(tmpdir, f"p{seed}.mlir")
    with open(path, "w") as f:
        f.write(text)
    abstract = "sea.malloc" in text
    if mode in ("band", "alias") or (mode in gen.TARGETED and not abstract):
        # rejection sampling: keep a program whose execution keeps the premises
        for k in range(1, 40):
            if oracle.premises_hold(path):
                break
            _, text = gen.generate(seed * 1000 + k, mode)
            with open(path, "w") as f:
                f.write(text)
        else:
            os.unlink(path)
            return seed, mode, text, [dict(cls="BAND-REJECTED", variant="-")], 0
    abstract = "sea.malloc" in text
    res = []
    plain = oracle.reference(path)
    if plain.get("placed"):
        os.unlink(plain["placed"])
        plain["placed"] = None
    if plain["code"] == 124 or plain["result"] == "unknown":
        os.unlink(path)
        return seed, mode, text, [dict(cls="TIMEOUT", variant="plain")], 0
    if plain["result"] is None:
        res.append(dict(cls="INVALID", variant="plain", err=(plain["err"] + plain["out"])[-400:]))
        os.unlink(path)
        return seed, mode, text, res, 0
    nvar = 0
    names = RUN_VARIANTS
    if mode in gen.TARGETED:
        names = MODE_VARIANTS["memop-abstract" if abstract else mode]
    for name in names:
        flags = VARIANTS[name]
        s = oracle.vc(path, oracle.variant_flags(text, flags) + ["--seam-stats"])
        nvar += 1
        if s["code"] == 2 and s["result"] == "sat":
            rep = oracle.classify(path, flags, plain=None if abstract else plain, seam=s, source="seam")
            rep["cls"] = rep["class"]
            rep["variant"] = name
            rep["sig"] = signature(rep, s["out"])
            res.append(rep)
            continue
        if s["code"] == 124 or s["result"] == "unknown":
            res.append(dict(cls="TIMEOUT", variant=name, plain=plain["result"]))
            continue
        if s["code"] == 4 and s["result"] == "sat" and "vc.ack-stride-promise-broken" in s["err"]:
            res.append(dict(cls="SAT-STRIDE-PROMISE-BROKEN", variant=name))
            continue
        if s["code"] == 4 and s["result"] == "sat":
            # sat, the model does not replay and sea-vc names the out-of-object
            # access itself (vc.seam-inb-spurious, sea-vc.cpp:10648-10664)
            res.append(dict(cls="SAT-INB-SPURIOUS", variant=name))
            continue
        if s["code"] != 0 or s["result"] not in ("sat", "unsat"):
            res.append(dict(cls="ANOMALY", variant=name, code=s["code"], result=s["result"],
                            plain=plain["result"], err=(s["err"] + s["out"])[-600:]))
            continue
        if plain["result"] == "unsat" and s["result"] == "sat":
            res.append(dict(cls="ANOMALY", variant=name, code=s["code"], result="sat",
                            plain="unsat", err="seam sat (replayed) vs plain unsat"))
            continue
        if plain["result"] == "sat" and s["result"] == "unsat":
            rep = oracle.classify(path, flags, plain=None if abstract else plain, seam=s)
            rep["cls"] = rep["class"]
            rep["variant"] = name
            rep["sig"] = signature(rep, s["out"])
            res.append(rep)
    os.unlink(path)
    return seed, mode, text, res, nvar


def cmd_run(a):
    os.makedirs(a.out, exist_ok=True)
    log = open(os.path.join(a.out, "log.jsonl"), "a")
    counts = collections.Counter()
    sigs = collections.defaultdict(list)
    start = time.time()
    programs = variants = 0

    def summary():
        summ = dict(programs=programs, variant_runs=variants, seconds=round(time.time() - start),
                    counts=dict(counts), signatures={k: v[:10] + [len(v)] for k, v in sigs.items()})
        with open(os.path.join(a.out, "summary.json"), "w") as f:
            json.dump(summ, f, indent=1)
        return summ

    with tempfile.TemporaryDirectory(dir=a.out) as tmp:
        def jobs():
            k = a.seed
            while time.time() - start < a.time and (a.n == 0 or k < a.seed + a.n):
                modes = a.mode.split(",") if a.mode else [None]
                yield (k, modes[k % len(modes)], tmp)
                k += 1

        with mp.Pool(a.jobs) as pool:
            for seed, mode, text, res, nvar in pool.imap_unordered(one, jobs()):
                programs += 1
                variants += nvar
                counts[f"mode.{mode}"] += 1
                for r in res:
                    counts[r["cls"]] += 1
                    if r["cls"] in ("NO-CANDIDATE", "BAND-REJECTED", "TIMEOUT", "SAT-INB-SPURIOUS"):
                        continue
                    r["seed"], r["mode"] = seed, mode
                    log.write(json.dumps(r) + "\n")
                    log.flush()
                    if r["cls"] not in ("EXPECTED", "EXPECTED-SAT"):
                        err = re.sub(r"\S*/p\d+\.mlir[\S]*", "F", r.get("err", ""))
                        sig = r.get("sig") or f"{r['cls']}|{r['variant']}|{err[:80]}"
                        sigs[sig].append((seed, r["variant"]))
                        if len(sigs[sig]) <= 3:
                            fn = os.path.join(a.out, f"{r['cls'].lower()}-{seed}-{r['variant']}.mlir")
                            with open(fn, "w") as f:
                                f.write(text)
                if programs % 50 == 0:
                    summary()
                    print(f"[{time.time() - start:.0f}s] programs={programs} variants={variants} "
                          f"{dict((k, v) for k, v in counts.items() if not k.startswith('mode.'))}",
                          flush=True)
    summ = summary()
    print(json.dumps(summ, indent=1))


def same_class(path, flags, want):
    sat = want["class"].endswith("-SAT")
    plain = oracle.reference(path)
    if plain.get("placed"):
        os.unlink(plain["placed"])
    if plain["result"] not in ("sat", "unsat") or (not sat and plain["result"] != "sat"):
        return False
    s = oracle.vc(path, oracle.variant_flags(open(path).read(), flags) + ["--seam-stats"])
    if sat and not (s["result"] == "sat" and s["code"] == 2):
        return False
    if not sat and s["result"] != "unsat":
        return False
    rep = oracle.classify(path, flags, seam=s, source="seam" if sat else "plain")
    if rep["class"] != want["class"] or rep.get("known") != want.get("known"):
        return False
    if want["class"].startswith("CHECK-GAP"):
        return set(rep["unreported"]) == set(want["unreported"]) and rep["gap"] == want["gap"]
    if want["class"].startswith("BUG"):
        return set(rep["nowrap_ok"]) & set(want["nowrap_ok"]) != set() or "a-nowrap" not in rep["reported"]
    return True


def minimize(path, flags, out):
    text = open(path).read()
    want = oracle.classify(path, flags)
    if want["class"] == "NO-CANDIDATE":
        want = oracle.classify(path, flags, source="seam")
    if not want["class"].startswith(("BUG", "CHECK-GAP")):
        print(f"not a hit: {want['class']}")
        return None
    lines = text.splitlines()
    fixed = lambda ln: (not ln.strip() or ln.startswith(("!", "sea.program", "}", "//"))
                        or "sea.halt" in ln or "sea.assert" in ln)
    tmp = out + ".try.mlir"
    changed = True
    while changed:
        changed = False
        i = len(lines) - 1
        while i >= 0:
            if fixed(lines[i]):
                i -= 1
                continue
            cand = lines[:i] + lines[i + 1:]
            with open(tmp, "w") as f:
                f.write("\n".join(cand) + "\n")
            if same_class(tmp, flags, want):
                lines = cand
                changed = True
            i -= 1
    os.unlink(tmp)
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")
    rep = oracle.classify(out, flags, source="seam" if want["class"].endswith("-SAT") else "plain")
    print(json.dumps(rep, indent=1))
    return out


def cmd_min(a):
    minimize(a.file, VARIANTS.get(a.variant[0], a.variant) if len(a.variant) == 1 else a.variant,
             a.out or re.sub(r"\.mlir$", "", a.file) + ".min.mlir")


def cmd_check(a):
    names = a.variant or list(VARIANTS)
    for v in names:
        flags = VARIANTS.get(v, [v])
        rep = oracle.classify(a.file, flags)
        if rep["class"] == "NO-CANDIDATE":
            rep = oracle.classify(a.file, flags, source="seam")
        print(f"{v:14} {rep['class']:14} known={rep.get('known')} gap={rep.get('gap')} check={rep.get('seam_check')} "
              f"reported={rep.get('reported')} "
              f"failing={list(rep.get('failing', {}))} unreported={rep.get('unreported')} "
              f"nowrap_ok={rep.get('nowrap_ok')}")


def cmd_regress(a):
    """The oracle on the known repros: regress/expected.txt (file variant
    class tag); a file is looked up in regress/ then found/."""
    here = os.path.dirname(os.path.abspath(__file__))
    bad = 0
    for ln in open(os.path.join(here, "regress", "expected.txt")):
        if not ln.strip() or ln.startswith("#"):
            continue
        fn, var, cls, tag = ln.split()[:4]
        path = next(p for p in (os.path.join(here, d, fn) for d in ("regress", "found"))
                    if os.path.exists(p))
        rep = oracle.classify(path, VARIANTS[var])
        if rep["class"] == "NO-CANDIDATE" and cls.endswith("-SAT"):
            rep = oracle.classify(path, VARIANTS[var], source="seam")
        got = {"nowrap": "/".join(rep.get("nowrap_ok", [])), "gap": rep.get("gap"),
               "known": rep.get("known")}
        ok = rep["class"] == cls and (tag == "-" or str(got[tag.split("=")[0]]) == tag.split("=")[1])
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {fn:30} {var:8} {rep['class']:14} "
              f"nowrap={got['nowrap']} gap={got['gap']} known={got['known']}")
    sys.exit(1 if bad else 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--time", type=float, default=600)
    r.add_argument("-n", type=int, default=0, help="number of programs (0: until --time)")
    r.add_argument("--jobs", type=int, default=3)
    r.add_argument("--seed", type=int, default=0)
    r.add_argument("--mode", help="comma-separated modes, round robin (default: random per program): "
                   + ", ".join(gen.MODES))
    r.add_argument("--out", default="fuzz-out")
    m = sub.add_parser("min")
    m.add_argument("file")
    m.add_argument("variant", nargs="+", help="a VARIANTS name or sea-vc flags (after --)")
    m.add_argument("--out")
    c = sub.add_parser("check")
    c.add_argument("file")
    c.add_argument("variant", nargs="*")
    sub.add_parser("regress")
    a = ap.parse_args()
    {"run": cmd_run, "min": cmd_min, "check": cmd_check, "regress": cmd_regress}[a.cmd](a)


if __name__ == "__main__":
    main()
