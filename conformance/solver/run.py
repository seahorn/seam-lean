#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Solver lane: compare `SeaM.Target.eval` with sea-mlir's Expr -> solver path and z3.

Generates the cases of `cases.py` and evaluates all of them three ways: one
Lean program (`Target.eval`), one sea-expr-eval call (one solver query; cases
with a tool line only) and one call of the pinned z3 on SMT-LIB
`(simplify ...)` terms. Any disagreement with Lean fails the run and prints
the cases. Then runs each control (a wrong extract or concat convention on
the tool and SMT-LIB side) and fails unless both oracles reject it. On
success, writes `evidence/summary.json` and `evidence/manifest.json`.

Run from the Lean checkout (`just solver-conformance`):

    python3 conformance/solver/run.py --sea ../sea-mlir-conf --build ../sea-mlir-conf/build-release

The build must already contain bin/sea-expr-eval (`ninja sea-expr-eval`);
this script does not build C++. z3 is the binary SEA_Z3 of the build's CMake
cache. The script runs `lake build SeaM.Core.Syntax` first, so the Lean
modules evaluated are those of the recorded commit.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
sys.path.insert(0, str(HERE))
import cases as gen  # noqa: E402
sys.path.insert(0, str(HERE.parent))
from portable import portable as _portable  # noqa: E402
from lean_identity import lean_identity  # noqa: E402

OUT = HERE / 'evidence'
WORK = LEAN / 'conformance/results/solver'
SOLVER = 'z3'
LEAN_MODULE = 'SeaM.Core.Syntax'  # the module the generated program imports
# Lean inputs that must be committed before a run: the semantics and this lane.
CLEAN_PATHS = ['SeaM', 'conformance/solver/cases.py', 'conformance/solver/run.py',
               'conformance/portable.py', 'conformance/lean_identity.py']


def portable(p):
    """See portable.portable."""
    return _portable(p, LEAN)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git(path, *args):
    return subprocess.check_output(['git', '-C', str(path), *args], text=True).strip()


def timed(args, **kw):
    t = time.monotonic()
    p = subprocess.run([str(a) for a in args], text=True, capture_output=True, **kw)
    return p, round(time.monotonic() - t, 2)


def run_tool(tool, cases, name, mutation=None):
    """sea-expr-eval on the cases with a tool line: one solver query."""
    path = WORK / f'{name}.txt'
    text = gen.tool_input(cases, mutation)
    path.write_text(text)
    p, secs = timed([tool, f'--solver={SOLVER}', path])
    if p.returncode:
        raise RuntimeError(f'sea-expr-eval failed on {path}:\n{p.stderr}')
    vals = gen.parse_values(p.stdout, text.count('\n'), 'sea-expr-eval')
    return gen.spread_tool(cases, vals), secs


def run_z3(z3, cases, name, mutation=None):
    """The pinned z3 on SMT-LIB `(simplify ...)` of every case: one z3 call."""
    path = WORK / f'{name}.smt2'
    path.write_text(gen.smt_input(cases, mutation))
    p, secs = timed([z3, path])
    if p.returncode:
        raise RuntimeError(f'z3 failed on {path}:\n{p.stdout}\n{p.stderr}')
    return gen.parse_z3(p.stdout, len(cases)), secs


def run_lean(cases):
    path = WORK / 'Cases.lean'
    path.write_text(gen.lean_program(cases))
    p, secs = timed(['lake', 'env', 'lean', '--run', path], cwd=LEAN)
    if p.returncode:
        raise RuntimeError(f'Lean failed on {path}:\n{p.stdout}\n{p.stderr}')
    return gen.parse_values(p.stdout, len(cases), 'Lean'), secs


def show(bad, limit=20):
    for c in bad[:limit]:
        print(f'  {c["op"]} widths {c["widths"]} args {c["args"]}: Lean {c["lean"]}, '
              f'sea-expr-eval {c["tool"]}, z3 {c["z3"]}\n'
              f'    lean: {gen.lean_term(c)}\n    tool: {gen.tool_line(c)}\n    smt:  {gen.smt_term(c)}',
              file=sys.stderr)
    if len(bad) > limit:
        print(f'  ... {len(bad) - limit} more', file=sys.stderr)


def cmake_cache(build):
    out = {}
    for line in (build / 'CMakeCache.txt').read_text().splitlines():
        m = re.match(r'([A-Za-z_0-9]+):[A-Z]+=(.*)$', line)
        if m:
            out[m[1]] = m[2]
    return out


def solver_library(tool):
    ldd = subprocess.run(['ldd', str(tool)], text=True, capture_output=True).stdout
    m = re.search(r'(libz3\S*) => (\S+)', ldd)
    if not m:
        raise RuntimeError(f'{tool} does not link a z3 library')
    path = Path(m[2]).resolve()
    return {'soname': m[1], 'path': portable(path), 'sha256': sha256(path)}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--sea', type=Path, default=LEAN.parent / 'sea-mlir-conf',
                   help='sea-mlir checkout (for its revision)')
    p.add_argument('--build', type=Path, default=None,
                   help='its build directory with bin/sea-expr-eval (default <sea>/build-release)')
    p.add_argument('--no-evidence', action='store_true', help='compare only; write no evidence')
    a = p.parse_args()
    sea = a.sea.resolve()
    build = (a.build or sea / 'build-release').resolve()
    tool_bin = build / 'bin/sea-expr-eval'
    if not tool_bin.is_file():
        sys.exit(f'solver conformance: FAIL: {tool_bin} not found; build it with '
                 f'`ninja -C {build} sea-expr-eval`')
    status = git(LEAN, 'status', '--porcelain', '--', *CLEAN_PATHS)
    if status and not a.no_evidence:
        sys.exit(f'solver conformance: FAIL: commit the Lean inputs first:\n{status}')
    WORK.mkdir(parents=True, exist_ok=True)

    cache = cmake_cache(build)
    z3 = cache.get('SEA_Z3')
    if not z3 or not Path(z3).is_file():
        sys.exit(f'solver conformance: FAIL: SEA_Z3 of {build} names no z3 binary')

    p, build_secs = timed(['lake', 'build', LEAN_MODULE], cwd=LEAN)
    if p.returncode:
        sys.exit(f'solver conformance: FAIL: lake build {LEAN_MODULE}:\n{p.stdout}\n{p.stderr}')

    cases = gen.generate()
    lean, lean_secs = run_lean(cases)
    tool, tool_secs = run_tool(tool_bin, cases, 'cases')
    smt, z3_secs = run_z3(z3, cases, 'cases')
    bad = gen.mismatches(cases, lean, tool, smt)
    if bad:
        print(f'solver conformance: {len(bad)} of {len(cases)} cases disagree:', file=sys.stderr)
        show(bad)
        (WORK / 'mismatches.json').write_text(json.dumps(bad, indent=1) + '\n')
        sys.exit(f'solver conformance: FAIL; cases in {WORK / "mismatches.json"}')

    # Controls: the Lean values stay; the tool lines and SMT-LIB terms change.
    controls = {}
    for name, op in gen.MUTATIONS.items():
        idx = [i for i, c in enumerate(cases) if c['op'] == op]
        mcases = [cases[i] for i in idx]
        mlean = [lean[i] for i in idx]
        mtool, _ = run_tool(tool_bin, mcases, f'control-{name}', name)
        msmt, _ = run_z3(z3, mcases, f'control-{name}', name)
        none = [None] * len(mcases)
        controls[name] = {
            'operator': op, 'cases': len(mcases),
            'rejected_by': {'sea-expr-eval': len(gen.mismatches(mcases, mlean, mtool, mlean)),
                            'z3': len(gen.mismatches(mcases, mlean, none, msmt))}}
        for oracle, k in controls[name]['rejected_by'].items():
            if not k:
                sys.exit(f'solver conformance: FAIL: control {name}: {oracle} found no mismatch')

    ops = gen.summarize(cases)
    for e in ops.values():
        e['status'] = 'pass'
    summary = {
        'lane': 'solver',
        'syntax': 'SeaM.Target',
        'solver': SOLVER,
        'oracles': {'sea-expr-eval': 'the C++ Expr -> z3 path (model values)',
                    'z3': 'the pinned z3 on SMT-LIB text, (simplify ...)'},
        'cases': len(cases),
        'cases_sha256': gen.cases_digest(cases),
        'mismatches': 0,
        'exhaustive_widths': list(gen.WIDTHS),
        'edge_widths': list(gen.EDGE_WIDTHS),
        'concat_exhaustive_total_width': gen.CONCAT_TOTAL,
        'seed': gen.SEED,
        'operators': ops,
        'controls': controls,
    }
    print(f'solver conformance: PASS; {len(cases)} cases, {len(ops)} operators, 0 mismatches; '
          f'Lean {lean_secs}s, sea-expr-eval {tool_secs}s, z3 {z3_secs}s; controls '
          + ', '.join(f'{k} rejected by ' + ', '.join(f'{o} {n}/{v["cases"]}' for o, n in v['rejected_by'].items())
                      for k, v in controls.items()))
    if a.no_evidence:
        return

    cxx = cache.get('CMAKE_CXX_COMPILER', 'c++')
    version = subprocess.run([str(tool_bin), '--version'], text=True, capture_output=True).stdout
    manifest = {
        'sea_mlir_commit': git(sea, 'rev-parse', 'HEAD'),
        'sea_expr_eval_source_sha256': sha256(sea / 'tools/sea-expr-eval/sea-expr-eval.cpp'),
        'local_binary_sha256': {'sea-expr-eval': sha256(tool_bin), 'z3': sha256(z3)},
        'tool_version': [l.strip() for l in version.splitlines() if l.strip()],
        'build_directory': portable(build),
        'configure_cache': sorted(f'{k}=' + (portable(cache[k]) if cache[k].startswith('/') else cache[k]) for k in
                                  ('CMAKE_BUILD_TYPE', 'CMAKE_CXX_COMPILER', 'SEA_Z3', 'Z3_ROOT') if k in cache),
        'solver': SOLVER,
        'solver_library': solver_library(tool_bin),
        'z3_binary': portable(z3),
        'solver_version': subprocess.check_output([z3, '--version'], text=True).strip(),
        'compiler': subprocess.check_output([cxx, '--version'], text=True).splitlines()[0],
        **lean_identity(LEAN),
        'lean_input_status': status,
        'lean_version': subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=LEAN,
                                                text=True).strip(),
        'source_sha256': {f'conformance/{f}': sha256(HERE.parent / f)
                          for f in ('solver/cases.py', 'solver/run.py', 'portable.py',
                                    'lean_identity.py')},
        'wall_seconds': {'lean': lean_secs, 'sea-expr-eval': tool_secs, 'z3': z3_secs},
    }
    OUT.mkdir(exist_ok=True)
    (OUT / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    (OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')


if __name__ == '__main__':
    main()
