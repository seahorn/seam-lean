# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Parity coverage: C++ rewrite labels and decision sites vs the Lean map.

Reads sea-mlir at a revision via `git show` / `git ls-tree`.

Labels. The rule files (FILES) are scanned for quoted dotted labels
(comments stripped); DERIVED sources add names the C++ builds from a fixed
prefix (Ackermann's `vc.ackermann-<counter>` stat lines, the canonicalizer's
`canon.fold` log kinds). Each label is classified explicitly: mapped
(theorem-map.json), excluded (exclusions.json, with a reason) or UNMAPPED.
Mapped labels missing from C++ are STALE. An exclusion is a reason string (the
label rewrites nothing: a counter, census line, refusal or diagnostic) or an
object {"class": "known-gap", "reason", "gap"}: a rewrite with no Lean model,
whose `gap` names the missing model; the report counts those on their own.

Scope and sites (sites.json). Every C++/TableGen source under include/, lib/
and tools/ must be classified: `rules` (exactly FILES), `sites` (holds
meaning-relevant decisions without a label, listed as sites) or `out` (with a
reason). A site is `<path>::<name>` with an anchor that must occur in the
file; its status is mapped (theorems), refuted (a Lean control shows the C++
changes the verdict), excluded (reason) or UNMAPPED.

Fail-closed: an unclassified or doubly classified source, a scope entry that
matches nothing, a `sites` file without a site, a site whose anchor is
missing, a derived source whose anchor or names are missing, or a malformed
entry is an error (exit 1). Unmapped labels and sites are the report, not an
error.

Parity marks. Every mapped entry must carry `parity`: a non-empty object from
`equal` (the guard review judged the Lean hypotheses equal to the C++ firing
condition; exclusive, not combined with another key), `awaiting-replay` (the
guard parity of the theorems against the C++ firing condition cannot be judged
by reading: composite firing, a decision delegated to a global analysis) and/or
`gap` (a known shape mismatch or a C++ firing the theorems do not cover) to a
one-line reason. They are counted and listed, not an error; a missing, empty or
malformed mark, or `equal` beside another key, is.

Site gaps (sitegap.py). A mapped site may carry `gap`, a non-empty one-line
reason the cited theorems cover the decision only in part; it stays mapped.

Judged revision (judged.py). Every mapped entry must carry `judged_at`, the
sea-mlir commit at which its parity mark was judged (fail-closed: missing,
malformed, not a commit of the checkout, or not an ancestor of `--rev`). The
rows judged at another revision than `--rev` are listed; those for which
`git diff <judged_at> <rev>` touches a file the row cites (its text, or the
files its label occurs in; any file of the checkout, tests included) are listed
as "to recheck". The list is a report; `--strict-judged` makes a non-empty one
an error.

Readings (SeaM/Pointer/Readings.lean). A rule that consumes a premise reads
its accesses off the rewritten term: provenance (`prov`, the view base of the
selected leaf), integer offset (`int`), and the access itself (`access`: its
cells and kind). A mapped entry may carry `reading`, an object with
- `consumes`: the readings the rule's soundness rests on, with `faithful`:
  the theorems that transfer the program's premise to accesses read within
  the program's (each `prov`/`access` consumer cites a transfer theorem,
  each `int` consumer the SetWithin one, ANoWrap.of_within);
- `keeps`: reading -> theorems showing the rewrite keeps it;
- `loses` / `creates`: reading -> {control, reaches, why}: the rewrite changes
  the reading (loses) or reads a view the program's syntax does not have
  (creates); `control` is the Lean control, `reaches` whether a consumer can
  read the changed reading. A lost or created reading that reaches a consumer
  needs the `gap` parity mark;
- `none`: why the entry needs no reading (exclusive);
- `note`: a caveat.
Every theorem a reading cites must be in the entry's `theorems`. Entries of
the producing families (READING_FAMILIES) and entries whose obligation names a
program premise must carry `reading` (fail-closed).
"""
import argparse, fnmatch, json, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import judged  # noqa: E402
import sitegap  # noqa: E402
from ledger import LEAN_SPDX  # noqa: E402
ROOT = HERE.parents[1]
FILES = [f'include/sea/Expr/{n}.hh' for n in
         ('SeaMRules', 'BvRules', 'StoreMap', 'ExprRewriteRules', 'MemOps', 'InitialWords')]
FILES.append('lib/VC/OpSem.cpp')
# Counter names built at run time (SeaMRules.hh rowMemOp: "row." + op + suffix).
DYNAMIC = [('row.' + op + sfx, 'rowMemOp dynamic counter')
           for op in ('mset', 'mcopy', 'mhavoc') for sfx in ('', '-hit', '-skip')]
# Names built from a fixed prefix: (file, regex over its source, prefix, anchors
# that must occur: (file, text)). The regex's group is the suffix.
DERIVED = [
    ('include/sea/Expr/Ackermann.hh', r'\bline\("([a-z][a-z0-9-]*)"\)', 'vc.ackermann-',
     [('include/sea/Expr/Ackermann.hh', 'void report(sea::stats::Report &r, llvm::StringRef prefix,'),
      ('tools/sea-vc/sea-vc.cpp', 'ack.stats().report(r, "vc.ackermann-",')]),
    ('lib/Dialect/Sea/SeaOps.cpp', r'\bnoteFold\("([a-z][a-z0-9-]*)"', 'canon.fold.',
     [('lib/Dialect/Sea/SeaOps.cpp', 'static sea::log::Tag logFold("canon.fold",'),
      ('lib/Dialect/Sea/SeaOps.cpp', 'SEA_LOG(logFold, sea::log::Object).msg(kind)')]),
]
SOURCE = re.compile(r'\.(h|hh|cpp|td|def)$')
LABEL = re.compile(r'^[a-z][a-z0-9-]*\.[a-zA-Z0-9_.-]+$')

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--production', type=Path, default=HERE.parents[1].parent / 'sea-mlir')
p.add_argument('--rev', default='HEAD')
p.add_argument('--mapping', type=Path, default=HERE / 'theorem-map.json')
p.add_argument('--exclusions', type=Path, default=HERE / 'exclusions.json')
p.add_argument('--sites', type=Path, default=HERE / 'sites.json')
p.add_argument('--output', type=Path, default=ROOT / 'conformance/results/coverage.json')
p.add_argument('--audit-output', type=Path, default=ROOT / 'ProductionMappingAudit.lean')
p.add_argument('--strict-judged', action='store_true',
               help='fail when a row judged before --rev cites C++ that changed since')
a = p.parse_args()

errors = []
def fail(msg): errors.append(msg)

_src = {}
def git_show(path):
    if path not in _src:
        _src[path] = subprocess.check_output(
            ['git', '-C', str(a.production), 'show', f'{a.rev}:{path}'], text=True, errors='replace')
    return _src[path]

RAW = re.compile(r'(?:u8|u|U|L)?R"([^()\\ \t\n]{0,16})\(')

def strings(src):
    """Yield (line, string literal) outside comments; raw strings (help text) are skipped."""
    i, n, line = 0, len(src), 1
    while i < n:
        c = src[i]
        if c == '\n': line += 1; i += 1
        elif src.startswith('//', i):
            while i < n and src[i] != '\n': i += 1
        elif src.startswith('/*', i):
            j = src.find('*/', i + 2); j = n if j < 0 else j + 2
            line += src.count('\n', i, j); i = j
        elif c == "'":
            if i > 0 and src[i - 1].isdigit() and i + 1 < n and src[i + 1].isalnum():
                i += 1  # digit separator (1'000)
            else:  # char literal
                i += 3 if src[i + 1] != '\\' else 4
        elif c == '"':
            j = i + 1; buf = []
            while j < n and src[j] != '"':
                if src[j] == '\\': j += 1
                if j < n and src[j] == '\n': line += 1
                buf.append(src[j]); j += 1
            yield line, ''.join(buf)
            i = j + 1
        elif c.isalnum() or c == '_':
            if (m := RAW.match(src, i)) and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == '_')):
                close = ')' + m.group(1) + '"'
                j = src.find(close, m.end())
                if j < 0: sys.exit(f'unterminated raw string at line {line}')
                j += len(close); line += src.count('\n', i, j); i = j
            else:
                while i < n and (src[i].isalnum() or src[i] == '_'): i += 1
        else: i += 1

# ---- scope: every source classified exactly once
sites_doc = json.loads(a.sites.read_text())
scope, sites = sites_doc.get('files', {}), sites_doc.get('sites', {})
sources = [f for f in subprocess.check_output(
    ['git', '-C', str(a.production), 'ls-tree', '-r', '--name-only', a.rev, 'include', 'lib', 'tools'],
    text=True).split() if SOURCE.search(f)]
for k, e in scope.items():
    if e.get('scope') not in ('rules', 'sites', 'out'): fail(f'scope entry with a bad scope: {k}')
    if e.get('scope') == 'out' and not e.get('reason', '').strip(): fail(f'out-of-scope entry without reason: {k}')
classified, used = {}, set()
for f in sources:
    if f in scope: key = f
    else:
        globs = [k for k in scope if any(ch in k for ch in '*?[') and fnmatch.fnmatchcase(f, k)]
        if len(globs) != 1:
            fail(f'source {"unclassified" if not globs else "matched by several globs " + str(globs)}: {f}')
            continue
        key = globs[0]
    used.add(key); classified[f] = scope[key]['scope']
for k in scope:
    if k not in used: fail(f'scope entry matches no source: {k}')
rules_files = sorted(f for f, s in classified.items() if s == 'rules')
if rules_files != sorted(FILES): fail(f'scope `rules` files {rules_files} differ from FILES {sorted(FILES)}')

# ---- labels
rows = defaultdict(list)
for f in FILES:
    for line, s in strings(git_show(f)):
        if LABEL.match(s): rows[s].append(f'{f.split("/")[-1]}:{line}')
for name, why in DYNAMIC: rows.setdefault(name, []).append(why)
for f, rx, prefix, anchors in DERIVED:
    for af, text in anchors:
        if text not in git_show(af): fail(f'derived source {prefix}*: anchor missing in {af}: {text!r}')
    src, found = git_show(f), 0
    for m in re.finditer(rx, src):
        found += 1
        rows[prefix + m.group(1)].append(f'{f.split("/")[-1]}:{src.count(chr(10), 0, m.start()) + 1}')
    if not found: fail(f'derived source {prefix}*: no names in {f}')

mapping = json.loads(a.mapping.read_text())
excl = json.loads(a.exclusions.read_text())
def theorem_ok(t, allow_test=False):
    return isinstance(t, str) and (t.startswith('SeaM.') or (allow_test and t.startswith('SeaMTest.')))
PARITY = ('awaiting-replay', 'gap', 'equal')
MAP_KEYS = {'theorems', 'obligation', 'parity', 'judged_at', 'reading'}
READINGS = ('prov', 'int', 'access')
READING_KEYS = {'consumes', 'faithful', 'keeps', 'loses', 'creates', 'none', 'note'}
READING_FAMILIES = ('ptrindex.', 'addr.', 'add.', 'sub.', 'view.', 'ite.', 'row.', 'wide.',
                    'smap.', 'ptr.load-resolve', 'ptr.to-int-view')
PREMISE_TEXT = re.compile(r'Covered|A-SEP|A-NULL|A-NOWRAP|PremASep|PremANull|PremANoWrap')
TRANSFER = {'prov': {'SeaM.Premises.ASep.of_cellsIn', 'SeaM.Premises.ANull.of_cellsIn',
                     'SeaM.Premises.Covered.of_cellsIn', 'SeaM.Premises.ANoWrap.of_within'},
            'int': {'SeaM.Premises.ANoWrap.of_within'}}
TRANSFER['access'] = TRANSFER['prov']

def check_reading(label, e):
    r, ths = e['reading'], set(e.get('theorems') or [])
    def bad(msg): fail(f'Mapping entry with a bad reading ({msg}): {label}')
    if not isinstance(r, dict) or not r: return bad('not a non-empty object')
    if set(r) - READING_KEYS: return bad(f'unknown keys {sorted(set(r) - READING_KEYS)}')
    if 'note' in r and not (isinstance(r['note'], str) and r['note'].strip()): bad('empty note')
    if 'none' in r:
        if not (isinstance(r['none'], str) and r['none'].strip()): bad('empty none')
        if set(r) - {'none', 'note'}: bad('none with other keys')
        return
    def cited(ts, what):
        if not isinstance(ts, list) or not ts or not all(isinstance(t, str) for t in ts):
            return bad(f'{what}: not a non-empty list of names')
        for t in ts:
            if t not in ths: bad(f'{what} cites {t}, not in theorems')
    if 'consumes' in r or 'faithful' in r:
        c = r.get('consumes')
        if not isinstance(c, list) or not c or set(c) - set(READINGS): bad('consumes')
        else:
            cited(r.get('faithful'), 'faithful')
            for k in c:
                if not TRANSFER[k] & set(r.get('faithful') or []):
                    bad(f'{k} consumer cites none of {sorted(TRANSFER[k])}')
    if 'keeps' in r:
        if not isinstance(r['keeps'], dict) or not r['keeps'] or set(r['keeps']) - set(READINGS):
            bad('keeps')
        else:
            for k, ts in r['keeps'].items(): cited(ts, f'keeps.{k}')
    for kind in ('loses', 'creates'):
        if kind not in r: continue
        if not isinstance(r[kind], dict) or not r[kind] or set(r[kind]) - set(READINGS):
            bad(kind); continue
        for k, x in r[kind].items():
            if not isinstance(x, dict) or set(x) - {'control', 'reaches', 'why'} or \
                    not isinstance(x.get('reaches'), bool) or \
                    not (isinstance(x.get('why'), str) and x['why'].strip()):
                bad(f'{kind}.{k}: needs reaches (bool) and why'); continue
            if 'control' in x: cited([x['control']], f'{kind}.{k}.control')
            elif x['reaches']: bad(f'{kind}.{k} reaches a consumer without a control')
            if x['reaches'] and 'gap' not in e.get('parity', {}):
                bad(f'{kind}.{k} reaches a consumer without a gap parity mark')
    if not set(r) & {'consumes', 'keeps', 'loses', 'creates'}: bad('no classification')
for label, e in mapping.items():
    if not isinstance(e, dict): fail('Mapping entry is not an object: ' + label); continue
    if not e.get('theorems') or not all(theorem_ok(t) for t in e['theorems']):
        fail('Invalid theorem list: ' + label)
    if set(e) - MAP_KEYS: fail(f'Mapping entry with unknown keys {sorted(set(e) - MAP_KEYS)}: {label}')
    if 'obligation' in e and not (isinstance(e['obligation'], str) and e['obligation'].strip()):
        fail('Mapping entry with an empty obligation: ' + label)
    if 'parity' not in e:
        fail('Mapping entry without a parity mark: ' + label)
    else:
        par = e['parity']
        if not isinstance(par, dict) or not par or set(par) - set(PARITY) or not all(
                isinstance(v, str) and v.strip() for v in par.values()):
            fail(f'Mapping entry with a bad parity (a non-empty object from {PARITY} to reasons): {label}')
        elif 'equal' in par and len(par) > 1:
            fail('Mapping entry with equal beside another parity key: ' + label)
    if 'reading' in e: check_reading(label, e)
    elif label.startswith(READING_FAMILIES) or PREMISE_TEXT.search(e.get('obligation') or ''):
        fail('Mapping entry without a reading (producing family or premise obligation): ' + label)
for m in judged.check_field(mapping): fail(m)
judged_git = judged.Git(a.production)
judged_errs, judged_before, judged_again = judged.recheck(
    judged_git, a.rev, mapping, rows, judged_git.files(a.rev))
for m in judged_errs: fail(m)
EXCL_CLASSES = ('known-gap',)
for label, why in excl.items():
    if isinstance(why, dict):
        if set(why) != {'class', 'reason', 'gap'} or why['class'] not in EXCL_CLASSES:
            fail(f'Exclusion object must be {{"class": "known-gap", "reason", "gap"}}: {label}')
            continue
        if label.endswith('*'): fail('Known-gap exclusion as a prefix pattern: ' + label)
        if not (isinstance(why['gap'], str) and why['gap'].strip()):
            fail('Known-gap exclusion without the gap it names: ' + label)
        why = why['reason']
    if not (isinstance(why, str) and why.strip()): fail('Exclusion without reason: ' + label)
    if label in mapping: fail('Label both mapped and excluded: ' + label)

def excluded(n):
    if n in excl:
        why = excl[n]
        return ({k: why.get(k, '') for k in ('reason', 'gap', 'class')}
                if isinstance(why, dict) else {'reason': why})
    for k, why in excl.items():  # entries ending in '*' are prefix patterns
        if k.endswith('*') and n.startswith(k[:-1]): return {'reason': why}
    return None

out = []
for n, where in sorted(rows.items()):
    if n in mapping: st, extra = 'mapped', mapping[n]
    elif (why := excluded(n)): st, extra = 'excluded', why
    else: st, extra = 'unmapped', {}
    out.append(dict(label=n, sites=where, status=st, **extra))
stale = sorted(set(mapping) - set(rows))
counts = Counter(r['status'] for r in out); counts['stale'] = len(stale)
for k in excl:
    if not (k.endswith('*') and any(n.startswith(k[:-1]) for n in rows)) and k not in rows:
        fail(f'exclusion matches no label: {k}')

# ---- sites
site_out = []
files_with_sites = set()
for key, e in sorted(sites.items()):
    path = key.split('::', 1)[0]
    if '::' not in key or not key.split('::', 1)[1]: fail(f'site key is not <path>::<name>: {key}'); continue
    if classified.get(path) not in ('sites', 'rules'): fail(f'site in a file not scoped `sites`/`rules`: {key}'); continue
    files_with_sites.add(path)
    if not e.get('decides', '').strip() or not e.get('anchor'): fail(f'site without decides/anchor: {key}'); continue
    src = git_show(path)
    if e['anchor'] not in src: fail(f'site anchor missing (code moved or changed): {key}: {e["anchor"]!r}'); continue
    line = src.count('\n', 0, src.index(e['anchor'])) + 1
    ths = e.get('theorems', [])
    if not isinstance(ths, list) or not all(theorem_ok(t, allow_test=True) for t in ths):
        fail(f'site with an invalid theorem list: {key}')
    if 'excluded' in e and (ths or 'refuted' in e): fail(f'site both excluded and mapped/refuted: {key}')
    if 'excluded' in e and not e['excluded'].strip(): fail(f'site exclusion without reason: {key}')
    if 'refuted' in e:
        if not e['refuted'].strip(): fail(f'site refutation without text: {key}')
        st = 'refuted'
    elif 'excluded' in e: st = 'excluded'
    elif ths:
        if not any(t.startswith('SeaM.') for t in ths): fail(f'mapped site cites only tests: {key}')
        st = 'mapped'
    else: st = 'unmapped'
    gap_err = sitegap.check(key, e, st == 'mapped')
    if gap_err: fail(gap_err)
    site_out.append(dict(site=key, at=f'{path}:{line}', status=st,
                         **{k: v for k, v in e.items() if k != 'anchor'}))
for f, s in classified.items():
    if s == 'sites' and f not in files_with_sites: fail(f'file scoped `sites` has no site: {f}')
site_counts = Counter(r['status'] for r in site_out)

if errors:
    print('inventory: FAIL (fail-closed checks)', file=sys.stderr)
    for m in errors: print('  ' + m, file=sys.stderr)
    sys.exit(1)

rev = subprocess.check_output(['git', '-C', str(a.production), 'rev-parse', a.rev], text=True).strip()
a.output.parent.mkdir(parents=True, exist_ok=True)
a.output.write_text(json.dumps(dict(
    production=str(a.production), revision=rev, files=FILES,
    derived=[dict(file=f, prefix=pfx) for f, _, pfx, _ in DERIVED],
    scope=dict(Counter(classified.values())),
    counts=dict(counts), stale=stale, labels=out,
    judged_before=[dict(label=l, judged_at=j) for l, j in judged_before],
    to_recheck=[dict(label=l, judged_at=j, changed=c, unknown=u) for l, j, c, u in judged_again],
    site_counts=dict(site_counts), sites=site_out), indent=2) + '\n')

print(f'sea-mlir {rev[:12]}: {len(sources)} sources: '
      + '  '.join(f'{k} {v}' for k, v in sorted(Counter(classified.values()).items())))
known_gap_n = sum(1 for r in out if r.get('class') == 'known-gap')
print(f'labels {len(out)}: ' + 'mapped %d  unmapped %d  excluded %d  known gap %d  stale %d'
      % (counts['mapped'], counts['unmapped'], counts['excluded'] - known_gap_n, known_gap_n,
         counts['stale']))
print(f'sites {len(site_out)}: ' + 'mapped %d  refuted %d  unmapped %d  excluded %d'
      % tuple(site_counts[k] for k in ('mapped', 'refuted', 'unmapped', 'excluded'))
      + '  (mapped, with gap %d)' % sum(1 for r in site_out if r['status'] == 'mapped' and 'gap' in r))
for kind in PARITY:
    marked = sorted(r['label'] for r in out if r['status'] == 'mapped' and kind in r.get('parity', {}))
    print(f'parity {kind} {len(marked)}' + (': ' + ' '.join(marked) if marked else ''))
rd = [r for r in out if r['status'] == 'mapped' and 'reading' in r]
print('readings %d: consumers %d  producers %d  none %d' % (
    len(rd), sum('consumes' in r['reading'] for r in rd),
    sum(bool(set(r['reading']) & {'keeps', 'loses', 'creates'}) for r in rd),
    sum('none' in r['reading'] for r in rd)))
for kind in ('loses', 'creates'):
    hit = sorted(f"{r['label']}({','.join(k for k, x in r['reading'][kind].items() if x['reaches'])})"
                 for r in rd if any(x['reaches'] for x in r['reading'].get(kind, {}).values()))
    print(f'reading {kind}, reaching a consumer {len(hit)}' + (': ' + ' '.join(hit) if hit else ''))
by_rev = defaultdict(list)
for l, j in judged_before: by_rev[j].append(l)
print(f'judged before {rev[:12]} {len(judged_before)}'
      + ''.join(f'\n  at {j} ({len(ls)}): ' + ' '.join(ls) for j, ls in sorted(by_rev.items())))
print(f'to recheck (cited C++ changed since judged_at) {len(judged_again)}'
      + ''.join(f'\n  {l} ({j}): ' + ' '.join(c + [f'{n} (cited, no such source at the rev)' for n in u])
                for l, j, c, u in judged_again))
fam = defaultdict(list)
for r in out:
    if r['status'] == 'unmapped': fam[r['label'].split('.')[0]].append(r['label'])
if fam: print('\nUNMAPPED labels by family:')
for f in sorted(fam): print(f'  {f} ({len(fam[f])}): ' + ' '.join(x[len(f) + 1:] for x in fam[f]))
if stale: print('\nSTALE (mapped, absent in C++):\n  ' + '\n  '.join(stale))
by_file = defaultdict(list)
for r in site_out:
    if r['status'] in ('unmapped', 'refuted'): by_file[r['site'].split('::')[0]].append(r)
if by_file: print('\nUNMAPPED / REFUTED sites by file:')
for f in sorted(by_file):
    print(f'  {f}')
    for r in by_file[f]:
        print(f'    {r["site"].split("::", 1)[1]}{" [refuted]" if r["status"] == "refuted" else ""}: {r["decides"]}')

# Compiles only if every mapped theorem exists; checks axioms, not semantics.
names = sorted({t for r in out if r['status'] == 'mapped' for t in r['theorems']} |
               {t for l in stale for t in mapping[l]['theorems']} |
               {t for r in site_out for t in r.get('theorems', [])})
a.audit_output.write_text(
    LEAN_SPDX + 'import SeaM\nimport SeaMTest\nimport SeaM.Core.AnnotatedRules\nimport SeaM.StoreMap.RecursivePasses\n\n'
    '-- Generated by validation/closure/inventory.py from the explicit theorem map and sites.json.\n'
    + ''.join('#print axioms ' + t + '\n' for t in names))
print('\nTheorem references:', len(names))
if a.strict_judged and judged_again:
    print(f'inventory: FAIL (--strict-judged: {len(judged_again)} rows to recheck)', file=sys.stderr)
    sys.exit(1)
