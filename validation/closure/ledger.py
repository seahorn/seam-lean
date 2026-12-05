#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Trust ledger: why each part of the soundness claim should be believed.

Reads the checked-in data (no sea-mlir checkout needed):
  audit/manual.json, audit/conformance.json, audit/surface/*.txt,
  audit/manual.accepted, conformance/coverage.json,
  validation/closure/theorem-map.json,
  exclusions.json, sites.json, assumptions.json, and the Lean sources (for
  declaration links). Writes the Verso chapter docs/verso/Audit/TrustLedger.lean;
  scripts/build_verso_sources.py includes the same text in the manual.

Each row lands in exactly one class:
  mapped label -> gap (a `gap` mark; it wins over awaiting-replay),
                  awaiting-replay, or parity-equal (an `equal` mark);
  site         -> refuted, excluded, mapped (theorems; a `gap` field marks one
                  mapped with a gap), obligation (an obligation, no theorem) or
                  unmapped;
  excluded label -> excluded (a reason string: the name rewrites nothing) or
                  known gap (an object {"class": "known-gap", "reason", "gap"}:
                  a rewrite with no Lean model; `gap` names the missing model);
  plus out-of-scope files and named trust assumptions.
Fail-closed: a mapped entry with no parity mark, an empty one, `equal` beside another key, no
`judged_at` revision, a malformed entry, an unknown parity or reading key, a created or
lost reading that reaches a consumer without a gap, an assumption whose Lean
declaration or carrier is missing, a residual obligation (one that says
`remaining` or `external`, any case, or a site with an obligation and no
theorem) that carries no assumption, a mapped site that cites only SeaMTest
theorems, a label whose reading consumes or creates `prov`, or whose gap
starts with PROVENANCE, or that is listed in PROVENANCE_NAMED (ite.same), and
does not carry the `view-provenance` assumption, a
`ptr.load-resolve*` label that does not carry each load-gain assumption
(`ptr-meta-intact`, `ptr-int-copy-inb`), or a cited declaration the sources
do not declare is an error
(exit 1).

Usage: ledger.py [--check]   (--check: fail if the checked-in chapter is stale)
"""
import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import sitegap  # noqa: E402
ROOT = HERE.parents[1]
OUT = ROOT / 'docs/verso/Audit/TrustLedger.lean'
# The SPDX header of every generated Lean file (the Verso chapters,
# ProductionMappingAudit.lean); built from parts so that REUSE tools do not
# read it as the tags of this file.
LEAN_SPDX = ('-- SPDX-' 'FileCopyrightText: 2026 The seam-lean Authors\n'
             '-- SPDX-' 'License-Identifier: Apache-2.0 WITH LLVM-exception\n\n')
PARITY = ('awaiting-replay', 'gap', 'equal')
READINGS = ('prov', 'int', 'access')
READING_KEYS = {'consumes', 'faithful', 'keeps', 'loses', 'creates', 'none', 'note'}
MAP_KEYS = {'theorems', 'obligation', 'parity', 'judged_at', 'reading'}
REV = re.compile(r'^[0-9a-f]{7,40}$')
ASSUMPTION_KEYS = {'assumes', 'breaks', 'lean', 'match'}
PROVENANCE = 'view-provenance'  # the assumption every provenance consumer and producer carries
# view-provenance holds for a pointer rebuilt from loaded bytes (ptr.load-resolve) only when the loaded
# pointer's metadata is the stored pointer's: the check-inb job names these in under=, and every
# load-resolve row must carry both (the exception to view-provenance, stated by name).
LOAD_GAIN = ('ptr-meta-intact', 'ptr-int-copy-inb')
LOAD_GAIN_PREFIX = 'ptr.load-resolve'
# rows that carry view-provenance by name although their reading neither consumes nor creates prov:
# ite.same keeps prov by provAt_canon, which is the object a decision reads only under view-provenance
PROVENANCE_NAMED = ('ite.same',)
RESIDUAL = re.compile(r'\bremaining\b|\bexternal\b', re.I)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+([A-Za-z0-9_.'!?]+)")
CTOR = re.compile(r"^\s*\|\s*([A-Za-z0-9_']+)")


class LedgerError(Exception):
    pass


def load(path):
    return json.loads((ROOT / path).read_text())


# ---- Lean declarations: full name -> (file, line), for links and existence checks

def declaration_index():
    index = {}
    for top in ('SeaM', 'SeaMTest'):
        for file in sorted((ROOT / top).rglob('*.lean')):
            spaces, inductive = [], None
            for line_no, line in enumerate(file.read_text().splitlines(), 1):
                if m := re.match(r'^namespace\s+(\S+)', line):
                    spaces.append(m[1]); inductive = None; continue
                if (m := re.match(r'^end\s+(\S+)\s*$', line)) and spaces and spaces[-1] == m[1]:
                    spaces.pop(); inductive = None; continue
                if m := DECL.match(line):
                    name = m[2]
                    full = name[len('_root_.'):] if name.startswith('_root_.') else '.'.join(spaces + [name])
                    index.setdefault(full, (file.relative_to(ROOT).as_posix(), line_no))
                    inductive = full if m[1] in ('inductive', 'structure', 'class') else None
                elif inductive and (m := CTOR.match(line)):
                    index.setdefault(f'{inductive}.{m[1]}', (file.relative_to(ROOT).as_posix(), line_no))
                elif line and not line[0].isspace() and not line.startswith(('--', '|')):
                    inductive = None
    return index


def bundled_files():
    """Lean files that scripts/build_verso.py bundles as source pages."""
    seen, pending = set(), ['SeaM', 'SeaMTest.Pointer.ConcatWitness']
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        source = ROOT / (module.replace('.', '/') + '.lean')
        for imports in re.findall(r'^import (.+)$', source.read_text(), re.M):
            pending.extend(n for n in imports.split()
                           if n == 'SeaM' or n.startswith(('SeaM.', 'SeaMTest.')))
    return {m.replace('.', '/') + '.lean' for m in seen}


# ---- Verso text

SPECIAL = set('\\*_[]{}`')


def esc(text):
    """Plain text for a Verso paragraph or table cell; `code` spans stay code."""
    if not isinstance(text, str):
        raise LedgerError(f'expected text, got {text!r}')
    text = ' '.join(text.split())
    parts = text.split('`')
    if len(parts) % 2 == 0:  # unbalanced backtick: escape everything
        parts = [text]
    out = []
    for i, part in enumerate(parts):
        if i % 2:
            out.append('`' + part + '`' if part else '')
        else:
            out.append(''.join('\\' + c if c in SPECIAL else c for c in part))
    s = ''.join(out)
    if s and not (s[0].isalnum() or s[0] in '`(\\"\''):
        s = '\\' + s
    return s


def plural(k, noun, cap=False):
    if k == 1:
        return ('One' if cap else 'one') + f' {noun}'
    return ('These ' if cap else '') + f'{k} {noun}s'


def code(name):
    return '`' + name + '`'


def table(header, rows):
    if not rows:
        return '(none)\n'
    lines = [':::table +header', '*'] + [f'  * {h}' for h in header]
    for row in rows:
        if len(row) != len(header):
            raise LedgerError(f'table row width: {row}')
        lines.append('*')
        lines.extend(f'  * {cell if cell else "(none)"}' for cell in row)
    lines.append(':::')
    return '\n'.join(lines) + '\n'


class Linker:
    def __init__(self):
        self.index = declaration_index()
        self.bundled = bundled_files()
        self.unresolved = set()

    def exists(self, name):
        return name in self.index

    def link(self, name, label=None):
        label = label or (name[len('SeaM.'):] if name.startswith('SeaM.') else name)
        where = self.index.get(name)
        if where is None:
            self.unresolved.add(name)
            return code(label)
        file, line = where
        if file not in self.bundled:
            return code(label)  # test controls are not bundled with the manual
        return f'[{code(label)}](source/{file}.html#L{line})'

    def links(self, names, limit=3):
        shown = ', '.join(self.link(n) for n in names[:limit])
        return shown + (f' and {len(names) - limit} more' if len(names) > limit else '')


# ---- data checks and classification

def check_map(mapping):
    for label, e in mapping.items():
        def bad(msg):
            raise LedgerError(f'theorem-map.json {label}: {msg}')
        if not isinstance(e, dict):
            bad('not an object')
        if set(e) - MAP_KEYS:
            bad(f'unknown keys {sorted(set(e) - MAP_KEYS)}')
        if not e.get('theorems') or not all(isinstance(t, str) and t.startswith(('SeaM.', 'SeaMTest.'))
                                            for t in e['theorems']):
            bad('bad theorem list')
        if 'obligation' in e and not (isinstance(e['obligation'], str) and e['obligation'].strip()):
            bad('empty obligation')
        if 'parity' not in e:
            bad('no parity mark')
        p = e['parity']
        if not isinstance(p, dict) or not p or set(p) - set(PARITY) or \
                not all(isinstance(v, str) and v.strip() for v in p.values()):
            bad('bad parity mark')
        if 'equal' in p and len(p) > 1:
            bad('equal beside another parity key')
        if not (isinstance(e.get('judged_at'), str) and REV.match(e['judged_at'])):
            bad('no judged_at (the sea-mlir commit the parity mark was judged at)')
        if 'reading' in e:
            r = e['reading']
            if not isinstance(r, dict) or not r or set(r) - READING_KEYS:
                bad('bad reading')
            for kind in ('loses', 'creates'):
                for k, x in r.get(kind, {}).items():
                    if k not in READINGS or not isinstance(x, dict) or not isinstance(x.get('reaches'), bool):
                        bad(f'bad reading {kind}.{k}')
                    if x['reaches'] and 'gap' not in e.get('parity', {}):
                        bad(f'reading {kind}.{k} reaches a consumer without a gap mark')


def provenance_rows(mapping):
    """Labels whose reading consumes or creates `prov`, or whose gap is a
    PROVENANCE one: each must carry the PROVENANCE assumption (the object a
    decision reads off a pointer term is the pointer's run-time object, the
    one check-inb checks)."""
    return sorted(l for l, e in mapping.items()
                  if 'prov' in (e.get('reading') or {}).get('consumes', [])
                  or 'prov' in (e.get('reading') or {}).get('creates', {})
                  or str(e.get('parity', {}).get('gap', '')).startswith('PROVENANCE'))


def load_gain_rows(mapping):
    """Labels of ptr.load-resolve and its variants: the resolved pointer gains the stored pointer's
    provenance, which is the loaded pointer's run-time object only under the LOAD_GAIN assumptions."""
    return sorted(l for l in mapping if l.startswith(LOAD_GAIN_PREFIX))


def conformance_firings(mapping, excl):
    """Label -> total firings over the committed conformance evidence (mapped labels only)."""
    summary = load('conformance/pointer/evidence/summary.json')
    total = Counter()
    for run in summary['reports']:
        for label, n in run.get('rule_firings_observed', {}).items():
            if not isinstance(n, int) or n < 0:
                raise LedgerError(f'conformance summary: bad firing count for {label}')
            total[label] += n
    for label in sorted(total):
        if label not in mapping and label not in excl:
            raise LedgerError(f'conformance summary: fired label {label} is neither mapped nor excluded')
    return {l: total[l] for l in mapping}


def exclusion_classes(excl, mapping):
    """Split exclusions.json into (plain, known_gap). A plain entry is a reason string: the name
    rewrites nothing. A known-gap entry is {"class": "known-gap", "reason", "gap"}: a rewrite with
    no Lean model, whose `gap` names the missing model. Fails closed on any other shape, an empty
    reason or gap, a known-gap prefix pattern (`*`), or a label that is also mapped."""
    plain, known_gap = {}, {}
    for label, why in excl.items():
        if isinstance(why, dict):
            if set(why) != {'class', 'reason', 'gap'} or why['class'] != 'known-gap':
                raise LedgerError(f'exclusions.json {label}: an object must be '
                                  '{"class": "known-gap", "reason", "gap"}')
            if not (isinstance(why['gap'], str) and why['gap'].strip()):
                raise LedgerError(f'exclusions.json {label}: a known-gap entry must name its gap')
            if label.endswith('*'):
                raise LedgerError(f'exclusions.json {label}: a known-gap entry is not a prefix pattern')
            text = why['reason']
        else:
            text = why
        if not (isinstance(text, str) and text.strip()):
            raise LedgerError(f'exclusions.json {label}: no reason')
        if label in mapping:
            raise LedgerError(f'exclusions.json {label}: also mapped')
        (known_gap if isinstance(why, dict) else plain)[label] = why
    return plain, known_gap


def parity_class(e):
    marks = e.get('parity', {})
    if 'gap' in marks:
        return 'gap'
    if 'awaiting-replay' in marks:
        return 'awaiting-replay'
    return 'parity-equal'  # check_map guarantees an exclusive `equal` mark


def _site_class(key, e):
    if not isinstance(e, dict) or '::' not in key or not str(e.get('decides', '')).strip():
        raise LedgerError(f'sites.json site malformed: {key}')
    ths = e.get('theorems', [])
    if not isinstance(ths, list):
        raise LedgerError(f'sites.json site theorems not a list: {key}')
    if 'excluded' in e and (ths or 'refuted' in e):
        raise LedgerError(f'sites.json site both excluded and mapped/refuted: {key}')
    for field in ('refuted', 'excluded', 'obligation'):
        if field in e and not (isinstance(e[field], str) and e[field].strip()):
            raise LedgerError(f'sites.json site with an empty {field}: {key}')
    if 'refuted' in e:
        return 'refuted'
    if 'excluded' in e:
        return 'excluded'
    if ths:
        if not any(isinstance(t, str) and t.startswith('SeaM.') for t in ths):
            raise LedgerError(f'sites.json mapped site cites only tests: {key}')
        return 'mapped'
    if 'obligation' in e:
        return 'obligation'
    return 'unmapped'


def site_class(key, e):
    cls = _site_class(key, e)
    err = sitegap.check(key, e, cls == 'mapped')
    if err:
        raise LedgerError('sites.json ' + err)
    return cls


def reading_summary(r):
    if not r:
        return ''
    if 'none' in r:
        return 'none'
    parts = []
    if 'consumes' in r:
        parts.append('consumes ' + ', '.join(r['consumes']))
    if 'keeps' in r:
        parts.append('keeps ' + ', '.join(sorted(r['keeps'])))
    for kind in ('loses', 'creates'):
        for k, x in sorted(r.get(kind, {}).items()):
            parts.append(f'{kind} {k}' + (' (reaches a consumer)' if x['reaches'] else ''))
    return '; '.join(parts)


def surface_header(path):
    text = (ROOT / path).read_text().splitlines()[:3]
    roots = re.match(r'^-- roots: (\d+) entries', text[1])
    consts = re.match(r'^-- constants: (\d+) \(def (\d+), theorem (\d+), inductive (\d+), ctor (\d+), opaque (\d+)\)',
                      text[2])
    if not roots or not consts:
        raise LedgerError(f'unexpected surface header: {path}')
    tests = re.search(r'(\d+) distinct roots declared in SeaMTest', text[1])
    return dict(roots=int(roots[1]), constants=int(consts[1]), defs=int(consts[2]),
                theorems=int(consts[3]), inductives=int(consts[4]), ctors=int(consts[5]),
                tests=int(tests[1]) if tests else 0)


def manual_acceptance():
    """(status, hash) from audit/manual.accepted: a `status: provisional|reviewed`
    line, then the `sha256sum` line of audit/surface/manual.txt."""
    lines = (ROOT / 'audit/manual.accepted').read_text().splitlines()
    m = re.match(r'^status: (provisional|reviewed)$', lines[0]) if lines else None
    if not m or len(lines) < 2 or not re.match(r'^[0-9a-f]{64}\s', lines[1]):
        raise LedgerError('audit/manual.accepted: expected `status: provisional|reviewed` and a sha256sum line')
    return m[1], lines[1].split()[0]


def acceptance_text(status, signed):
    """How the current manual surface stands against audit/manual.accepted."""
    what = ('a provisional baseline of the surface, which the owner has not reviewed'
            if status == 'provisional' else 'the surface as the owner last reviewed it')
    if not signed:
        return f'`audit/manual.accepted` records {what}; the current surface does not match it.'
    if status == 'provisional':
        return (f'`audit/manual.accepted` records {what}; the current surface matches it, which '
                'shows only that the surface is unchanged since that baseline.')
    return f'`audit/manual.accepted` records {what}, and the current surface matches it.'


def root_names(doc):
    for g in doc['groups']:
        for r in g['roots']:
            yield g, (r if isinstance(r, str) else r['name'])


# ---- the chapter

def chapter():
    L = Linker()
    mapping = load('validation/closure/theorem-map.json')
    excl = load('validation/closure/exclusions.json')
    sites_doc = load('validation/closure/sites.json')
    assumptions = load('validation/closure/assumptions.json')['assumptions']
    manual, conformance = load('audit/manual.json'), load('audit/conformance.json')
    # The one machine-readable record of the sea-mlir pin; the chapter cites its short form.
    pin = load('conformance/pin.json').get('exporter_commit')
    if not (isinstance(pin, str) and re.fullmatch(r'[0-9a-f]{40}', pin)):
        raise LedgerError('conformance/pin.json: exporter_commit is not a full sea-mlir commit hash')
    pin = pin[:7]

    check_map(mapping)
    cited = {t for e in mapping.values() for t in e['theorems']}
    cited |= {t for e in sites_doc['sites'].values() for t in e.get('theorems', []) if isinstance(t, str)}
    L.unresolved |= {t for t in cited if not L.exists(t)}
    plain_excl, known_gap = exclusion_classes(excl, mapping)
    scope = sites_doc['files']
    for key, e in scope.items():
        if e.get('scope') not in ('rules', 'sites', 'out'):
            raise LedgerError(f'sites.json file {key}: bad scope')
        if e['scope'] == 'out' and not str(e.get('reason', '')).strip():
            raise LedgerError(f'sites.json file {key}: out without reason')

    fired = conformance_firings(mapping, excl)
    fired_labels = sum(1 for n in fired.values() if n)
    fired_total = sum(fired.values())

    def fcell(label):
        return str(fired[label]) if fired[label] else '\u2014'

    labels = defaultdict(list)  # parity_class gives each label exactly one class
    for label in sorted(mapping):
        labels[parity_class(mapping[label])].append(label)
    sites = defaultdict(list)
    for key in sorted(sites_doc['sites']):
        sites[site_class(key, sites_doc['sites'][key])].append(key)

    # Named assumptions and their carriers.
    texts = {('label', k): e.get('obligation', '') for k, e in mapping.items()}
    texts.update({('site', k): e.get('obligation', '') for k, e in sites_doc['sites'].items()})
    carriers = {}
    for name, a in assumptions.items():
        for field in ('assumes', 'breaks'):
            if not (isinstance(a.get(field), str) and a[field].strip()):
                raise LedgerError(f'assumptions.json {name}: no {field}')
        if set(a) - ASSUMPTION_KEYS:
            raise LedgerError(f'assumptions.json {name}: unknown keys {sorted(set(a) - ASSUMPTION_KEYS)}')
        for field in ('lean', 'match'):
            v = a.get(field)
            if not isinstance(v, list) or not v or not all(isinstance(x, str) and x.strip() for x in v):
                raise LedgerError(f'assumptions.json {name}: {field} must be a non-empty list of non-empty strings')
        for decl in a['lean']:
            if not decl.startswith('SeaM.') or not L.exists(decl):
                raise LedgerError(f'assumptions.json {name}: Lean declaration not found: {decl}')
        carriers[name] = sorted(k for k, t in texts.items() if any(m in t for m in a['match']))
        if not carriers[name]:
            raise LedgerError(f'assumptions.json {name}: no label or site carries it')
    carried = {k for ks in carriers.values() for k in ks}
    if PROVENANCE not in assumptions:
        raise LedgerError(f'assumptions.json: no {PROVENANCE} assumption')
    for label in provenance_rows(mapping) + [l for l in PROVENANCE_NAMED if l in mapping]:
        if ('label', label) not in carriers[PROVENANCE]:
            raise LedgerError(f'theorem-map.json {label}: consumes or creates a provenance reading, '
                              f'or has a PROVENANCE gap, without carrying {PROVENANCE}')
    for name in LOAD_GAIN:
        if name not in assumptions:
            raise LedgerError(f'assumptions.json: no {name} assumption')
    for label in load_gain_rows(mapping):
        for name in LOAD_GAIN:
            if ('label', label) not in carriers[name]:
                raise LedgerError(f'theorem-map.json {label}: a load-resolve row without carrying {name}')
    assumes_of = defaultdict(list)
    for name, ks in carriers.items():
        for k in ks:
            assumes_of[k].append(name)
    residual = sorted(k for k, t in texts.items() if RESIDUAL.search(t))
    residual += [('site', k) for k in sites['obligation']]
    for k in residual:
        if k not in carried:
            raise LedgerError(f'residual obligation carries no assumption: {k[0]} {k[1]}')

    rules = surface_header('audit/surface/rules.txt')
    man = surface_header('audit/surface/manual.txt')
    conf = surface_header('audit/surface/conformance.txt')
    status, accepted = manual_acceptance()
    signed = hashlib.sha256((ROOT / 'audit/surface/manual.txt').read_bytes()).hexdigest() == accepted
    out_files = sorted(k for k, e in scope.items() if e['scope'] == 'out')
    coverage = load('conformance/coverage.json')
    lanes = coverage['awaiting_evidence']
    awaiting_ctors = sum(len(spec['constructors']) for spec in lanes.values())
    awaiting_roots = [r for r, c in coverage['roots'].items() if 'awaiting' in c]
    lanes_text = '; '.join(
        f'{l} {len(spec["constructors"])} + {sum(c.get("lane") == l for c in coverage["roots"].values())}'
        for l, spec in lanes.items())
    readings = Counter()
    for e in mapping.values():
        r = e.get('reading')
        if not r:
            readings['no reading'] += 1
        elif 'none' in r:
            readings['none'] += 1
        else:
            if 'consumes' in r: readings['consumer'] += 1
            if set(r) & {'keeps', 'loses', 'creates'}: readings['producer'] += 1
            if any(x['reaches'] for kind in ('loses', 'creates') for x in r.get(kind, {}).values()):
                readings['reaches'] += 1

    counts = dict(
        kernel=rules['constants'], read=man['constants'], conformance=conf['constants'],
        conformance_covered=conf['ctors'] - awaiting_ctors, awaiting_conformance=awaiting_ctors,
        parity_equal=len(labels['parity-equal']), awaiting=len(labels['awaiting-replay']),
        gap=len(labels['gap']), assumptions=len(assumptions), excluded_labels=len(plain_excl), known_gap_labels=len(known_gap),
        site_mapped=len(sites['mapped']),
        site_mapped_gap=sum(1 for k in sites['mapped'] if sitegap.has(sites_doc['sites'][k])),
        site_obligation=len(sites['obligation']),
        site_unmapped=len(sites['unmapped']), site_refuted=len(sites['refuted']),
        site_excluded=len(sites['excluded']), out_files=len(out_files))
    both = [l for l in labels['gap'] if 'awaiting-replay' in mapping[l]['parity']]
    equal_at_pin = sum(mapping[l]['judged_at'][:7] == pin[:7] for l in labels['parity-equal'])
    distinct = len({t for e in mapping.values() for t in e['theorems']})

    def thm_cell(names):
        return L.links(names)

    def link_label(label):
        return f'{L.link(mapping[label]["theorems"][0], label)}'

    def tag(kind, key):
        names = assumes_of.get((kind, key))
        return f' (assumes {", ".join(code(n) for n in names)})' if names else ''

    def site_name(key):
        return code(key)

    def site_cell(key):
        return site_name(key) + tag('site', key)

    def carrier_name(k):
        return code(k[1]) if k[0] == 'label' else site_name(k[1])

    s = []
    w = s.append
    w(LEAN_SPDX)
    w('-- Generated by validation/closure/ledger.py from the audit and closure data; do not edit.\n'
      '-- Regenerate with `just ledger`.\n'
      'import VersoManual\n\nopen Verso.Genre Manual\n\n'
      '#doc (Manual) "Trust ledger" =>\n\n')
    w(f'''The soundness claim is the commuting diagram of the Soundness chapter: rewrite
a term, lower both sides, and the compiled terms mean the same under
`Target.eval` whenever the rule premises hold. A reader who wants to trust that
claim, and its use by the C++ implementation at sea-mlir {pin}, need not read
every proof or rule. This ledger says, for each part of the claim, why it
should be believed and which mechanism stands behind it.

Each label, site and constant belongs to exactly one class; a named trust
assumption cuts across them and is listed with the rows that carry it. The
summary below gives the class, its size, the mechanism that backs it, and
what would have to go wrong for the trust to fail. One section per class then lists its rows. The Implementation
chapter explains the evidence itself; this chapter only sorts the claim by the
kind of evidence each part has.

`validation/closure/ledger.py` generates this chapter from the checked-in
data: the audit roots and surfaces in `audit/`, and the theorem map, sites,
exclusions and named assumptions in `validation/closure/`. It fails when a
row is malformed or lands in no class. `just coverage` checks the same data
against the C++ source at the pin; it fails on a source file that no entry
classifies and lists rewrite labels that no entry maps.

# Summary

''')
    w(table(['Class', 'Count', 'Mechanism', 'What would break trust'], [
        ['kernel', f'every proof, and the {rules["constants"]} rules-tier constants ({rules["theorems"]} theorems)',
         'Lean kernel; `just axioms` admits only `propext`, `Classical.choice`, `Quot.sound`',
         'a kernel bug; the axiom gate rejects any other axiom, `sorry` included'],
        ['read', f'{man["constants"]} constants from {man["roots"]} roots',
         'a person reads them; `audit/manual.accepted` records the accepted surface, status '
         f'{status}' + (' (not yet reviewed)' if status == 'provisional' else ''),
         'a statement or definition that says something other than what the reader believes'],
        ['conformance', f'{conf["constants"]} constants from {conf["roots"]} roots; '
         f'{counts["conformance_covered"]} of {conf["ctors"]} constructors covered',
         'executable tests compare Lean evaluation with C++ executions at pinned revisions; '
         '`just conformance-coverage` checks which constructors a case or its Lean translations reach; '
         'the committed evidence records constructors per compared root; memory-sorted roots are '
         'not compared (see "What to read")',
         'a covered case the comparison misjudges, or a C++ change after the pin'],
        ['awaiting conformance', f'{awaiting_ctors} constructors and {len(awaiting_roots)} definition roots, '
         f'a status within the conformance constants above; by lane (constructors + roots): {lanes_text}',
         'none yet: unaudited until the owner has designed tests for them and agreed they are adequate '
         '(`conformance/coverage.json`)',
         'any wrong meaning; nothing here would notice'],
        ['parity-equal', f'{counts["parity_equal"]} labels',
         'a guard-parity review judged the Lean hypotheses equal to the C++ firing condition at the sea-mlir '
         f'revision in the row\'s `judged_at` ({equal_at_pin} at the pin {pin}); `just coverage --rev <pin>` lists the rows '
         'whose cited C++ changed since; nothing re-checks the judgment',
         'a misread firing condition, or a C++ change after the row\'s `judged_at`'],
        ['awaiting replay', f'{counts["awaiting"]} labels (and {len(both)} more under gap)',
         'theorems proved; the firing condition is composite and awaits trail replay',
         'a firing where the theorems\' hypotheses fail'],
        ['gap', f'{counts["gap"]} labels',
         'a known mismatch, stated in its reason',
         'the trust is limited as each reason says'],
        ['conformance-fired rules',
         f'{fired_labels} of {len(mapping)} mapped labels fire in the conformance suite ({fired_total} firings)',
         'the committed conformance evidence records the rule firings of each run; a firing shows the C++ '
         'rewrite kept the value on a tested input (see "Parity-equal labels")',
         'a firing says nothing about the Lean theorem or other inputs'],
        ['trust assumption', f'{counts["assumptions"]} named, carried by {len(carried)} labels and sites',
         'assumed; neither a proof nor a check establishes them',
         'the C++ violates the assumption'],
        ['mapped site',
         f'{counts["site_mapped"]} sites, {counts["site_mapped_gap"]} of them mapped with a gap',
         'theorems for an unlabelled C++ decision; the match is by reading',
         'a misread decision'],
        ['C++ obligation', plural(counts["site_obligation"], 'site'),
         'a recorded obligation on the C++ with no theorem',
         'the C++ does not meet it'],
        ['unmapped site', f'{counts["site_unmapped"]} sites',
         'none yet: a meaning-relevant C++ decision without a theorem',
         'the decision is wrong; nothing here would notice'],
        ['refuted site', plural(counts["site_refuted"], 'site'),
         'a Lean control shows the C++ changes the verdict',
         'not trusted: the C++ is known wrong here'],
        ['known gap, no Lean model', plural(counts["known_gap_labels"], 'label'),
         'none: a C++ rewrite with no Lean model; its reason names the gap and the C++ argument '
         'for the step',
         'the step is wrong; nothing here would notice'],
        ['excluded', f'{counts["excluded_labels"]} labels, {counts["site_excluded"]} sites',
         'a reason why the name or decision does not touch the query',
         'an excluded name that does rewrite'],
        ['out of scope', f'{counts["out_files"]} file entries',
         'a reason why the file holds no meaning-relevant decision',
         'a file that does decide something'],
    ]))

    w(f'''
# Kernel

The kernel checks every proof, helper lemma and example; nobody reads them.
The axiom gate (`just axioms`) fails if any constant under `SeaM` or
`SeaMTest` depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`, so a `sorry` cannot hide in a proof. The rules tier
(`audit/surface/rules.txt`) holds the statements the theorem map names:
{rules["constants"]} constants ({rules["theorems"]} theorems, {rules["defs"]}
definitions) in the closure of the {distinct} theorems the map names
({rules["tests"]} of them test controls in `SeaMTest`). The kernel shows that each statement
follows from its hypotheses. It does not show that a statement is the right
one; the classes below carry that part.

# Read

A person reads only what has no other known way to be accepted: the
commuting-diagram statements, the premise definitions they assume and the
types they quantify over. `Target.eval`, the meaning the solver sees, is a
conformance root like every definition testing can validate.
`audit/manual.json` names {man["roots"]} roots; their closure through types
and definition values (`audit/surface/manual.txt`) has {man["constants"]}
constants: {man["defs"]} definitions, {man["theorems"]} theorem statements,
{man["inductives"]} inductive types and {man["ctors"]} constructors. Proofs
are not part of it, and neither are the derivation judgments named in the
`cut` field ({", ".join(code(c["name"][len("SeaM."):]) for c in manual.get("cut", []))}): they occur only as
hypotheses of the diagram statements, and the kernel proves the conclusion for
every derivation. The next chapter, "What to read", lists the surface and
explains each cut. {acceptance_text(status, signed)}
The audit README (`audit/README.md`) explains how the closure is computed.

''')
    w(table(['Group', 'Roots', 'Why a person reads it'],
            [[esc(g['group']), str(len(g['roots'])), esc(g.get('why', ''))] for g in manual['groups']]))

    w(f'''
# Conformance

Tests, not proofs, back the source-level evaluators and lowerings: the
executable conformance suite runs programs through the C++ interpreter and
exporter and compares the exported terms with Lean evaluation. The "Executable
conformance" section of the Implementation chapter describes the suite and
what the comparison does not establish. `audit/conformance.json`
names {conf["roots"]} roots, among them the source syntaxes; their closure
(`audit/surface/conformance.txt`) has {conf["constants"]} constants
({conf["defs"]} definitions, {conf["inductives"]} inductive types and
{conf["ctors"]} constructors). The manual closure stops at these roots: a
reader of a statement that names one of them relies on the tests, not on
reading its body. `just conformance-coverage` checks that every constructor of
the tier occurs in a conformance case or is listed, with a reason, as awaiting
conformance evidence: {counts["conformance_covered"]} of {conf["ctors"]}
constructors are covered, and {awaiting_ctors} constructors and
{len(awaiting_roots)} definition roots await evidence (by lane, constructors +
roots: {lanes_text}). Like a rewrite awaiting replay, these are unaudited until
the owner has designed tests for them and agreed they are adequate; nobody
reads them in its place. The "What to read" chapter lists
them.

''')
    w(table(['Group', 'Roots'],
            [[esc(g['group']), ', '.join(code(r if isinstance(r, str) else r['name']) for r in g['roots'])]
             for g in conformance['groups']]))

    fam = defaultdict(list)
    for label in labels['parity-equal']:
        fam[label.split('.')[0]].append(label)
    w(f'''
# Parity-equal labels

A label whose parity mark in `theorem-map.json` is `equal` was judged
parity-equal by a guard-parity review at the sea-mlir revision its `judged_at`
names ({equal_at_pin} of them at the pin {pin}): a reviewer read the C++ firing
condition and found it equal to the hypotheses of the Lean theorems. `just
coverage --rev <pin>` lists the rows judged at another revision whose cited C++
changed since, to recheck. A row decided through labelled reasons (a hit or skip
that a shared decision such as decideEq or decideInPair settles, recording
reasons such as `cmp.same-base`) keeps its parity, because its theorems take the
decision as a hypothesis; the reason's own row carries any gap, and the row's
note names the reasons and the decision site.
Each row carries an explicit `equal` mark recording the review; the tools
reject a mapped label with no mark, and `equal` beside `gap` or
`awaiting-replay`. Nothing re-checks that judgment mechanically. The kernel proves the theorems; the review is the trusted step.
These {counts["parity_equal"]} labels each link to their first theorem; a label
that carries a trust assumption names it.

''')
    w(f'''
A firing of a label in the conformance suite shows that the C++ rewrite ran on a
tested input and the compared value stayed the same. The runs use
`--seam-premises=0`, so a rule that needs a premise cannot fire there. A firing
does not show that the rewrite is an instance of the Lean theorem, and it does
not show that the rewrite keeps the value on every input. The
"conformance firings" column counts the firings of each label over the
committed evidence (`conformance/pointer/evidence/summary.json`); a dash means
none. {fired_labels} of the {len(mapping)} mapped labels fire, {fired_total}
firings in all.

''')
    w(table(['Family', 'Labels', 'Conformance firings'],
            [[code(f), ', '.join(link_label(l) + tag('label', l) for l in ls),
              ', '.join(f'{code(l)} {fcell(l)}' for l in ls)] for f, ls in sorted(fam.items())]))

    w(f'''
# Awaiting replay

For these {counts["awaiting"]} labels the theorems are proved, but a reader cannot
judge parity: the C++ composes the firing from several deciders or delegates
it to a global analysis. No check compares a firing with the theorems'
hypotheses yet; a replay of the recorded rewrite trail would. Until one
runs, the two may differ. Another {len(both)} labels await replay and also
carry a gap; the Gaps section lists them.

''')
    w(table(['Label', 'Why parity awaits replay', 'Reading', 'Theorems', 'Conformance firings'],
            [[code(l) + tag('label', l), esc(mapping[l]['parity']['awaiting-replay']),
              esc(reading_summary(mapping[l].get('reading'))), thm_cell(mapping[l]['theorems']), fcell(l)]
             for l in labels['awaiting-replay']]))

    w(f'''
# Gaps

A gap is a known mismatch between the C++ rewrite and its theorems: a shape
the theorems do not cover (SHAPE), a C++ firing the Lean statement does not
admit (LEAN-STRONGER), or a reading the rewrite changes. The {counts["gap"]} labels
below are trusted only as far as their reasons allow. A rewrite that creates
or loses a reading a premise consumer can see must carry a gap; {readings["reaches"]} rows
do, and the ledger and `just coverage` fail if such a row lacks the mark. A gap
on a created reading does not by itself make the C++ unsound: the Lean program
reading is narrower than the rewrite. A row says when it is: the view that
`ptr.load-resolve` creates is the pointer's run-time object only under the
named assumptions `ptr-meta-intact` and `ptr-int-copy-inb` (`view-provenance`).
A row that also awaits replay states both reasons.

''')
    rows = []
    for l in labels['gap']:
        p = mapping[l]['parity']
        reason = esc(p['gap'])
        if 'awaiting-replay' in p:
            reason = reason.rstrip('.') + '. Awaiting replay: ' + esc(p['awaiting-replay'])
        rows.append([code(l) + tag('label', l), reason, esc(reading_summary(mapping[l].get('reading'))),
                     thm_cell(mapping[l]['theorems']), fcell(l)])
    w(table(['Label', 'Reason', 'Reading', 'Theorems', 'Conformance firings'], rows))

    w(f'''
Readings record what a premise consumer reads off the rewritten term
(`SeaM/Pointer/Readings.lean`). Of the {len(mapping)} mapped labels,
{readings["consumer"]} consume a reading and {readings["producer"]} keep, lose or
create one (a label can do both); {readings["none"]} need none, and
{readings["no reading"]} carry no reading entry.

# Trust assumptions

These hypotheses stay assumed: no Lean proof discharges them and no check
of the C++ establishes them. Each names the Lean declaration that states it
and the labels and sites whose obligations rest on it.
`validation/closure/assumptions.json` holds them; the ledger fails when an
obligation that says it remains open carries none of them. Premises such as
A-SEP or A-NULL are not in this list: they are part of the claim's
statement, and their definitions are in the read class. Alignment is a
premise of the same kind: the model relies on the `align` of an access as a
type property the compiler justifies, as the WidenMemory site does, so a
broken alignment promise is a premise violation, not a failed assumption.

''')
    w(table(['Assumption', 'What is assumed', 'Lean statement', 'If it fails', 'Carried by'],
            [[code(n), esc(a['assumes']), ', '.join(L.link(d) for d in a['lean']), esc(a['breaks']),
              ', '.join(carrier_name(k) for k in carriers[n])]
             for n, a in assumptions.items()]))

    sd = sites_doc['sites']
    w(f'''
# Decision sites

Not every C++ decision has a rewrite label. `sites.json` lists the
meaning-relevant decisions without one, each anchored in the C++ source at
the pin, and classifies every C++ file. A site lands in exactly one of the
classes below.

## Mapped sites

These {counts["site_mapped"]} sites have theorems; a reader matched the decision to them,
and the obligation states what the match leaves open. Of these, {counts["site_mapped_gap"]} are
mapped with a gap: the `Gap` column says why the theorems cover the decision only in part and when it closes.

''')
    w(table(['Site', 'Decides', 'Obligation', 'Gap', 'Theorems'],
            [[site_cell(k), esc(sd[k]['decides']), esc(sd[k].get('obligation', '')),
              esc(sd[k]['gap']) if sitegap.has(sd[k]) else '',
              thm_cell(sd[k]['theorems'])] for k in sites['mapped']]))
    w(f'''
## C++ obligations

A site in this class records an obligation on the C++ but cites no theorem
({plural(counts["site_obligation"], 'site')}). Each carries a trust assumption above.

''')
    w(table(['Site', 'Decides', 'Obligation'],
            [[site_cell(k), esc(sd[k]['decides']), esc(sd[k]['obligation'])] for k in sites['obligation']]))
    w(f'''
## Unmapped sites

These {counts["site_unmapped"]} sites make a meaning-relevant decision that no theorem
covers. Their correctness rests on the C++ and on whatever tests exercise it.

''')
    w(table(['Site', 'Decides'], [[site_cell(k), esc(sd[k]['decides'])] for k in sites['unmapped']]))
    w(f'''
## Refuted sites

At {plural(counts["site_refuted"], 'site')} a Lean control shows that the C++ as written changes
the verdict. The cited theorems state the corrected decision; the C++ is not
trusted here.

''')
    w(table(['Site', 'Decides', 'Refutation', 'Theorems'],
            [[site_cell(k), esc(sd[k]['decides']), esc(sd[k]['refuted']),
              thm_cell(sd[k].get('theorems', []))] for k in sites['refuted']]))

    w(f'''
# Known gaps: rewrites with no Lean model

A known-gap label names a C++ rewrite or decision that seam-lean does not
model: no theorem states it, and a mapped row whose firing takes the step
takes its result as a hypothesis. Each entry says what the step does, what
the C++ offers for it, and which model is missing
(`validation/closure/exclusions.json`, class `known-gap`).

''')
    w(table(['Label', 'Reason', 'Gap'],
            [[code(l), esc(known_gap[l]['reason']), esc(known_gap[l]['gap'])] for l in sorted(known_gap)]))
    w(f'''
# Excluded and out of scope

An excluded label names a counter, census line or diagnostic that rewrites
nothing; an excluded site makes a decision outside the safety query; an
out-of-scope file holds no meaning-relevant decision. Each entry gives its
reason, and the trust rests on that reason being right.

## Excluded labels

''')
    w(table(['Label', 'Reason'], [[code(l), esc(plain_excl[l])] for l in sorted(plain_excl)]))
    w('\n## Excluded sites\n\n')
    w(table(['Site', 'Reason'], [[site_name(k), esc(sd[k]['excluded'])] for k in sites['excluded']]))
    w(f'\n## Out-of-scope files\n\n{counts["out_files"]} entries; a glob covers several files.\n\n')
    w(table(['File', 'Reason'], [[code(f), esc(scope[f]['reason'])] for f in out_files]))
    return ''.join(s).rstrip() + '\n', counts, L


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='fail if the checked-in chapter is stale')
    a = p.parse_args()
    try:
        text, counts, linker = chapter()
    except LedgerError as e:
        sys.exit(f'ledger: FAIL: {e}')
    print('ledger: ' + '  '.join(f'{k} {v}' for k, v in counts.items()))
    if linker.unresolved:
        sys.exit('ledger: FAIL: cited declarations not found in the sources: '
                 + ' '.join(sorted(linker.unresolved)))
    rel = OUT.relative_to(ROOT)
    if a.check:
        if not OUT.exists() or OUT.read_text() != text:
            sys.exit(f'ledger: {rel} is stale: run `just ledger`')
        print(f'ledger: {rel} is current')
    else:
        OUT.write_text(text)
        print(f'ledger: wrote {rel} ({len(text.splitlines())} lines)')


if __name__ == '__main__':
    main()
