#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Record successful run evidence; hashes identify inputs, not portable binaries."""
import hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
LEAN=ROOT.parent
from portable import portable as _portable
from lean_identity import lean_identity
SEA=Path(os.environ.get('SEAM_CPP',str(LEAN.parent/'sea-mlir'))).resolve()
BIN=Path(os.environ.get('SEAM_BIN',str(SEA/'build-conformance/bin'))).resolve()
OUT=ROOT/'pointer/evidence'

def portable(p):
    """See portable.portable."""
    return _portable(p, LEAN)

def git(path,*args):
    return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()

def main():
    summary=json.loads((ROOT/'results/pointer/summary.json').read_text())
    sys.path.insert(0,str(ROOT/'pointer'))
    from cases import planned_runs,planned_skips,run_directory
    from controls import tests
    from import_controls import KINDS
    plan=list(planned_runs())
    expected=[(i,case.name,lane,bits) for i,case,_,lane,bits in plan]
    actual=[(r['case_index'],r['case'],r['lane'],r['address_bits']) for r in summary['reports']]
    if actual!=expected or summary['runs']!=len(plan) or any(r['status']!='pass' for r in summary['reports']):
        raise ValueError('run coverage differs from current suite plan')
    skips=[(i,case.name,lane,bits) for i,case,_,lane,bits in planned_skips()]
    if [(r['case_index'],r['case'],r['lane'],r['address_bits']) for r in summary.get('planned_skips',[])]!=skips:
        raise ValueError('planned skips differ from current suite plan')
    controls=json.loads((ROOT/'results/pointer/controls.json').read_text())
    imports=json.loads((ROOT/'results/pointer/import-controls.json').read_text())
    if [r['control'] for r in controls]!=[t[0] for t in tests] or [r['control'] for r in imports]!=KINDS:
        raise ValueError('control coverage differs from current control lists')
    for r in summary['reports']:
        if r['lane']=='seam-wide-inb0' and r['case']=='pointer-load.mlir':
            if r.get('expressible_rule_firings',{}).get('ptr.load-resolve',0)<1:
                raise ValueError('pointer-load did not reach an expressible ptr.load-resolve firing')
    OUT.mkdir(exist_ok=True)
    # Fixtures whose memory-rules0 export differs from the raw one, per address width.
    changed={}
    for i,case,_,lane,bits in plan:
        if lane!='raw-wide':continue
        raw=json.loads((run_directory(i,case,'raw-wide')/'export.json').read_text())
        normalized=json.loads((run_directory(i,case,'memory-rules0')/'export.json').read_text())
        if any(raw[k]!=normalized[k] for k in ['roots','side','probes']):
            changed.setdefault(str(bits),set()).add(case.stem)
    (OUT/'raw-comparison.json').write_text(json.dumps({'changed_fixtures':{w:sorted(c) for w,c in sorted(changed.items(),key=lambda p:int(p[0]))}},indent=2)+'\n')
    OUT.mkdir(exist_ok=True)
    for f in ['summary.json','controls.json','import-controls.json']:shutil.copyfile(ROOT/'results/pointer'/f,OUT/f)
    cache=(BIN.parent/'CMakeCache.txt').read_text()
    keys=['CMAKE_BUILD_TYPE','CMAKE_C_COMPILER','CMAKE_CXX_COMPILER','MLIR_DIR','LLVM_ENABLE_LLD','Z3_ROOT','SEA_Z3']
    config=[line for line in cache.splitlines() if any(line.startswith(k+':') for k in keys)]
    raw_config=config
    config=[k+'='+(portable(v) if v.startswith('/') else v) for k,v in (l.split('=',1) for l in raw_config)]
    files=list((ROOT/'cases').glob('*.mlir'))+list((ROOT/'pointer/cases').glob('*.mlir'))+list((ROOT/'pointer/cases64').glob('*.mlir'))+list(ROOT.glob('*.py'))+list((ROOT/'pointer').glob('*.py'))+list((LEAN/'validation').glob('*.py'))
    run_context=json.loads((ROOT/'results/pointer/run-context.json').read_text())
    identity=lean_identity(LEAN)
    if run_context.get('lean_sources_sha256')!=identity['lean_sources_sha256']:
        raise ValueError('Lean sources changed since the gate started (lean_sources_sha256)')
    manifest={'exporter_commit':git(SEA,'rev-parse','HEAD'),**identity,
      'run_context':run_context,
      'address_bits':sorted({bits for *_,bits in plan}),'configure_cache':config,'source_sha256':{str(p.relative_to(LEAN)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)},
      'exporter_source_sha256':hashlib.sha256((SEA/'tools/sea-seam-export/sea-seam-export.cpp').read_bytes()).hexdigest(),
      'local_binary_sha256':{p:hashlib.sha256((BIN/p).read_bytes()).hexdigest() for p in ['sea-run','sea-seam-export']},
      'lean_version':subprocess.check_output(['lake','env','lean','--version'],cwd=LEAN,text=True).strip()}
    # The compiler varies between machines; record that of this build.
    cxx=next(line.split('=',1)[1] for line in raw_config if line.startswith('CMAKE_CXX_COMPILER:'))
    manifest['compiler']=subprocess.check_output([cxx,'--version'],text=True).splitlines()[0]
    # Resolve the LLVM checkout from the configured MLIR package path on this host.
    mlir=next(line.split('=',1)[1] for line in raw_config if line.startswith('MLIR_DIR:'))
    for parent in Path(mlir).parents:
        if (parent/'.git').exists():
            manifest['llvm_commit']=git(parent,'rev-parse','HEAD');break
    (OUT/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(f'Evidence recorded for {len(plan)} planned runs; ptr.load-resolve observed (not proved).')

if __name__=='__main__':main()
