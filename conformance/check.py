#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Build the pinned local tools and run semantic conformance; never fetch/install."""
import argparse, json, os, subprocess, sys, hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parent
LEAN=ROOT.parent
from portable import portable as _portable
from lean_identity import lean_identity

def portable(p):
    """See portable.portable."""
    return _portable(p, LEAN)

def checked(args,**kw):
    return subprocess.run([str(x) for x in args],check=True,**kw)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sea',type=Path,default=LEAN.parent/'sea-mlir')
    p.add_argument('--build',type=Path,help='existing Release Ninja build (default: SEA/build-conformance)')
    p.add_argument('-j',type=int,default=4)
    a=p.parse_args();sea=a.sea.resolve();build=(a.build or sea/'build-conformance').resolve()
    pin=json.loads((ROOT/'pin.json').read_text())['exporter_commit']
    head=subprocess.check_output(['git','-C',str(sea),'rev-parse','HEAD'],text=True).strip()
    if head!=pin:raise SystemExit(f'Expected sea-mlir {pin}; found {head}. Use the pinned checkout or explicitly refresh pin.json and evidence.')
    checked(['git','-C',sea,'diff','--exit-code','HEAD','--','include','lib','tools','CMakeLists.txt'])
    cache=build/'CMakeCache.txt'
    if not cache.exists():raise SystemExit('Missing configured build: '+str(cache)+'; configure the Release Ninja build documented in conformance/README.md.')
    settings={}
    for line in cache.read_text().splitlines():
        if '=' in line and ':' in line.split('=',1)[0]:
            key,val=line.split('=',1);settings[key.split(':',1)[0]]=val
    if settings.get('CMAKE_BUILD_TYPE')!='Release' or settings.get('CMAKE_GENERATOR')!='Ninja':
        raise SystemExit('Expected an existing Release Ninja build.')
    if Path(settings.get('CMAKE_HOME_DIRECTORY','')).resolve()!=sea:raise SystemExit('Build directory belongs to a different source checkout.')
    lean_status=subprocess.check_output(['git','-C',str(LEAN),'status','--porcelain','--untracked-files=all','--','validation/','conformance/','SeaM/','SeaMTest/'],text=True)
    if lean_status:raise SystemExit('Lean conformance inputs must be clean before a gate run:\n'+lean_status)
    checked(['ninja','-C',build,f'-j{a.j}','sea-run','sea-seam-export'])
    checked(['lake','build','SeaMTest.Pointer.Rules'],cwd=LEAN)
    env=dict(os.environ,SEAM_CPP=str(sea),SEAM_BIN=str(build/'bin'))
    run_context={**lean_identity(LEAN),
                 'lean_input_status':lean_status,'build_action':'ninja','build_directory':portable(build)}
    (ROOT/'results/pointer').mkdir(parents=True,exist_ok=True)
    (ROOT/'results/pointer/run-context.json').write_text(json.dumps(run_context,indent=2)+'\n')
    hashes={n:hashlib.sha256((build/'bin'/n).read_bytes()).hexdigest() for n in ['sea-run','sea-seam-export']}
    checked([sys.executable,ROOT/'pointer/test_firings.py'],cwd=LEAN,env=env)
    for script in ['suite.py','controls.py','import_controls.py']:
        checked([sys.executable,ROOT/'pointer'/script],cwd=LEAN,env=env)
    if any(hashlib.sha256((build/'bin'/n).read_bytes()).hexdigest()!=h for n,h in hashes.items()):
        raise SystemExit('C++ binaries changed during the gate')
    if subprocess.check_output(['git','-C',str(sea),'rev-parse','HEAD'],text=True).strip()!=pin:
        raise SystemExit('C++ pin changed during the gate')
    checked([sys.executable,ROOT/'record_evidence.py'],cwd=LEAN,env=env)
    print('Conformance passed: all modes and controls.')

if __name__=='__main__':main()
