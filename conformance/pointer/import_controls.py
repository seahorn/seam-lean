#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Exercise rejection at the typed import boundary, independently of execution."""
import copy,json
from run import ROOT,SCHEMA,load_importer
KINDS=['schema','ainb','unknown-node','unbound-source','pointer-width','name-collision']
# Each control must fail for its own reason, not an earlier envelope check.
REASONS={'schema':f'expected schema {SCHEMA} without A-INB assumptions',
         'ainb':f'expected schema {SCHEMA} without A-INB assumptions',
         'unknown-node':'unsupported node unsupported','unbound-source':'missing input binding: ',
         'pointer-width':'pointer address width mismatch','name-collision':'symbol name collision'}

def main():
    from cases import planned_runs,run_directory
    index,case,_,lane,_=next(r for r in planned_runs() if r[1].stem=='pointer-load' and r[3]=='raw-wide' and r[4]==8)
    sample=run_directory(index,case,lane)
    data=json.loads((sample/'export.json').read_text())
    bindings=json.loads((sample/'bindings.json').read_text())
    translate=load_importer('import_export').translate
    results=[]
    for kind in KINDS:
        d=copy.deepcopy(data);b=copy.deepcopy(bindings)
        if kind=='schema':d['schema']=1
        elif kind=='ainb':d['ainb']=True
        elif kind=='unknown-node':d['roots'][0]['term']['op']='unsupported'
        elif kind=='unbound-source':b.clear()
        elif kind=='name-collision':
            def walk(x):
                if isinstance(x,dict):
                    # a pointer variable, or (schema 5) a segment, which is its twin's variable
                    if x.get('op') in ('var','segment') and x.get('sort')=='ptr':
                        x['name']=next(t['term']['name'] for t in d['sources'] if t['term']['sort']=='bv')
                    for v in x.values():walk(v)
                elif isinstance(x,list):
                    for v in x:walk(v)
            walk(d['roots'])
        else:
            root=next(r for r in d['roots'] if r['term']['sort']=='ptr')
            root['term']['bits']=16
        try:translate(d,b,schema=SCHEMA)
        except ValueError as e:
            if not str(e).startswith(REASONS[kind]):raise AssertionError(f'{kind} rejected for another reason: {e}')
            results.append({'control':kind,'rejected':str(e)})
        else:raise AssertionError('accepted: '+kind)
    (ROOT/'results/pointer/import-controls.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))

if __name__=='__main__':main()
