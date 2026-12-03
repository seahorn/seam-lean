#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Require semantic mutations to disagree; infrastructure failures do not count."""
import json
from run import ROOT,run

def nodes(x):
    if isinstance(x,dict):
        yield x
        for v in x.values(): yield from nodes(v)
    elif isinstance(x,list):
        for v in x: yield from nodes(v)

def change(op,edit):
    def mutate(data):
        count=0
        for node in nodes(data['roots']):
            if node.get('op')==op: edit(node);count+=1
        if not count: raise AssertionError('mutation target absent: '+op)
    return mutate

def reverse(t): t['args'].reverse()
def index(t): t['constant']=str(int(t['constant'])+1)
def overlap(t): t.clear();t.update(op='bool',sort='bool',value=False)
def pointer_source(data):
    sources=[s for s in data['sources'] if s['term']['sort']=='ptr']
    if not sources: raise AssertionError('pointer source absent')
    s=sources[0];moved=str((int(s['fixed'])+1)%2**data['address_bits'])
    s['fixed']=moved
    # Schema 5: the object's segment nodes carry the same address; move them
    # with it (a consistent wrong placement), or the loader refuses the export.
    if s['term'].get('op')=='segment':
        for node in nodes(data):
            if node.get('op')=='segment' and node.get('name')==s['term']['name']: node['addr']=moved
def erase(data):
    t=data['erased_roots'][0]['term']; t.clear(); t.update(op='bv',sort='bv',bits=8,value='123')

def probe(data):
    data['probes'][0]['memory']={'op':'constMem','sort':'memory',
        'args':[{'op':'bv','sort':'bv','bits':8,'value':'0'}]}
def side(data):
    candidates=[n for n in nodes(data['side']) if n.get('op')=='bv']
    if not candidates: raise AssertionError('side numeral absent')
    t=candidates[0];t['value']=str((int(t['value'])+1)%(2**t['bits']))
def layout(data):
    # Schema 5 has no layout equation in `side`: the erased query's first
    # conditions are the layout equations obj.<k> = base the boundary adds.
    eqs=[t for t in data['erased_side'] if t.get('op')=='eq' and t['args'][0].get('op')=='var'
         and t['args'][0].get('name','').startswith('obj.') and t['args'][1].get('op')=='bv']
    if not eqs: raise AssertionError('erased layout equation absent')
    t=eqs[0]['args'][1];t['value']=str((int(t['value'])+1)%(2**t['bits']))

tests=[('probe','pointer/cases/pointer-load.mlir','0=9','raw-wide',probe),
       ('layout','pointer/cases/pointer-load.mlir','0=9','raw-wide',layout),('difference','pointer/cases/pointer-ops.mlir','0=3,1=4','raw-wide',change('diff',reverse)),
       ('index','pointer/cases/pointer-ops.mlir','0=3,1=4','raw-wide',change('index',index)),
       ('pointer-source','pointer/cases/pointer-load.mlir','0=9','raw-wide',pointer_source),
       ('unit-overlap','cases/byte-select.mlir','0=3,1=3,2=99','seam-wide-inb0-simplify0-layout0',change('unitOverlap',overlap)),
       ('production-erasure','pointer/cases/pointer-ops.mlir','0=3,1=4','raw-wide',erase)]
def main():
    results=[]
    for name,case,inputs,rw,mutate in tests:
        try: run(ROOT/case,inputs,ROOT/'results/pointer/controls'/name,rw,mutate)
        except RuntimeError as e:
            message=str(e)
            if ('disagreement' not in message and message not in ('side condition absent/false','erased side condition absent/false')) or 'exit ' in message: raise
            results.append({'control':name,'detected':message});print(name,message,flush=True)
        else: raise AssertionError('undetected mutation: '+name)
    (ROOT/'results/pointer/controls.json').write_text(json.dumps(results,indent=2)+'\n')

if __name__=='__main__':main()
