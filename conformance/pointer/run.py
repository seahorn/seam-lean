#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Compare execution, raw pointer semantics, Lean erasure, and production erasure."""
import argparse, importlib.util, json, os, re, subprocess
from pathlib import Path
from firings import summarize_firings
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lean_constructors import observation_constructors
ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT.parent
SEA=Path(os.environ.get('SEAM_CPP',str(LEAN.parent/'sea-mlir'))).resolve()
BIN=Path(os.environ.get('SEAM_BIN',str(SEA/'build-conformance/bin'))).resolve()
# Exporter schema at the pinned revision (conformance/pin.json): 5, the
# PTR_SEGMENT export (sea-mlir v0.6.1). The loaders also read schema 3.
SCHEMA=5
LANES={
    'raw-wide':'',
    'memory-rules0':'',
    'seam-wide-inb0-simplify0-layout0':'sea-vc --seam --seam-wide --seam-premises=0 --seam-simplify=0 --seam-layout=0',
    'seam-wide-inb0':'sea-vc --seam --seam-wide --seam-premises=0',
    'seam-inb0':'sea-vc --seam --seam-premises=0',
    'seam-inb0-pull-concat':'sea-vc --seam --seam-premises=0 --seam-pull-concat=4',
    'plain':'sea-vc',
}

# Lanes whose exports carry rule firings (--firings).
FIRING_LANES=('seam-wide-inb0','seam-inb0','seam-inb0-pull-concat')

def command(args,cwd=None):
    p=subprocess.run([str(x) for x in args],cwd=cwd,text=True,capture_output=True,timeout=180)
    if p.returncode: raise RuntimeError(f'{args}: exit {p.returncode}\n{p.stdout}\n{p.stderr}')
    return p.stdout,p.stderr

def load_importer(name):
    spec=importlib.util.spec_from_file_location(name,LEAN/'validation'/f'{name}.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

def parse_lean(text):
    records={}
    for line in text.splitlines():
        m=re.fullmatch(r'(result|model_erased|compiled|probe) (\d+) (\d+)|(side|layout) (\d+) (true|false)',line)
        if not m: raise RuntimeError('unexpected Lean output: '+line)
        kind,i,v=(m[1],m[2],int(m[3])) if m[1] else (m[4],m[5],m[6]=='true')
        key=(kind,int(i))
        if key in records: raise RuntimeError('duplicate Lean output')
        records[key]=v
    return records

def split_inputs(text):
    """sea-run's split of an --input list (sea-mlir ed05bc4, tools/sea-run/sea-run.cpp):
    a comma inside a context `[...]` is no separator; an unclosed `[` keeps the
    rest of the list in its entry (refused by the entry's syntax)."""
    items=[];depth=0;start=0
    for i in range(len(text)+1):
        c=text[i] if i<len(text) else ','
        depth+=c=='['
        depth-=c==']' and depth>0
        if i==len(text) or (c==',' and not depth):
            items.append(text[start:i]);start=i+1
    return items

NUM=r'(?:0|[1-9][0-9]*)'
# <site>[@[<ctx>]][@<addr>]=<value>, every numeral canonical decimal; a context
# as sea-run prints it (ctxText: `[3,0]`, no spaces; `[]` the empty context).
INPUT=re.compile(rf'({NUM})(?:@\[((?:{NUM}(?:,{NUM})*)?)\])?(?:@({NUM}))?=({NUM})')

def parse_inputs(inputs):
    """{(site, ctx tuple or None, addr or None): value}. As sea-run (sea-mlir
    ed05bc4, #199): `<site>@[<ctx>]` is the site in that context only, `<site>@[]`
    (ctx ()) the empty context only, and `<site>` (ctx None) every context."""
    supplied={}
    for item in split_inputs(inputs):
        if not item: continue
        m=INPUT.fullmatch(item)
        if not m:
            if item.count('[')!=item.count(']'): raise ValueError(f'unbalanced input context: {item}')
            if '[' in item: raise ValueError(f'noncanonical input context: {item}')
            raise ValueError('noncanonical input')
        site,ctx,addr,val=m.groups()
        key=(site,None if ctx is None else tuple(int(e) for e in ctx.split(',') if e),addr)
        if key in supplied: raise ValueError('duplicate input')
        supplied[key]=int(val)
    return supplied

def bindings_for(data,inputs):
    supplied=parse_inputs(inputs)
    def lookup(site,ctx,addr=None):
        # sea-run's lookup (InputSource::bySite, cellText): the value of
        # (site, ctx) first, the empty context () included, else the site's in
        # every context.
        for key in [(site,ctx,addr),(site,None,addr)]:
            if key in supplied: return key
        return None
    bindings={};sites=set();claimed=set();n=data['address_bits']
    importer=load_importer('import_export')
    # Schema 5: a segment node carries its base; a fixed source must agree with it.
    schema5=data.get('schema')==5
    segments=importer.collect_segments([data.get(k) for k in ('roots','side','probes','sources','firings')],n) if schema5 else {}
    for source in data['sources']:
        t=source['term'];name=t.get('name')
        # A segment base is an n-bit address, printed like any numeral (hex from 65535 on).
        fixed=importer.canonical_numeral(source['fixed'],n) if 'fixed' in source else None
        if fixed is not None and name in segments and fixed!=segments[name]:
            raise ValueError(f'fixed base of {name} differs from its segment address')
        if schema5 and t.get('op')=='segment':
            # The twin constant of the segment is bound to its base.
            if fixed is None: raise ValueError('segment source without a fixed base')
            if name in bindings: raise ValueError('invalid/duplicate source')
            bindings[name]=fixed;continue
        # Plain OpSem places a segment directly; there is no variable to bind.
        # Schema 5 keeps that form in the lanes without SeaM (plain, simplify:
        # sea-mlir docs/SeamExport.md); an export with segment nodes has none.
        if fixed is not None and t['op']!='var':
            if segments: raise ValueError('literal segment source beside segment nodes')
            literal={'op':'bv','sort':'bv','bits':n,'value':source['fixed']}
            if t!={'op':'fromInt','sort':'ptr','bits':n,'args':[literal]}:
                raise ValueError('invalid literal segment source')
            continue
        if t['op']!='var' or name in bindings: raise ValueError('invalid/duplicate source')
        if fixed is not None: bindings[name]=fixed;continue
        if schema5 and name in segments: raise ValueError(f'segment twin {name} without a fixed base')
        # A site op of an unrolled copy carries a context (sea-mlir "ctx", e.g.
        # [3, 0]): (site, ctx) is unique, the site alone is not; no context
        # is the empty one, (). Its input is `<site>@[3,0]=v` (a cell
        # `<site>@[3,0]@<addr>=v`; `<site>@[]=v` in the empty context), else
        # the site's own input.
        ctx=source.get('ctx')
        if ctx is not None and not (isinstance(ctx,list) and all(type(e) is int and e>=0 for e in ctx)):
            raise ValueError('invalid source context')
        site=str(source['site'])
        pair=(site,tuple(ctx) if ctx else ())
        if pair in sites: raise ValueError('duplicate input site')
        sites.add(pair)
        if t['sort']=='memory':
            # The input format lists every cell; wide address spaces cannot have one.
            if n>importer.MEMORY_IMAGE_BITS: raise ValueError(f'memory source needs all 2^{n} cells; images stop at {importer.MEMORY_IMAGE_BITS} bits')
            keys=[lookup(site,pair[1],str(a)) for a in range(2**n)]
            if None in keys: raise ValueError('incomplete memory image')
            bindings[name]={'default':0,'cells':{str(a):supplied[k] for a,k in enumerate(keys)}}
            claimed.update(keys)
        elif t['sort'] in ('bv','ptr'):
            key=lookup(site,pair[1])
            if key is None: raise ValueError('missing scalar input')
            bindings[name]=supplied[key];claimed.add(key)
        else: raise ValueError('unsupported source sort')
    if supplied.keys()-claimed: raise ValueError('unknown/out-of-range input keys')
    return bindings

def layout_names(data):
    """The segments whose layout facts the raw import observes: those of the
    translated roots, sides and probes (bindings_for checks their addresses)."""
    terms=[r['term'] for r in data['roots']]+data['side']+[[p['memory'],p['address']] for p in data['probes']]
    return load_importer('import_export').collect_segments(terms,data['address_bits'])

def canonical_location(loc):
    # New interpreter revisions attach source locations to NameLoc. Keep the
    # name used by the exporter; callers still reject duplicate locations.
    m=re.fullmatch(r'loc\("([^"\\]+)"\(.*\)\)',loc)
    return f'loc("{m[1]}")' if m else loc

def portable(loc):
    # Unnamed values carry the fixture's absolute path; keep it repo-relative
    # so that recorded evidence does not depend on the checkout.
    return loc.replace(str(LEAN)+'/','')

def run(case,inputs,out,lane="raw-wide",mutate=None,address_bits=8):
    case=Path(case).resolve();out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    trace,err=command([BIN/'sea-run',case,'--trace','--format=jsonl','--missing=error',f'--input={inputs}'])
    (out/'interpreter.jsonl').write_text(trace);(out/'interpreter.stderr').write_text(err)
    events=[json.loads(line) for line in trace.splitlines()]
    if [e['status'] for e in events if e['kind']=='status']!=['halted']: raise RuntimeError('execution did not halt successfully')
    if any(e.get('origin')=='zero' for e in events): raise RuntimeError('implicit zero input')
    actual={};loads=set()
    for e in events:
        if e['kind']!='value':continue
        loc=canonical_location(e['loc']);ty=e['type']
        match=re.fullmatch(r'i(\d+)|!sea.addr<(\d+)>',ty)
        if not match or 'value' not in e: raise RuntimeError('unsupported/nonconcrete execution result: '+str(e))
        if loc in actual: raise RuntimeError('duplicate execution location: '+loc)
        actual[loc]=(int(match[1] or match[2]),int(e['value']))
        if e['def']=='sea.load':loads.add(loc)
    firing_lane=lane in FIRING_LANES
    args=[BIN/'sea-seam-export',case,f'--address-bits={address_bits}',f'--lane={lane}']
    if firing_lane:args.append('--firings')
    result=subprocess.run([str(x) for x in args],text=True,capture_output=True,timeout=180)
    if result.returncode not in ([0,3] if firing_lane else [0]):
        raise RuntimeError(f'export failed: exit {result.returncode}\n{result.stderr}')
    if result.returncode==0 and result.stderr.strip():
        raise RuntimeError('export diagnostics: '+result.stderr)
    data=json.loads(result.stdout)
    if data.get('address_bits')!=address_bits:raise RuntimeError('exported address width differs from the requested one')
    (out/'export.json').write_text(result.stdout)
    (out/'export.stderr').write_text(result.stderr)
    if data.get('schema')!=SCHEMA or data.get('lane')!=lane or data.get('sea_vc')!=LANES[lane]:
        raise RuntimeError('exporter lane/configuration mismatch')
    firing_counts=summarize_firings(data,result.returncode) if firing_lane else {}
    if mutate: mutate(data);(out/'mutated.json').write_text(json.dumps(data,indent=2))
    bindings=bindings_for(data,inputs);(out/'bindings.json').write_text(json.dumps(bindings,indent=2))
    source,kinds=load_importer('import_export').translate(data,bindings,schema=SCHEMA)
    path=out/'Raw.lean';path.write_text(source)
    # Lean constructors per compared root, apart from side conditions and probes
    # (conformance/coverage.py prefers this to the operator set `kinds`).
    lean_ctors=observation_constructors(source,'SeaM.Pointer.Term',[portable(r['location']) for r in data['roots']])
    raw,err=command(['lake','env','lean',path],LEAN)
    if err.strip():raise RuntimeError('Lean raw diagnostics: '+err)
    (out/'raw.txt').write_text(raw);values=parse_lean(raw)
    selected=[(i,r) for i,r in enumerate(data['roots']) if r['term']['sort'] in ('bv','ptr')]
    locations=[r['location'] for _,r in selected]
    if len(locations)!=len(set(locations)) or set(locations)!=actual.keys():raise RuntimeError('scalar/pointer coverage mismatch')
    expected_keys=set()
    for i,r in selected:
        width,val=actual[r['location']]
        if width!=r['term']['bits']:raise RuntimeError('result width mismatch')
        for kind in ('result','model_erased','compiled'):
            expected_keys.add((kind,i))
            if values.get((kind,i))!=val:raise RuntimeError(f'{kind} disagreement at {r["location"]}: expected {val}, got {values.get((kind,i))}')
    probe_locs=[p['location'] for p in data['probes']]
    if len(probe_locs)!=len(set(probe_locs)) or set(probe_locs)!=loads:raise RuntimeError('load probe coverage mismatch')
    for i,p in enumerate(data['probes']):
        width,val=actual[p['location']];expected_keys.add(('probe',i))
        if width!=8*p['bytes'] or values.get(('probe',i))!=val:raise RuntimeError('memory probe disagreement')
    for i in range(len(data['side'])):
        expected_keys.add(('side',i))
        if values.get(('side',i)) is not True:raise RuntimeError('side condition absent/false')
    for i in range(len(layout_names(data)) if data.get('schema')==5 else 0):
        expected_keys.add(('layout',i))
        if values.get(('layout',i)) is not True:raise RuntimeError('layout fact absent/false')
    if set(values)!=expected_keys:raise RuntimeError('unexpected raw output indices')
    erased={'schema':1,'address_bits':data['address_bits'],'ainb':False,
            'roots':data['erased_roots'],'side':data['erased_side'],'probes':[]}
    source,ekinds=load_importer('import_erased').translate(erased,bindings)
    path=out/'Erased.lean';path.write_text(source)
    erased_lean_ctors=observation_constructors(source,'SeaM.MapExpr',[portable(r['location']) for r in erased['roots']])
    raw,err=command(['lake','env','lean',path],LEAN)
    if err.strip():raise RuntimeError('Lean erased diagnostics: '+err)
    (out/'erased.txt').write_text(raw);values=parse_lean(raw)
    locs=[r['location'] for r in erased['roots']]
    if len(locs)!=len(set(locs)) or set(locs)!=actual.keys():raise RuntimeError('erased root coverage mismatch')
    expected_keys=set()
    for i,r in enumerate(erased['roots']):
        width,val=actual[r['location']];expected_keys.add(('result',i))
        if width!=r['term']['bits'] or values.get(('result',i))!=val:raise RuntimeError('production erasure disagreement')
    for i in range(len(erased['side'])):
        expected_keys.add(('side',i))
        if values.get(('side',i)) is not True:raise RuntimeError('erased side condition absent/false')
    if set(values)!=expected_keys:raise RuntimeError('unexpected erased output indices')
    report={'case':case.name,'lane':lane,'sea_vc':data['sea_vc'],'ptr_mode':data['ptr_mode'],'observations':len(actual),
            'nonconstant_observations':sum(r['operation']!='sea.const' for _,r in selected),
            'memory_probes':len(loads),'constructors':kinds,'erased_constructors':ekinds,
            'lean_constructors':lean_ctors,'erased_lean_constructors':erased_lean_ctors,'status':'pass'}
    report.update(firing_counts)
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n');return report

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('case',type=Path);p.add_argument('--input',default='');p.add_argument('--lane',choices=LANES,default='raw-wide');p.add_argument('--output',type=Path,default=ROOT/'results/pointer/one');p.add_argument('--address-bits',type=int,default=8);a=p.parse_args()
    print(json.dumps(run(a.case,a.input,a.output,a.lane,address_bits=a.address_bits),indent=2))
