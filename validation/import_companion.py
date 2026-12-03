#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Raw schema-3 -> one-level CompanionExpr; Lean evaluates, Python only imports.

The initial boundary accepts keyed var/store/copy/read and wrapper consumers used
by the split-load fixtures. Keyed joins are deliberately rejected pending
producer support. Scalar-only subtrees reuse the schema-2 translator and
environment, so they accept every node `import_export.TermEmitter` accepts.
A subtree that reads a keyed memory accepts only the consumers below; any
other operator over it fails closed as an unsupported companion consumer.

Schema 5 is schema 3 with segment nodes (import_export.segment_address); they
are scalar, so they reach the scalar translator, which erases each to its twin
and emits the layout facts `layout<i>`. They are observed apart from the sides.
"""
import json
from import_export import translate as old_translate, segment_address, record_segment


def translate(data, bindings, keyed_bindings, *, guards=()):
    schema = data.get('schema')
    if type(schema) is not int or schema not in (3, 5):
        raise ValueError('invalid companion envelope: schema')
    required = dict(lane='raw-companion', ptr_companion='exact',
                    ptr_mode='opaque', ainb=False, rewrite=False, erased_available=False)
    for k,v in required.items():
        if type(data.get(k)) is not type(v) or data[k] != v:
            raise ValueError('invalid companion envelope: '+k)
    if data.get('erased_roots') != [] or data.get('erased_side') != []:
        raise ValueError('unexpected production erasure')
    n=data['address_bits']
    if type(n) is not int or not 1 <= n <= 64: raise ValueError('invalid address width')
    symbols={}; keyed=set(); segments={}
    def walk(x):
        if isinstance(x,dict):
            if x.get('op')=='segment' and schema==5:
                name,addr=segment_address(x,n); record_segment(segments,name,addr)
                if name in symbols and symbols[name]!=('ptr',n): raise ValueError('symbol name collision')
                symbols[name]=('ptr',n)
            elif 'op' in x:
                s=x.get('sort'); w=x.get('bits')
                if s not in ('bv','ptr','bool','memory','keyedMemory'): raise ValueError('unsupported sort')
                if s=='ptr' and (type(w) is not int or w!=n): raise ValueError('pointer width mismatch')
                if s=='bv' and (type(w) is not int or w<=0): raise ValueError('invalid BV width')
                # Schema 3 keyedMemory has implicit address width, no bits field.
                if s=='keyedMemory' and w is not None: raise ValueError('unexpected keyed width field')
                if x['op']=='var':
                    name=x.get('name')
                    if not isinstance(name,str): raise ValueError('invalid symbol')
                    tag=(s,w)
                    if name in symbols and symbols[name]!=tag: raise ValueError('symbol name collision')
                    symbols[name]=tag
                    if s=='keyedMemory': keyed.add(name)
            for v in x.values(): walk(v)
        elif isinstance(x,list):
            for v in x: walk(v)
    # Enumerate actual uses separately from declarations to catch extra roots.
    for k in ('roots','side','probes','sources'): walk(data[k])
    for guard in guards: walk(guard)
    declared=[]
    for source in data['keyed_sources']:
        t=source['term']
        if set(t)!={'op','sort','name'} or t['op']!='var' or t['sort']!='keyedMemory':
            raise ValueError('invalid keyed source')
        declared.append(t['name'])
    if len(declared)!=len(set(declared)) or set(declared)!=keyed:
        raise ValueError('keyed root coverage mismatch')
    if set(keyed_bindings)!=keyed: raise ValueError('missing/extra keyed binding')
    slots={name:i for i,name in enumerate(sorted(keyed))}
    def uint(v):
        if type(v) is not int or not 0<=v<2**n: raise ValueError('invalid keyed cell/address')
        return v
    images=[]
    for name,slot in slots.items():
        image=keyed_bindings[name]
        if not isinstance(image,dict) or set(image)!={'default','cells'} or not isinstance(image['cells'],dict):
            raise ValueError('keyed image needs default and cells')
        body=f'fromRaw (BitVec.ofNat {n} {uint(image["default"])})'
        for key,value in sorted(image['cells'].items(),reverse=True):
            if not isinstance(key,str) or not key.isdecimal() or str(int(key))!=key:
                raise ValueError('noncanonical keyed address')
            address=uint(int(key));value=uint(value)
            body=f'if a.toNat = {address} then fromRaw (BitVec.ofNat {n} {value}) else {body}'
        images.append((slot,body))
    def has_keyed(t):
        if isinstance(t,dict):
            return t.get('sort')=='keyedMemory' or any(has_keyed(v) for v in t.values())
        return isinstance(t,list) and any(has_keyed(v) for v in t)
    leaves=[]; leaf_ids={}; defs=[]; memo={}
    def old(t):
        if has_keyed(t): raise ValueError('nested keyed dependency outside one-level fragment')
        key=json.dumps(t,sort_keys=True)
        if key not in leaf_ids:
            leaf_ids[key]=len(leaves);leaves.append({'term':t})
        return f'importedRoot{leaf_ids[key]}'
    def ty(t):
        return f'(.bv {t["bits"]})' if t['sort']=='bv' else '.'+t['sort']
    def emit(t):
        key=json.dumps(t,sort_keys=True)
        if key in memo: return memo[key]
        s=t['sort'];op=t['op'];args=t.get('args',[])
        def arity(k):
            if len(args)!=k: raise ValueError('bad arity: '+op)
        if not has_keyed(t):
            tag={'bool':'boolean','bv':'bvTerm','ptr':'pointer','memory':'memory'}[s]
            body=f'(.{tag} {old(t)})'
        elif s=='keyedMemory':
            if op=='var':
                arity(0);body=f'(.var {slots[t["name"]]})'
            elif op=='store':
                arity(3)
                if [a['sort'] for a in args]!=['keyedMemory','ptr','ptr']: raise ValueError('keyed store sorts')
                body=f'(.store {emit(args[0])} {old(args[1])} {old(args[2])})'
            elif op=='ite':
                arity(3)
                if [a['sort'] for a in args]!=['bool','keyedMemory','keyedMemory']: raise ValueError('keyed join sorts')
                body=f'(.ite {old(args[0])} {emit(args[1])} {emit(args[2])})'
            elif op=='mcopy':
                arity(5)
                if [a['sort'] for a in args]!=['keyedMemory','keyedMemory','ptr','ptr','bv'] or args[4]['bits']!=n:
                    raise ValueError('keyed copy sorts/length width')
                body=f'(.copy {emit(args[0])} {emit(args[1])} {old(args[2])} {old(args[3])} {old(args[4])})'
            else: raise ValueError('unsupported keyed node: '+op)
        elif op=='select' and args and args[0]['sort']=='keyedMemory':
            arity(2)
            if s!='ptr' or args[1]['sort']!='ptr': raise ValueError('keyed read sorts')
            body=f'(.read {emit(args[0])} {old(args[1])})'
        elif op=='implies':
            arity(2)
            if s!='bool' or any(a['sort']!='bool' for a in args): raise ValueError('implication sorts')
            body=f'(.boolImpl {emit(args[0])} {emit(args[1])})'
        elif op in ('ite','toBits','fromBits','eq','ptrEq','diff','unitOverlap','select','store','concat','extract'):
            arity({'ite':3,'toBits':1,'fromBits':1,'eq':2,'ptrEq':2,'diff':2,'unitOverlap':2,'select':2,'store':3,'concat':2,'extract':1}[op])
            # Constructor typechecking in Lean checks all wrapper operand sorts.
            prefix=''
            if op=='extract':
                start,length=t['start'],t['length']
                if type(start) is not int or type(length) is not int or start<0 or length<=0 or length!=t['bits'] or args[0]['sort']!='bv' or start+length>args[0]['bits']:
                    raise ValueError('invalid extract')
                prefix=f'{start} {length} '
            body=f'(.{op} {prefix}'+ ' '.join(emit(a) for a in args)+')'
        else: raise ValueError('unsupported companion consumer: '+op)
        name=f'c{len(defs)}'
        type_=f'KeyedExpr {n}' if s=='keyedMemory' else f'CompanionExpr {n} {ty(t)}'
        defs.append(f'def {name} : {type_} := {body}');memo[key]=name
        return name
    roots=[emit(r['term']) for r in data['roots']]
    sides=[emit(t) for t in data['side']]
    probes=[]
    for p in data['probes']:
        if type(p['bytes']) is not int or not 0<p['bytes']<=2**n: raise ValueError('invalid probe width')
        if p['memory']['sort']!='memory' or p['address']['sort']!='ptr': raise ValueError('invalid probe sorts')
        probes.append((emit(p['memory']),emit(p['address']),p['bytes']))
    gs=[]
    for t in guards:
        walk(t)
        if t['sort']!='bool': raise ValueError('guard must be Boolean')
        gs.append(emit(t))
    # The scalar leaves carry every segment node: segments have no keyed operand.
    old_schema=2 if schema==3 else 5
    source,kinds=old_translate(dict(schema=old_schema,ainb=False,address_bits=n,roots=leaves,side=[],probes=[]),
                               bindings,definitions_only=True,schema=old_schema)
    source=source.replace('import SeaM.Pointer.Syntax','import SeaM.Pointer.Companion.Load',1)
    lines=[source,f'def keyedEnv : KeyedEnv {n} := fun name a =>']
    body='fromRaw (panic! "unbound keyed root")'
    for slot,image in reversed(images): body=f'if name = {slot} then ({image}) else {body}'
    lines.append('  '+body);lines+=defs
    def observe(kind,i,name,sort):
        suffix='' if sort=='bool' else '.toNat'
        addr='.addr' if sort=='ptr' else ''
        lines.append(f'#eval IO.println ("{kind} {i} " ++ toString (({name}.eval env keyedEnv){addr}){suffix})')
        lines.append(f'#eval IO.println ("{kind}_compiled {i} " ++ toString ({name}.compile.eval (eraseEnv env) (eraseKeyedEnv keyedEnv)){suffix})')
    for i,(r,name) in enumerate(zip(data['roots'],roots)):
        if r['term']['sort'] in ('bv','ptr','bool'): observe('result',i,name,r['term']['sort'])
    for i,name in enumerate(sides): observe('side',i,name,'bool')
    for i,name in enumerate(gs): observe('guard',i,name,'bool')
    if schema==5:
        emitted={}
        for leaf in leaves: emitted.update((k,None) for k in _segment_names(leaf))
        for i in range(len(emitted)):
            lines.append(f'def cl{i} : CompanionExpr {n} .bool := (.boolean layout{i})')
            observe('layout',i,f'cl{i}','bool')
    for i,(m,a,w) in enumerate(probes):
        lines.append(f'#eval IO.println ("probe {i} " ++ toString (readWide ({m}.eval env keyedEnv) ({a}.eval env keyedEnv).addr {w}).toNat)')
        lines.append(f'#eval IO.println ("probe_compiled {i} " ++ toString (readWide ({m}.compile.eval (eraseEnv env) (eraseKeyedEnv keyedEnv)) ({a}.compile.eval (eraseEnv env) (eraseKeyedEnv keyedEnv)) {w}).toNat)')
    return '\n'.join(lines)+'\n', kinds


def _segment_names(x):
    """The segment names in a JSON value (already checked by segment_address)."""
    if isinstance(x,dict):
        if x.get('op')=='segment': yield x['name']
        for v in x.values(): yield from _segment_names(v)
    elif isinstance(x,list):
        for v in x: yield from _segment_names(v)
