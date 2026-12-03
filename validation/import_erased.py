#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Import sea-seam-export schema 1 into the existing typed MapExpr semantics.
No evaluator is implemented here. Lean typechecks and evaluates the imported terms.
Unsupported nodes/variables fail closed. The supplied bindings are concrete inputs.
"""
import argparse, json, re
from pathlib import Path

def numeral(v):
    """An exported numeral: decimal, or hex with 0x (the exporter prints large values in hex)."""
    if isinstance(v, bool) or not isinstance(v, (str, int)): raise ValueError('invalid numeral')
    if isinstance(v, int): return v
    if re.fullmatch(r'[0-9]+', v): return int(v)
    if re.fullmatch(r'0x[0-9a-fA-F]+', v): return int(v, 16)
    raise ValueError('invalid numeral')

def canonical_numeral(v, n):
    """An unsigned n-bit numeral spelled exactly as the exporter prints it
    (ExprOpCore.hh, TerminalTrait<mpz_class>::print): decimal below 65535, else
    0x and lowercase hex digits without leading zeros. Any other spelling fails."""
    if not isinstance(v, str) or not re.fullmatch(r'[0-9]+|0x[0-9a-f]+', v): raise ValueError('invalid numeral')
    value = int(v, 16) if v.startswith('0x') else int(v)
    if v != (hex(value) if value >= 65535 else str(value)): raise ValueError(f'noncanonical numeral {v!r}')
    if value >= 2**n: raise ValueError(f'numeral outside unsigned {n}-bit range')
    return value

def map_offset(v, n):
    """A StoreMap offset. The export does not record the width of the offset
    numeral; this assumes the address width n. The exporter prints it unsigned,
    so it lies in [0, 2^n); Lean reduces it modulo 2^n (BitVec.ofInt n)."""
    return canonical_numeral(v, n)

MFILL_KEYS = {'op', 'sort', 'args', 'data'}

def fill_data(t, n):
    """The data of an mfill node as a Lean `List Byte` literal; checked as in
    import_export.fill_data (nonempty, shorter than 2^n, bytes 0..255)."""
    if set(t) != MFILL_KEYS or t['sort'] != 'memory': raise ValueError('invalid mfill node')
    data = t['data']
    if not isinstance(data, list) or not data: raise ValueError('mfill needs nonempty data')
    if len(data) >= 2**n: raise ValueError(f'mfill data of {len(data)} bytes does not fit {n}-bit addresses')
    if any(type(b) is not int or not 0 <= b < 256 for b in data): raise ValueError('mfill data byte outside 0..255')
    return '[' + ', '.join(str(b) for b in data) + ']'

# Export operator -> MapExpr constructor (as in import_export.py).
BV_BINARY = {'udiv':'udiv','sdiv':'sdiv','urem':'urem','srem':'srem','bvand':'bvAnd',
             'bvor':'bvOr','bvxor':'bvXor','shl':'shl','lshr':'lshr','ashr':'ashr'}
BV_COMPARE = {'ne':'ne','ule':'ule','ugt':'ugt','uge':'uge','slt':'slt','sle':'sle','sgt':'sgt','sge':'sge',
              'umul_no_overflow':'umulNoOverflow','smul_no_overflow':'smulNoOverflow',
              'smul_no_underflow':'smulNoUnderflow'}

def translate(data, bindings):
    if data.get('schema') != 1 or data.get('ainb') is not False:
        raise ValueError('expected schema 1 without A-INB assumptions')
    n = data['address_bits']
    if type(n) is not int or not 1 <= n <= 64:
        raise ValueError('invalid address width')
    definitions, memo, kinds = [], {}, set()
    def emit(t):
        key = json.dumps(t, sort_keys=True)
        if key in memo: return memo[key]
        op=t['op']; kinds.add(op)
        args=[emit(x) for x in t.get('args',[])]
        sort=t['sort']; bits=t.get('bits')
        if sort=='bv':
            if type(bits) is not int or bits<=0: raise ValueError('invalid BV width')
            ty=f'(.bv {bits})'
        elif sort in ('bool','memory'): ty='.'+sort
        else: raise ValueError(f'unsupported sort {sort}')
        def arity(k):
            if len(args)!=k: raise ValueError(f'bad arity for {op}')
        def bool_operands():
            if any(a.get('sort')!='bool' for a in t['args']) or sort!='bool': raise ValueError(f'{op} needs Boolean operands')
        def operand_width(i):
            a=t['args'][i]
            if a.get('sort')!='bv' or type(a.get('bits')) is not int: raise ValueError(f'{op} needs bit-vector operands')
            return a['bits']
        def bv(v,w):
            value = numeral(v)
            if not 0 <= value < 2**w: raise ValueError(f'numeral outside unsigned {w}-bit range')
            return f'(.core (.bv (BitVec.ofNat {w} {value})))'
        if op=='bv': arity(0); body=bv(t['value'],bits)
        elif op=='bool':
            arity(0)
            if type(t['value']) is not bool: raise ValueError('invalid bool')
            body=f'(.core (.bool {str(t["value"]).lower()}))'
        elif op=='var':
            arity(0); name=t['name']
            if name not in bindings: raise ValueError(f'missing input binding: {name}')
            value=bindings[name]
            if sort=='bv': body=bv(value,bits)
            elif sort=='memory':
                if not isinstance(value,dict) or 'default' not in value: raise ValueError('memory binding requires default and cells')
                cells = value.get('cells', {})
                if len(cells) != 2**n or {str(i) for i in range(2**n)} != set(cells):
                    raise ValueError('memory binding requires a complete explicit cell image')
                body=f'(.constMem {bv(value["default"],8)})'
                for a,v in sorted(value.get('cells',{}).items(),key=lambda p:int(p[0])):
                    body=f'(.store {body} {bv(a,n)} {bv(v,8)})'
            else: raise ValueError('boolean free variables not supported')
        elif op in ('add','sub','mul','concat'):
            # n-ary in the export; left-folded into the binary constructor
            if len(args)<2: raise ValueError('expected at least two operands')
            body=args[0]
            for a in args[1:]: body=f'(.{op} {body} {a})'
        elif op in ('and','or'):
            # n-ary Boolean connectives, left-folded into boolAnd/boolOr
            if len(args)<2: raise ValueError('expected at least two operands')
            bool_operands()
            name={'and':'boolAnd','or':'boolOr'}[op]
            body=args[0]
            for a in args[1:]: body=f'(.{name} {body} {a})'
        elif op=='not':
            arity(1); bool_operands(); body=f'(.boolNot {args[0]})'
        elif op=='implies':
            arity(2); bool_operands(); body=f'(.boolImpl {args[0]} {args[1]})'
        elif op in ('eq','ne') and len(args)==2 and t['args'][0].get('sort')=='bool':
            bool_operands(); body=f'(.{"boolEq" if op=="eq" else "boolNe"} {args[0]} {args[1]})'
        elif op in BV_BINARY or op in BV_COMPARE:
            arity(2); w=operand_width(0)
            if operand_width(1)!=w: raise ValueError(f'{op} operands differ in width')
            if op in BV_BINARY and (sort!='bv' or bits!=w): raise ValueError(f'invalid {op} result')
            if op in BV_COMPARE and sort!='bool': raise ValueError(f'invalid {op} result')
            body=f'(.{BV_BINARY.get(op) or BV_COMPARE[op]} {args[0]} {args[1]})'
        elif op in ('zext','sext'):
            arity(1); w=operand_width(0)
            if sort!='bv' or bits<w: raise ValueError(f'invalid {op} from {w} to {bits} bits')
            body=f'(.{op} {bits-w} {args[0]})'
        elif op in ('eq','ult','select','constMem','store','ite','mset','mcopy','mhavoc'):
            arity({'eq':2,'ult':2,'select':2,'constMem':1,'store':3,'ite':3,'mset':4,'mcopy':5,'mhavoc':4}[op])
            body=f'(.{op} '+ ' '.join(args)+')'
        elif op=='extract':
            arity(1); start=int(t['start']); length=int(t['length'])
            if start<0 or length<=0 or length!=bits or t['args'][0].get('sort')!='bv' or start+length>t['args'][0]['bits']: raise ValueError('invalid extract')
            body=f'(.extract {start} {length} {args[0]})'
        elif op in ('wselect','wstore'):
            arity(2 if op=='wselect' else 3)
            w=int(t['bytes']); alignment=int(t['alignment'])
            if not 0<w<=2**n or alignment<0: raise ValueError('invalid width/alignment')
            width=f'(⟨{w}, by decide, by decide⟩ : Width {n})'
            body=f'(.{op} {width} '+ ' '.join(args)+f' {alignment})'
        elif op=='mfill':
            # the erased form of a fill: MapExpr.mfill (import_export.fill_data)
            arity(2); body=f'(.mfill {args[0]} {args[1]} {fill_data(t, n)})'
        elif op=='smap':
            arity(2); entries='MapEntries.nil'
            for e in reversed(t['entries']):
                entries=f'(MapEntries.cons ({map_offset(e["offset"],n)}) {emit(e["value"])} {entries})'
            body=f'(.smap {args[0]} {args[1]} {entries})'
        else: raise ValueError(f'unsupported node {op}')
        name=f't{len(definitions)}'
        definitions.append(f'def {name} : MapExpr {n} {ty} := {body}')
        memo[key]=name
        return name
    roots=[emit(r['term']) for r in data['roots']]
    sides=[emit(t) for t in data['side']]
    probes=[(emit(p['memory']),emit(p['address']),int(p['bytes'])) for p in data.get('probes',[])]
    lines=['import SeaM.StoreMap.Recursive','open SeaM', 'set_option maxRecDepth 10000',
           'set_option maxHeartbeats 4000000',
           f'def env : Env {n} := fun s _ => match s with',
           '| .bool => panic! \"unbound Boolean variable\"','| .bv _ => panic! \"unbound bitvector variable\"','| .memory => fun _ => panic! \"unbound memory variable\"']
    lines+=definitions
    for i,(r,name) in enumerate(zip(data['roots'],roots)):
        if r['term']['sort']=='bv':
            lines.append(f'#eval IO.println ("result {i} " ++ toString ({name}.eval env).toNat)')
    for i,name in enumerate(sides):
        lines.append(f'#eval IO.println ("side {i} " ++ toString ({name}.eval env))')
    for i,(m,a,w) in enumerate(probes):
        if not 0<w<=2**n: raise ValueError('invalid probe width')
        lines.append(f'#eval IO.println ("probe {i} " ++ toString (readWide ({m}.eval env) ({a}.eval env) {w}).toNat)')
    return '\n'.join(lines)+'\n', sorted(kinds)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('export',type=Path);p.add_argument('bindings',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();text,kinds=translate(json.loads(a.export.read_text()),json.loads(a.bindings.read_text()))
    a.output.write_text(text);print(json.dumps({'constructors':kinds}))
