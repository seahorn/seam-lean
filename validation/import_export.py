#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Import sea-seam-export raw SeaM into pointer-sorted Term semantics.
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

# Widest address space for which a memory input may list its complete image.
MEMORY_IMAGE_BITS = 16

def canonical_numeral(v, n):
    """An unsigned n-bit numeral spelled exactly as the exporter prints it
    (ExprOpCore.hh, TerminalTrait<mpz_class>::print): decimal below 65535, else
    0x and lowercase hex digits without leading zeros. Any other spelling fails."""
    if not isinstance(v, str) or not re.fullmatch(r'[0-9]+|0x[0-9a-f]+', v): raise ValueError('invalid numeral')
    value = int(v, 16) if v.startswith('0x') else int(v)
    if v != (hex(value) if value >= 65535 else str(value)): raise ValueError(f'noncanonical numeral {v!r}')
    if value >= 2**n: raise ValueError(f'numeral outside unsigned {n}-bit range')
    return value

# Schema 5 (the PTR_SEGMENT export) adds the pointer leaf
#   {"op": "segment", "sort": "ptr", "bits": n, "name": "obj.<k>", "addr": a}
# and drops the layout equations ADDR(obj.k) = a from `side`. The importer
# erases a segment to its twin constant obj.k (the same `.var .ptr` atom as a
# schema-3 `var obj.k`) and rebuilds one layout fact per distinct segment.
SEGMENT_KEYS = {'op', 'sort', 'bits', 'name', 'addr'}

def segment_address(t, n):
    """The (name, address) of a schema-5 segment node of an n-bit export.
    `addr` is printed like any numeral (canonical_numeral) and lies in [0, 2^n)."""
    if set(t) != SEGMENT_KEYS or t['sort'] != 'ptr': raise ValueError('invalid segment node')
    if type(t['bits']) is not int or t['bits'] != n: raise ValueError('segment width differs from the address width')
    if not isinstance(t['name'], str) or not t['name']: raise ValueError('invalid segment name')
    return t['name'], canonical_numeral(t['addr'], n)

def record_segment(segments, name, addr):
    """Record a segment address; one name has one address in an export."""
    if segments.setdefault(name, addr) != addr: raise ValueError(f'segment {name} has two addresses')

def collect_segments(x, n, segments=None):
    """The segment addresses anywhere in the JSON value x, by name, checked as above."""
    segments = {} if segments is None else segments
    if isinstance(x, dict):
        if x.get('op') == 'segment': record_segment(segments, *segment_address(x, n))
        for v in x.values(): collect_segments(v, n, segments)
    elif isinstance(x, list):
        for v in x: collect_segments(v, n, segments)
    return segments

def map_offset(v, n):
    """A StoreMap offset. The export does not record the width of the offset
    numeral; this assumes the address width n. The exporter prints it unsigned,
    so it lies in [0, 2^n); Lean reduces it modulo 2^n (BitVec.ofInt n)."""
    return canonical_numeral(v, n)

MFILL_KEYS = {'op', 'sort', 'args', 'data'}

def fill_data(t, n):
    """The data of an mfill node, {op: mfill, sort: memory, args: [memory, dst], data:
    [b0, b1, ...]} (sea-mlir cfe9cc3, tools/sea-seam-export/sea-seam-export.cpp:458-473), as a
    Lean `List Byte` literal. Its length is the term's: the op verifier gives 0 < length < 2^n
    (sea::verifyMemFillData), and each byte is an integer 0..255. Anything else fails."""
    if set(t) != MFILL_KEYS or t['sort'] != 'memory': raise ValueError('invalid mfill node')
    data = t['data']
    if not isinstance(data, list) or not data: raise ValueError('mfill needs nonempty data')
    if len(data) >= 2**n: raise ValueError(f'mfill data of {len(data)} bytes does not fit {n}-bit addresses')
    if any(type(b) is not int or not 0 <= b < 256 for b in data): raise ValueError('mfill data byte outside 0..255')
    return '[' + ', '.join(str(b) for b in data) + ']'

# Export operator -> Term constructor. Every operator has its own constructor;
# none is lowered into others. `eq` and `ne` with Boolean operands are boolEq
# and boolNe; no producer is known to emit them. `implies` is boolImpl; the
# exporter at sea-mlir 0997b89 does not emit it. The multiplication overflow
# predicates are z3's (sea-mlir include/sea/Expr/ExprOverflow.hh:17-25 at cfe9cc3).
BV_BINARY = {'udiv':'udiv','sdiv':'sdiv','urem':'urem','srem':'srem','bvand':'bvAnd',
             'bvor':'bvOr','bvxor':'bvXor','shl':'shl','lshr':'lshr','ashr':'ashr'}
BV_COMPARE = {'ne':'ne','ule':'ule','ugt':'ugt','uge':'uge','slt':'slt','sle':'sle','sgt':'sgt','sge':'sge',
              'umul_no_overflow':'umulNoOverflow','smul_no_overflow':'smulNoOverflow',
              'smul_no_underflow':'smulNoUnderflow'}
BOOL_OPS = {'and':'boolAnd','or':'boolOr'}

class TermEmitter:
    """Translates exported terms into shared Lean definitions `t<i>`, memoized
    by structure. Variables are numbered per sort in order of first use. With
    bindings=None the variables stay symbolic: no input value is required, and
    `symbols` records None as the value. With segments=True (schema 5) a
    segment node becomes its twin's `var` atom; `segments` maps each segment
    name to its address in order of first use."""
    def __init__(self, n, bindings=None, *, segments=False):
        self.n=n; self.bindings=bindings; self.accepts_segments=segments
        self.definitions, self.memo, self.kinds = [], {}, set()
        self.symbols, self.next_id, self.segments = {}, {}, {}
    def emit(self, t):
        n=self.n; emit=self.emit
        if t.get('op')=='segment' and self.accepts_segments:
            # Checked at every occurrence, before the memo: one address per name.
            name,addr=segment_address(t,n); record_segment(self.segments,name,addr)
            self.kinds.add('segment')
            return emit({'op':'var','sort':'ptr','bits':n,'name':name})
        key = json.dumps(t, sort_keys=True)
        if key in self.memo: return self.memo[key]
        op=t['op']; self.kinds.add(op)
        args=[emit(x) for x in t.get('args',[])]
        sort=t['sort']; bits=t.get('bits')
        if sort=='bv':
            if type(bits) is not int or bits<=0: raise ValueError('invalid BV width')
            ty=f'(.bv {bits})'
        elif sort in ('bool','memory','ptr'):
            if sort=='ptr' and bits != n: raise ValueError('pointer address width mismatch')
            ty='.'+sort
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
            return f'(.bv (BitVec.ofNat {w} {value}))'
        if op=='bv': arity(0); body=bv(t['value'],bits)
        elif op=='bool':
            arity(0)
            if type(t['value']) is not bool: raise ValueError('invalid bool')
            body=f'(.bool {str(t["value"]).lower()})'
        elif op=='var':
            arity(0); name=t['name']
            if self.bindings is None: value=None
            elif name not in self.bindings: raise ValueError(f'missing input binding: {name}')
            else: value=self.bindings[name]
            tag=(sort,bits if sort=='bv' else None)
            if name in self.symbols and self.symbols[name][0]!=tag: raise ValueError('symbol name collision')
            if name not in self.symbols:
                slot=self.next_id.get(tag,0); self.next_id[tag]=slot+1
                self.symbols[name]=(tag,slot,value)
            body=f'(.var {ty} {self.symbols[name][1]})'
        elif op in ('add','sub','mul','concat'):
            # n-ary in the export; left-folded into the binary constructor
            if len(args)<2: raise ValueError('expected at least two operands')
            body=args[0]
            for a in args[1:]: body=f'(.{op} {body} {a})'
        elif op in ('and','or'):
            # n-ary Boolean connectives, left-folded into boolAnd/boolOr
            if len(args)<2: raise ValueError('expected at least two operands')
            bool_operands()
            body=args[0]
            for a in args[1:]: body=f'(.{BOOL_OPS[op]} {body} {a})'
        elif op=='not':
            arity(1); bool_operands(); body=f'(.boolNot {args[0]})'
        elif op=='implies':
            arity(2); bool_operands(); body=f'(.boolImpl {args[0]} {args[1]})'
        elif op in ('eq','ne') and len(args)==2 and t['args'][0].get('sort')=='bool':
            # Boolean equality and inequality: their own constructors
            bool_operands(); body=f'(.{"boolEq" if op=="eq" else "boolNe"} {args[0]} {args[1]})'
        elif op in BV_BINARY or op in BV_COMPARE:
            # same-width bit-vector operands; the result is a bit-vector of
            # that width (BV_BINARY) or a Boolean (BV_COMPARE)
            arity(2); w=operand_width(0)
            if operand_width(1)!=w: raise ValueError(f'{op} operands differ in width')
            if op in BV_BINARY and (sort!='bv' or bits!=w): raise ValueError(f'invalid {op} result')
            if op in BV_COMPARE and sort!='bool': raise ValueError(f'invalid {op} result')
            name=BV_BINARY.get(op) or BV_COMPARE[op]
            body=f'(.{name} {args[0]} {args[1]})'
        elif op in ('zext','sext'):
            # widen by k = result width - operand width bits (k = 0 allowed)
            arity(1); w=operand_width(0)
            if sort!='bv' or bits<w: raise ValueError(f'invalid {op} from {w} to {bits} bits')
            body=f'(.{op} {bits-w} {args[0]})'
        elif op in ('eq','ult','select','constMem','store','ite','mset','mcopy','mhavoc','addr','toInt','toBits','fromInt','fromBits','diff','ptrEq','unitOverlap'):
            arity({'eq':2,'ult':2,'select':2,'constMem':1,'store':3,'ite':3,'mset':4,'mcopy':5,'mhavoc':4,'addr':1,'toInt':1,'toBits':1,'fromInt':1,'fromBits':1,'diff':2,'ptrEq':2,'unitOverlap':2}[op])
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
            arity(2); body=f'(.mfill {args[0]} {args[1]} {fill_data(t, n)})'
        elif op=='smap':
            arity(2); entries='Entries.nil'
            for e in reversed(t['entries']):
                entries=f'(Entries.cons ({map_offset(e["offset"],n)}) {emit(e["value"])} {entries})'
            body=f'(.smap {args[0]} {args[1]} {entries})'
        elif op in ('index','offset'):
            arity(1 if op=='index' else 0)
            indices='Indices.nil'
            for index in reversed(t['indices']):
                indices=f'(Indices.cons {emit(index["value"])} ({int(index["stride"])}) {indices})'
            c,k=int(t['constant']),int(t['byte_offset'])
            if op=='index':
                if t['flag'] not in ('plain','nusw','nuw'): raise ValueError('invalid flag')
                body=f'(.index {args[0]} {indices} ({c}) ({k}) .{t["flag"]})'
            else: body=f'(.offset {indices} ({c}) ({k}))'
        else: raise ValueError(f'unsupported node {op}')
        name=f't{len(self.definitions)}'
        self.definitions.append(f'def {name} : Term {n} {ty} := {body}')
        self.memo[key]=name
        return name

def translate(data, bindings, *, firing=None, definitions_only=False, schema=2):
    # The maintained exporter's schema 3 renamed the premise values and the
    # sea_vc flags; its terms are those of schema 2. The pointer lane passes
    # schema=3. The default stays 2 so that the companion importer's schema 3,
    # a different format, is still rejected here. Schema 5 is schema 3 with
    # segment nodes (see segment_address) and must be asked for as well.
    # Schema 4 (a CFG envelope) is not accepted here.
    if schema not in (2, 3, 5): raise ValueError('unsupported raw schema')
    if data.get('schema') != schema or data.get('ainb') is not False:
        raise ValueError(f'expected schema {schema} without A-INB assumptions')
    n = data['address_bits']
    if type(n) is not int or not 1 <= n <= 64:
        raise ValueError('invalid address width')
    em=TermEmitter(n, bindings, segments=schema==5); emit=em.emit
    definitions, kinds, symbols = em.definitions, em.kinds, em.symbols
    roots=[emit(r['term']) for r in data['roots']]
    sides=[emit(t) for t in data['side']]
    probes=[(emit(p['memory']),emit(p['address']),int(p['bytes'])) for p in data.get('probes',[])]
    # Preserve whole-export variable numbering before translating firing sides.
    firing_sides = [emit(firing[k]) for k in ('lhs', 'rhs')] if firing is not None else []
    def unsigned(value,bits):
        if isinstance(value,bool) or not isinstance(value,(str,int)): raise ValueError('invalid input numeral')
        value=int(value)
        if not 0<=value<2**bits: raise ValueError('input outside declared width')
        return value
    lines=['import SeaM.Pointer.Syntax','open SeaM SeaM.Pointer',
           'set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']
    branches={'bool':[],'bv':[],'ptr':[],'memory':[]}
    for name,((sort,bits),slot,value) in symbols.items():
        if sort in ('bv','ptr'):
            val=unsigned(value,bits if sort=='bv' else n)
            if sort=='ptr': branches[sort].append((f'name = {slot}',f'fromRaw (BitVec.ofNat {n} {val})'))
            else: branches[sort].append((f'bits = {bits} ∧ name = {slot}',f'BitVec.ofNat bits {val}'))
        elif sort=='memory':
            if not isinstance(value,dict): raise ValueError('invalid memory binding')
            if n>MEMORY_IMAGE_BITS: raise ValueError(f'memory source needs all 2^{n} cells; images stop at {MEMORY_IMAGE_BITS} bits')
            cells=value.get('cells',{})
            if set(cells)!={str(i) for i in range(2**n)}: raise ValueError('incomplete memory image')
            nums=', '.join(str(unsigned(cells[str(i)],8)) for i in range(2**n))
            lines.append(f'def mem{slot} : Memory {n} := fun a => BitVec.ofNat 8 ((#[{nums}] : Array Nat)[a.toNat]!)')
            branches[sort].append((f'name = {slot}',f'mem{slot}'))
        elif sort=='bool':
            if type(value) is not bool: raise ValueError('invalid Boolean source binding')
            branches[sort].append((f'name = {slot}',str(value).lower()))
        else: raise ValueError('unsupported source binding')
    lines.append(f'def env : Environment {n}')
    for sort in ('bool','bv','ptr','memory'):
        pat='.bv bits' if sort=='bv' else '.'+sort
        fallback={'bool':'panic! "unbound Bool"','bv':'panic! "unbound BV"',
                  'ptr':'fromRaw (panic! "unbound pointer")','memory':'fun _ => panic! "unbound memory"'}[sort]
        body=fallback
        for cond,val in reversed(branches[sort]): body=f'if {cond} then {val} else {body}'
        if not branches[sort]: pat='.bv _' if sort=='bv' else pat
        binder='name' if branches[sort] else '_'
        lines.append(f'  | {pat}, {binder} => {body}')
    lines+=definitions
    if schema==5:
        # The layout facts, kept apart from the sides: a consumer conjoins
        # `layouts` (a firing that names LAYOUT) or leaves the twins free.
        # Each is the term of View.layoutFact, so layoutFact_holds and
        # placed_of_models apply to it as stated.
        lines.insert(1,'import SeaM.Pointer.Decide.LayoutQuery')
        layouts=[]
        for i,(name,addr) in enumerate(em.segments.items()):
            lines.append(f'def layout{i} : Term {n} .bool := View.layoutFact {symbols[name][1]} (BitVec.ofNat {n} {addr})')
            layouts.append(f'layout{i}')
        lines.append(f'def layouts : List (Term {n} .bool) := [{", ".join(layouts)}]')
    if definitions_only:
        # Schema-3 composition reuses this translator and its single scalar
        # environment. Aliases are stable root indices, not parsed Lean text.
        lines += [f'def importedRoot{i} := {name}' for i,name in enumerate(roots)]
        return '\n'.join(lines)+'\n', sorted(kinds)
    if firing_sides:
        lines += [f'def lhsJson := {firing_sides[0]}', f'def rhsJson := {firing_sides[1]}']
    for i,(r,name) in enumerate(zip(data['roots'],roots)):
        if r['term']['sort'] in ('bv','ptr'):
            obs='.addr' if r['term']['sort']=='ptr' else ''
            lines.append(f'#eval IO.println ("result {i} " ++ toString (({name}.eval env){obs}).toNat)')
            lines.append(f'#eval IO.println ("model_erased {i} " ++ toString ({name}.erase.eval (eraseEnv env)).toNat)')
            lines.append(f'#eval IO.println ("compiled {i} " ++ toString ({name}.erase.expand.lower.eval (eraseEnv env)).toNat)')
    for i,name in enumerate(sides):
        lines.append(f'#eval IO.println ("side {i} " ++ toString ({name}.eval env))')
    for i in range(len(em.segments) if schema==5 else 0):
        lines.append(f'#eval IO.println ("layout {i} " ++ toString (layout{i}.eval env))')
    for i,(m,a,w) in enumerate(probes):
        if not 0<w<=2**n: raise ValueError('invalid probe width')
        lines.append(f'#eval IO.println ("probe {i} " ++ toString (readWide ({m}.eval env) ({a}.eval env).addr {w}).toNat)')
    return '\n'.join(lines)+'\n', sorted(kinds)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('export',type=Path);p.add_argument('bindings',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();text,kinds=translate(json.loads(a.export.read_text()),json.loads(a.bindings.read_text()))
    a.output.write_text(text);print(json.dumps({'constructors':kinds}))
