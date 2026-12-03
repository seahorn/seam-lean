# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Single source of truth for conformance inputs, address widths and lane selection."""
import os
from run import ROOT,LANES
# Each case is (fixture, inputs, address width in bits).
cases=[]
for a,b,v in [(0,0,0),(0,1,255),(255,255,128),(3,3,99),(3,4,99)]:
 cases.append((ROOT/'cases/byte-select.mlir',f'0={a},1={b},2={v}',8))
for a,v in [(0,0),(1,4294967295),(253,305419896),(254,2147483649),(255,16909060)]:
 cases.append((ROOT/'cases/wide-wrap.mlir',f'0={a},2={v}',8))
for a,b,n in [(0,1,0),(0,1,3),(1,0,3),(254,255,3),(255,0,3),(8,20,5)]:
 cells=','.join(f'{site}@{k}={(k*17+site)%256}' for site in [3,5] for k in range(256))
 cases.append((ROOT/'cases/ranges.mlir',f'0={a},1={b},2=77,4={n},'+cells,8))
for v in [0,77,255]:cases.append((ROOT/'cases/storemap.mlir',f'2={v}',8))
for x in [77,78]:
 cells=','.join(f'3@{a}={x if a==254 else 91 if a==0 else 0}' for a in range(256))
 cases.append((ROOT/'cases/memory-condition.mlir',f'0=254,1=0,2=77,'+cells,8))
for a in [0,255]:cases.append((ROOT/'cases/load-overwrite.mlir',f'0={a},2=99',8))
# New pointer fixtures are appended without changing the historical suite.
for case,inputs in [('pointer-ops','0=3,1=4'),('pointer-ops','0=255,1=0'),
                    ('pointer-load','0=9'),('pointer-load','0=255')]:
 cases.append((ROOT/'pointer/cases'/f'{case}.mlir',inputs,8))

# A 64-bit sample, appended after the 8-bit suite so that its indices stay put.
# The fixtures are the 8-bit ones at 64 bits, apart from storemap, whose segment
# base and offsets are large enough for the exporter to print them in hex
# (0x10000, 0x11170, and -1 as 0xffffffffffffffff). Inputs without a memory
# source only: a memory input needs all 2^64 cells. The values include 0, 1,
# 2^64-1, and values from 65535 on, which the exporter prints in hex.
TOP=2**64-1
for a,b,v in [(0,0,0),(TOP,TOP,255),(TOP,0,7),(65535,65536,99)]:
 cases.append((ROOT/'pointer/cases64/byte-select.mlir',f'0={a},1={b},2={v}',64))
for v in [0,255]:cases.append((ROOT/'pointer/cases64/storemap.mlir',f'2={v}',64))
for p,i in [(3,4),(TOP,0),(65535,2**63),(1,TOP)]:
 cases.append((ROOT/'pointer/cases64/pointer-ops.mlir',f'0={p},1={i}',64))
for p in [9,TOP,65536]:
 cases.append((ROOT/'pointer/cases64/pointer-load.mlir',f'0={p}',64))

# Scalar operator fixtures, appended after the 64-bit sample so that the indices
# above stay put: the export's division, remainder, shift, bitwise, compare and
# extension operators; the Boolean not/and/or the seam lanes make from i1
# selects; and the multiplication overflow predicates. Inputs include a zero
# divisor, INT_MIN / -1 and INT_MIN * -1 (128, 255), shift amounts at and
# above the width, max * max and 0.
for x,y in [(128,255),(7,0),(200,9),(255,8),(5,3)]:
 cases.append((ROOT/'pointer/cases/scalar-ops.mlir',f'0={x},1={y}',8))
for x,y in [(3,4),(4,3),(5,5)]:
 cases.append((ROOT/'pointer/cases/bool-ops.mlir',f'0={x},1={y}',8))
for x,y in [(0,255),(255,255),(128,255),(16,16),(127,2),(5,3)]:
 cases.append((ROOT/'pointer/cases/mul-overflow.mlir',f'0={x},1={y}',8))

# Fixtures the exporter at the pin (conformance/pin.json) refuses, with the
# diagnostic id of the refusal. Their runs are planned skips; the suite checks
# that the refusal holds. With SEAM_EXPORT_NODES=1 they run instead, against an
# exporter that has the nodes. Up to the pin 0997b89 these were scalar-ops (no
# node for udiv, slt, ...: validation.export) and mul-overflow (sea.umulo not
# encoded: vc.intrinsic); the exporter at cfe9cc3 has both, so none is left.
PAST_PIN={}
RUN_PAST_PIN=os.environ.get('SEAM_EXPORT_NODES')=='1'

# Lanes whose exporter refuses a multi-byte access (vc.wide-access), per fixture
# and width. Those runs are planned skips; the suite checks that the refusal
# holds. The byte-access lanes refuse the wide-wrap accesses at 8 bits; at 64
# bits a stored pointer takes 8 bytes, which the byte-access lanes and the
# plain lane refuse.
BYTE_LANES=('seam-inb0','seam-inb0-pull-concat')
REFUSED={('wide-wrap',8):BYTE_LANES,('pointer-load',64):BYTE_LANES+('plain',)}
# Plain OpSem runs on an explicit fixture allowlist (see README).
PLAIN=('byte-select','pointer-ops','pointer-load','scalar-ops','bool-ops','mul-overflow')

def refusal(case,lane,bits):
    """The diagnostic id the exporter refuses this run with, or None."""
    if lane in REFUSED.get((case.stem,bits),()):
        return 'vc.wide-access'
    if case.stem in PAST_PIN and not RUN_PAST_PIN:
        return PAST_PIN[case.stem]
    return None

def plan():
    for i,(case,inputs,bits) in enumerate(cases):
        for lane in LANES:
            if lane=='plain' and case.stem not in PLAIN:
                continue
            yield i,case,inputs,lane,bits,refusal(case,lane,bits) is not None

def planned_runs():
    for i,case,inputs,lane,bits,skip in plan():
        if not skip:yield i,case,inputs,lane,bits

def planned_skips():
    for i,case,inputs,lane,bits,skip in plan():
        if skip:yield i,case,inputs,lane,bits

def run_directory(i,case,lane):
    """Results of one planned run, under results/pointer (the index is unique)."""
    return ROOT/'results/pointer'/f'{i:02}-{case.stem}-{lane}'
