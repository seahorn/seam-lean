#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import json,subprocess
from run import ROOT,BIN,FIRING_LANES,run
from cases import planned_runs,planned_skips,refusal,run_directory

def main():
    reports=[]
    for i,case,inputs,lane,bits in planned_runs():
        report=run(case,inputs,run_directory(i,case,lane),lane,address_bits=bits)
        report['case_index']=i;report['address_bits']=bits
        reports.append(report)
        print(f'{len(reports)}: {case.name} bits={bits} lane={lane} pass',flush=True)
    skips=[]
    for i,case,inputs,lane,bits in planned_skips():
        # A planned skip must still be refused by the exporter, for the planned reason,
        # with the arguments a run of that lane would pass.
        args=[str(BIN/'sea-seam-export'),str(case),f'--address-bits={bits}',f'--lane={lane}']
        if lane in FIRING_LANES:args.append('--firings')
        p=subprocess.run(args,text=True,capture_output=True,timeout=180)
        reason=refusal(case,lane,bits)
        if p.returncode!=1 or p.stdout or f'[{reason}]' not in p.stderr:
            raise RuntimeError(f'planned skip {case.name} bits={bits} lane={lane} was not refused ({reason})')
        skips.append({'case_index':i,'case':case.name,'address_bits':bits,'lane':lane,'refused':reason})
        print(f'skip: {case.name} bits={bits} lane={lane} refused ({reason})',flush=True)
    widths=sorted({r['address_bits'] for r in reports})
    summary={'runs':len(reports),'observations':sum(r['observations'] for r in reports),
        'nonconstant_observations':sum(r['nonconstant_observations'] for r in reports),
        'memory_probes':sum(r['memory_probes'] for r in reports),
        'runs_by_address_bits':{str(w):sum(r['address_bits']==w for r in reports) for w in widths},
        'constructors':sorted({c for r in reports for c in r['constructors']}),
        'planned_skips':skips,'reports':reports}
    (ROOT/'results/pointer/summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k!='reports'},indent=2))

if __name__=='__main__':main()
