# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Count observed trail events. This validates envelopes, not rule semantics."""
from collections import Counter

def summarize_firings(data,status):
    records=data.get('firings');reported=data.get('firings_unexpressible')
    if not isinstance(records,list) or type(reported) is not int or reported<0:
        raise ValueError('invalid firing envelope')
    seen=set();observed=Counter();expressible=Counter();missing=0
    for record in records:
        ident=record.get('id');rules=record.get('rules')
        if type(ident) is not int or ident<0 or ident in seen:
            raise ValueError('invalid/duplicate firing id')
        seen.add(ident)
        if not isinstance(rules,list) or not rules or any(not isinstance(r,str) or not r for r in rules):
            raise ValueError('invalid firing rules')
        observed[rules[0]]+=1
        if 'unexpressible' in record:
            if not isinstance(record['unexpressible'],str) or not record['unexpressible']:
                raise ValueError('invalid unexpressible reason')
            missing+=1
        else:
            if any(not isinstance(record.get(k),dict) for k in ('lhs','rhs','premise')):
                raise ValueError('missing firing terms')
            expressible[rules[0]]+=1
    if reported!=missing or status!=(3 if missing else 0):
        raise ValueError('firing count/status mismatch')
    return {'rule_firings_observed':dict(sorted(observed.items())),
            'expressible_rule_firings':dict(sorted(expressible.items())),
            'firings_unexpressible':missing}
