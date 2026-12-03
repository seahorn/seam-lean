# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Gap marks on sites (sites.json `gap`).

A mapped site may carry `gap`: a non-empty one-line reason that the theorems it
cites cover the C++ decision only in part, so the site stays mapped but is
counted and shown as having a gap. Fail closed: an empty or non-string `gap`,
or one on a site that is not mapped, is an error.
"""


def check(key, e, mapped):
    """The error for a malformed `gap` of site `key` (entry `e`), or None."""
    if 'gap' not in e:
        return None
    g = e['gap']
    if not isinstance(g, str) or not g.strip():
        return f'site with an empty gap: {key}'
    if '\n' in g.strip():
        return f'site gap must be one line: {key}'
    if not mapped:
        return f'site gap on a site that is not mapped: {key}'
    return None


def has(e):
    return isinstance(e, dict) and 'gap' in e
