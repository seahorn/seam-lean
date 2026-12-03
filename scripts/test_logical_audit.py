# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Regression checks for omissions and misplaced comments found in audit review."""
from html.parser import HTMLParser
import re
import unittest

from build_logical_audit import ROOT, build, declarations, mask_comments


class Catalog(HTMLParser):
    def __init__(self, source):
        super().__init__()
        self.cards = []
        self.current = None
        self.links = []
        self.ids = set()
        self.feed(source)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'article':
            self.current = ''
        if tag == 'a':
            self.links.append(attrs['href'])
        if 'id' in attrs:
            self.ids.add(attrs['id'])

    def handle_data(self, data):
        if self.current is not None:
            self.current += data

    def handle_endtag(self, tag):
        if tag == 'article':
            self.cards.append(self.current)
            self.current = None


class AuditRegression(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source, cls.counts = build()
        cls.catalog = Catalog(source)

    def test_complete_expr_ast(self):
        expr = next(d[2] for d in declarations('Core/Syntax.lean') if d[1] == 'Expr')
        names = re.findall(r'^  \| (\w+)', expr, re.M)
        self.assertEqual(names, ['var', 'bool', 'bv', 'ite', 'eq', 'ult',
            'add', 'sub', 'mul', 'extract', 'concat', 'cast', 'constMem',
            'select', 'store', 'wselect', 'wstore', 'awselect', 'awstore'])

    def test_constructor_comments_belong_to_following_card(self):
        cards = self.catalog.cards
        strict = next(c for c in cards if c.startswith('RuleStep.byteInStrict-width'))
        self.assertIn('Strict-width builder', strict)
        self.assertNotIn('Full-circle-aware builder', strict)
        fixed = next(c for c in cards if c.startswith('RuleStep.byteInFixed'))
        self.assertIn('Full-circle-aware builder', fixed)
        pack = next(c for c in cards if c.startswith('RangeRule.packIte'))
        view = next(c for c in cards if c.startswith('RangeRule.viewSub'))
        self.assertNotIn('view decomposition', pack)
        self.assertIn('view decomposition', view)

    def test_counts_links_and_no_duplicate_syntax(self):
        self.assertEqual(self.counts, {'RuleStep': 21, 'RangeRule': 9, 'SMapRule': 11})
        self.assertEqual(sum(c.startswith('ExprCore/Syntax.lean:') for c in self.catalog.cards), 1)
        for link in self.catalog.links:
            if link.startswith('#'):
                self.assertIn(link[1:], self.catalog.ids)
            else:
                self.assertTrue((ROOT / 'docs' / link).exists(), link)

    def test_nested_comments_preserve_source_positions(self):
        text = 'x /- outer /- inner -/ end -/ y\n-- line\nz'
        masked = mask_comments(text)
        self.assertEqual(len(masked), len(text))
        self.assertEqual(masked.split(), ['x', 'y', 'z'])
        self.assertEqual([i for i, c in enumerate(text) if c == '\n'],
                         [i for i, c in enumerate(masked) if c == '\n'])


if __name__ == '__main__':
    unittest.main()
