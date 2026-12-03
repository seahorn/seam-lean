#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The fuzz oracle's class of a --seam-check run (fuzz/oracle.py): at sea-mlir
15538fc exit 5 is an invalid rewrite or a premise-false firing."""
import sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / 'fuzz'))
import oracle


class SeamCheckClass(unittest.TestCase):
    def test_classes(self):
        c = oracle.seam_check_class
        self.assertEqual(c(0, ''), 'valid')
        self.assertEqual(c(5, 'seam-check-invalid: id=1 rules=r'), 'invalid')
        self.assertEqual(c(5, 'seam-check-premise-false: id=2 rules=r'), 'premise-false')
        self.assertEqual(c(5, 'seam-check-premise-false: id=2\nseam-check-invalid: id=1'),
                         'premise-false+invalid')
        self.assertEqual(c(3, ''), 'exit3')


if __name__ == '__main__':
    unittest.main()
