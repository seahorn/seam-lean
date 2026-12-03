# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The OR importer must preserve truth tables and match the grouping AST."""
import itertools
from pathlib import Path
import subprocess
import tempfile
import unittest
from import_export import translate

ROOT = Path(__file__).resolve().parents[1]

class ImportOrTest(unittest.TestCase):
    def test_three_guard_shape_and_truth_table(self):
        chunks = ['import SeaM.Pointer.Grouping', 'open SeaM SeaM.Pointer']
        for i, values in enumerate(itertools.product((False, True), repeat=3)):
            term = dict(op='or', sort='bool', args=[dict(op='bool', sort='bool', value=v) for v in values])
            data = dict(schema=2, ainb=False, address_bits=8, roots=[], side=[])
            source, _ = translate(data, {}, firing=dict(lhs=term, rhs=term))
            chunks += [f'namespace Case{i}']
            chunks += [line for line in source.splitlines() if not line.startswith(('import ', 'open '))]
            guards = ', '.join(f'.bool {str(v).lower()}' for v in values)
            chunks += [f'example : lhsJson = Term.anyGuard [{guards}] := rfl',
                       f'example : lhsJson.eval (fun | .bool, _ => false | .bv _, _ => 0 | .ptr, _ => fromRaw 0 | .memory, _ => fun _ => 0) = {str(any(values)).lower()} := by decide',
                       f'end Case{i}']
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/'Or.lean'
            path.write_text('\n'.join(chunks)+'\n')
            p = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(p.returncode, 0, p.stdout+p.stderr)

if __name__ == '__main__':
    unittest.main()
