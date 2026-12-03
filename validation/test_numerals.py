#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Both importers read exported numerals in decimal or 0x hex and check the width:
`value` fields, and StoreMap offsets and segment bases in their canonical print."""
import sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import import_erased, import_export


def bv(value, bits):
    return {'op': 'bv', 'sort': 'bv', 'bits': bits, 'value': value}


def runners():
    yield import_export, lambda d: import_export.translate(dict(d, schema=2), {})
    yield import_erased, lambda d: import_erased.translate(dict(d, schema=1), {})


class Numerals(unittest.TestCase):
    def importers(self):
        return runners()

    def translate(self, value, bits):
        data = {'ainb': False, 'address_bits': 8, 'roots': [{'term': bv(value, bits)}],
                'side': [], 'probes': []}
        return [run(data)[0] for _, run in self.importers()]

    def test_decimal_and_hex_agree(self):
        for value in ('255', '0xff', '0xFF', 255):
            for text in self.translate(value, 8):
                self.assertIn('BitVec.ofNat 8 255)', text)
        top = 2**64 - 2
        for value in (str(top), hex(top)):
            for text in self.translate(value, 64):
                self.assertIn(f'BitVec.ofNat 64 {top})', text)

    def test_out_of_range_rejected(self):
        for value in ('256', '0x100', str(2**64), hex(2**64)):
            bits = 64 if 2**64 <= int(value, 0) else 8
            for _, run in self.importers():
                data = {'ainb': False, 'address_bits': 8,
                        'roots': [{'term': bv(value, bits)}], 'side': [], 'probes': []}
                with self.assertRaisesRegex(ValueError, 'outside unsigned'):
                    run(data)

    def test_malformed_rejected(self):
        for value in ('0x', '1e3', '-1', ' 1', 'ff', '0X10', '+1', '1_0', '\u0661', True, 1.0):
            for _, run in self.importers():
                data = {'ainb': False, 'address_bits': 8,
                        'roots': [{'term': bv(value, 8)}], 'side': [], 'probes': []}
                with self.assertRaisesRegex(ValueError, 'invalid numeral'):
                    run(data)


def smap(offset):
    """A StoreMap with one entry at `offset` over a constant memory and base 0."""
    memory = {'op': 'constMem', 'sort': 'memory', 'args': [bv('0', 8)]}
    return {'op': 'smap', 'sort': 'memory', 'args': [memory, bv('0', 64)],
            'entries': [{'offset': offset, 'value': bv('1', 8)}]}


class CanonicalNumerals(unittest.TestCase):
    """`offset` and `fixed` must be spelled as the exporter prints an unsigned
    numeral: decimal below 65535, else 0x and lowercase hex without leading zeros."""
    readers = (import_export.canonical_numeral, import_erased.canonical_numeral)

    def test_canonical_accepted(self):
        for read in self.readers:
            for text, value in (('0', 0), ('7', 7), ('65534', 65534), ('0xffff', 65535),
                                ('0x10000', 65536), ('0x11170', 70000),
                                ('0xffffffffffffffff', 2**64 - 1)):
                self.assertEqual(read(text, 64), value)

    def test_malformed_rejected(self):
        for read in self.readers:
            for text in ('', '-', '0x', '0x-', '-0x10', '0X10', '+1', '--1', '0x--1', ' 1', '1 ',
                         '1.0', '1e3', 'ff', '0xg', '1_0', '\u0661', '-1', '-0', '0x-0', '0x-11170',
                         '0x-8000000000000000', '0xFFFF', True, 1.0, None, 3, -3):
                with self.assertRaisesRegex(ValueError, 'invalid numeral'):
                    read(text, 64)

    def test_noncanonical_rejected(self):
        for read in self.readers:
            for text in ('0x1', '0xfffe', '70000', '65535', '007', '0x00ff', '0x0'):
                with self.assertRaisesRegex(ValueError, 'noncanonical numeral'):
                    read(text, 64)

    def test_out_of_range_rejected(self):
        for read in self.readers:
            for text, n in (('256', 8), ('0x10000', 16), (hex(2**64), 64)):
                with self.assertRaisesRegex(ValueError, 'outside unsigned'):
                    read(text, n)

    def translate(self, offset):
        data = {'ainb': False, 'address_bits': 64, 'roots': [{'term': smap(offset)}],
                'side': [], 'probes': []}
        yield import_export.translate(dict(data, schema=2), {})[0], 'Entries.cons'
        yield import_erased.translate(dict(data, schema=1), {})[0], 'MapEntries.cons'

    def test_map_offsets(self):
        # Offsets as the 64-bit storemap fixture exports them (-1 arrives unsigned).
        for offset, value in (('1', 1), ('0x11170', 70000), ('0xffffffffffffffff', 2**64 - 1)):
            for text, cons in self.translate(offset):
                self.assertIn(f'({cons} ({value}) ', text)

    def test_map_offset_rejected(self):
        # An offset is an unsigned numeral of the address width: [0, 2^n).
        for offset, reason in ((hex(2**64), 'outside unsigned'), ('-1', 'invalid numeral'),
                               ('0x-11170', 'invalid numeral'), ('70000', 'noncanonical numeral')):
            for _, run in runners():
                data = {'ainb': False, 'address_bits': 64, 'roots': [{'term': smap(offset)}],
                        'side': [], 'probes': []}
                with self.assertRaisesRegex(ValueError, reason):
                    run(data)


class MemoryImages(unittest.TestCase):
    def test_wide_memory_binding_refused(self):
        # A memory input lists every cell; above 16 bits the importer refuses it
        # before enumerating 2^n addresses.
        memory = {'op': 'var', 'sort': 'memory', 'name': 'm'}
        data = {'schema': 2, 'ainb': False, 'address_bits': 17, 'roots': [{'term': memory}],
                'side': [], 'probes': []}
        with self.assertRaisesRegex(ValueError, 'needs all 2\\^17 cells'):
            import_export.translate(data, {'m': {'default': 0, 'cells': {}}})

if __name__ == '__main__':
    unittest.main()
