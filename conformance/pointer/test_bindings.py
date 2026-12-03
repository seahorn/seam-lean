# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Input bindings at the address widths of the suite: segment bases in the exporter's
numeral forms, and the refusal of memory inputs that need a complete wide image."""
import unittest
from run import bindings_for, split_inputs

def ptr(n,name='slot'):return {'op':'var','sort':'ptr','bits':n,'name':name}
def literal(n,text):
    return {'op':'fromInt','sort':'ptr','bits':n,'args':[{'op':'bv','sort':'bv','bits':n,'value':text}]}

class SegmentBases(unittest.TestCase):
    def test_hex_and_decimal_bases(self):
        for n,text,value in [(8,'2',2),(64,'2',2),(64,'0x10000',65536),(64,'0xffffffffffffffff',2**64-1)]:
            data={'address_bits':n,'sources':[{'fixed':text,'term':ptr(n)}]}
            self.assertEqual(bindings_for(data,''),{'slot':value})
            data={'address_bits':n,'sources':[{'fixed':text,'term':literal(n,text)}]}
            self.assertEqual(bindings_for(data,''),{})
    def test_base_outside_address_space(self):
        for n,text in [(8,'256'),(16,'0x10000'),(64,'0x10000000000000000')]:
            data={'address_bits':n,'sources':[{'fixed':text,'term':ptr(n)}]}
            with self.assertRaisesRegex(ValueError,'outside'):bindings_for(data,'')
    def test_malformed_base(self):
        for text in ['0X10','-0x1','-1','0x-1','1.0','','65536']:
            data={'address_bits':64,'sources':[{'fixed':text,'term':ptr(64)}]}
            with self.assertRaisesRegex(ValueError,'invalid numeral|noncanonical numeral'):bindings_for(data,'')
    def test_literal_must_match_base(self):
        data={'address_bits':64,'sources':[{'fixed':'0x10000','term':literal(64,'65536')}]}
        with self.assertRaisesRegex(ValueError,'invalid literal segment source'):bindings_for(data,'')

class MemoryImages(unittest.TestCase):
    def test_wide_memory_input_refused(self):
        data={'address_bits':17,'sources':[{'site':3,'term':{'op':'var','sort':'memory','name':'m'}}]}
        with self.assertRaisesRegex(ValueError,'needs all 2\\^17 cells'):bindings_for(data,'')

class SiteContexts(unittest.TestCase):
    # sea-mlir PR #193: a site op of an unrolled copy carries a context; (site, ctx) is
    # unique. sea-run (sea-mlir ed05bc4) reads `<site>@[3,0]=v` for the site in that
    # context, `<site>@[3,0]@<addr>=v` for a cell, and else the site's own input;
    # `<site>@[]=v` is the empty context only (sea-mlir #199).
    def scalar(self,name,**extra):
        return dict(site=3,term={'op':'var','sort':'bv','bits':8,'name':name},**extra)
    def test_ctx_source_bound_by_ctx_input(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[3,0])]}
        self.assertEqual(bindings_for(data,'3@[3,0]=5'),{'a':5})
    def test_two_contexts_of_one_site(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[3,0]),self.scalar('b',ctx=[3,1])]}
        self.assertEqual(bindings_for(data,'3@[3,0]=5,3@[3,1]=6'),{'a':5,'b':6})
    def test_site_input_holds_in_every_context(self):
        # As sea-run: the (site, ctx) input wins, else the site's.
        data={'address_bits':8,'sources':[self.scalar('a'),self.scalar('b',ctx=[0]),self.scalar('c',ctx=[1])]}
        self.assertEqual(bindings_for(data,'3=5,3@[1]=7'),{'a':5,'b':5,'c':7})
    def test_memory_ctx_cells(self):
        mem={'op':'var','sort':'memory','name':'m'}
        data={'address_bits':1,'sources':[{'site':3,'ctx':[2,0],'term':mem}]}
        self.assertEqual(bindings_for(data,'3@[2,0]@0=4,3@[2,0]@1=9'),
                         {'m':{'default':0,'cells':{'0':4,'1':9}}})
        # a cell of the site in every context fills the rest
        self.assertEqual(bindings_for(data,'3@[2,0]@1=9,3@0=1'),
                         {'m':{'default':0,'cells':{'0':1,'1':9}}})
        with self.assertRaisesRegex(ValueError,'incomplete memory image'):bindings_for(data,'3@[2,0]@1=9')
    def test_ctx_input_of_another_context_unknown(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[0])]}
        with self.assertRaisesRegex(ValueError,'missing scalar input'):bindings_for(data,'3@[1]=5')
        data={'address_bits':8,'sources':[self.scalar('a')]}
        with self.assertRaisesRegex(ValueError,'unknown/out-of-range input keys'):bindings_for(data,'3=5,3@[0]=6')
    def test_split_keeps_commas_in_contexts(self):
        self.assertEqual(split_inputs('3@[3,0]=5,4=1,3@[1,2,3]@0=2'),['3@[3,0]=5','4=1','3@[1,2,3]@0=2'])
        # an unclosed context takes the rest of the list (sea-run then refuses it)
        self.assertEqual(split_inputs('3@[3,0=5,4=1'),['3@[3,0=5,4=1'])
    def test_unbalanced_ctx_refused(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[3,0])]}
        for text in ('3@[3,0=5','3@[3,0]]=5','3@[[3,0]=5'):
            with self.assertRaisesRegex(ValueError,'unbalanced input context'):bindings_for(data,text)
    def test_empty_input_ctx_binds_empty_context(self):
        # 3@[]=v is site 3 in the empty context, the context of a site with none
        for extra in ({},{'ctx':[]}):
            data={'address_bits':8,'sources':[self.scalar('a',**extra)]}
            self.assertEqual(bindings_for(data,'3@[]=5'),{'a':5})
    def test_empty_input_ctx_wins_over_site(self):
        # as a context input: 3@[] wins in the empty context, 3 holds in the others
        data={'address_bits':8,'sources':[self.scalar('a'),self.scalar('b',ctx=[0])]}
        self.assertEqual(bindings_for(data,'3@[]=6,3=5'),{'a':6,'b':5})
        self.assertEqual(bindings_for(data,'3=5,3@[]=6'),{'a':6,'b':5})
    def test_empty_input_ctx_is_empty_context_only(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[0])]}
        with self.assertRaisesRegex(ValueError,'missing scalar input'):bindings_for(data,'3@[]=5')
        # unused beside a site input, as any other context's input
        data={'address_bits':8,'sources':[self.scalar('a')]}
        with self.assertRaisesRegex(ValueError,'unknown/out-of-range input keys'):bindings_for(data,'3@[]=5,3=6')
    def test_empty_input_ctx_cells(self):
        mem={'op':'var','sort':'memory','name':'m'}
        data={'address_bits':1,'sources':[{'site':3,'term':mem}]}
        self.assertEqual(bindings_for(data,'3@[]@0=4,3@[]@1=9'),
                         {'m':{'default':0,'cells':{'0':4,'1':9}}})
        self.assertEqual(bindings_for(data,'3@[]@1=9,3@0=1'),
                         {'m':{'default':0,'cells':{'0':1,'1':9}}})
    def test_duplicate_empty_ctx_input(self):
        # sea-run: a site given twice in --input is an error (interp.input-duplicate)
        data={'address_bits':8,'sources':[self.scalar('a')]}
        for text in ('3@[]=5,3@[]=6','3@[]@0=1,3@[]@0=2'):
            with self.assertRaisesRegex(ValueError,'duplicate input'):bindings_for(data,text)
    def test_noncanonical_ctx_refused(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[3,0])]}
        for text in ('3@[3, 0]=5','3@[03,0]=5','3@[-1]=5','3@[3,]=5','3@[a]=5'):
            with self.assertRaisesRegex(ValueError,'noncanonical input context'):bindings_for(data,text)
    def test_duplicate_ctx_input(self):
        data={'address_bits':8,'sources':[self.scalar('a',ctx=[3,0])]}
        with self.assertRaisesRegex(ValueError,'duplicate input'):bindings_for(data,'3@[3,0]=5,3@[3,0]=6')
    def test_duplicate_pair(self):
        for ctx in ([3,0],None):
            extra={} if ctx is None else {'ctx':ctx}
            data={'address_bits':8,'sources':[self.scalar('a',**extra),self.scalar('b',**extra)]}
            with self.assertRaisesRegex(ValueError,'duplicate input site'):bindings_for(data,'3=5')
    def test_empty_ctx_is_no_ctx(self):
        # The empty context is none: one site, so a duplicate.
        data={'address_bits':8,'sources':[self.scalar('a'),self.scalar('b',ctx=[])]}
        with self.assertRaisesRegex(ValueError,'duplicate input site'):bindings_for(data,'3=5')
    def test_invalid_ctx(self):
        for ctx in ([-1],['0'],3,[True]):
            data={'address_bits':8,'sources':[self.scalar('a',ctx=ctx)]}
            with self.assertRaisesRegex(ValueError,'invalid source context'):bindings_for(data,'3=5')

if __name__=='__main__':unittest.main()
