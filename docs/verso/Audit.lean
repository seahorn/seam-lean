-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Audit.Semantics
import Audit.Syntax
import Audit.Rules
import Audit.Theorem
import Audit.Discussion
import Audit.Implementation
import Audit.TrustLedger
import Audit.Tiers
import Audit.RuleAudit
import Audit.SyntaxReference
import Audit.RuleReference
import Audit.Contracts
import Audit.Reference
import Audit.InitialWords
import Audit.PointerReference

open Verso.Genre Manual

#doc (Manual) "SeaM" =>
%%%
shortTitle := "SeaM"
%%%

A memory formula can force the solver to compare each load with a long chain
of preceding stores. Many of those stores cannot affect the load: they write
to another object or to different bytes of the same object. SeaM preserves
objects, access widths and groups of related writes so that a rewriter can
discard irrelevant stores and resolve loads before they reach the solver.

This development follows the memory theory and Store-Map construction in
Xiang Zhou's 2022 thesis, *Expressive and Efficient Memory Representation for
Bounded Model Checking of C Programs* (Chapters 4 and 6). We interpret its
memory operations over bytes, extend the treatment to mixed widths and modular
addresses and opaque pointers, and prove the rewrite rules in Lean. The main theorem connects
these rules to lowering: rewriting a term before lowering preserves its value.

SeaM terms have two readings. The flat reading has one memory indexed by
address, as the solver sees it. In this reading a write to one object can
reach another, so each rule that separates objects needs premises about the
program's accesses, and those premises are discharged outside the rewriter.
The object reading gives each object its own memory, independent of the
others, so where the layout places objects no longer decides which writes a
read sees. A write through a pointer to one object never reaches another, so
the separation rules become plain equalities. On a disjoint layout, the two
readings agree in every execution in which each access stays inside its
object. The C++ rewriter implements the flat reading today; the object
reading is the foundation for a planned pipeline that rewrites under it.

{include 1 Audit.Semantics}

{include 1 Audit.Syntax}

{include 1 Audit.Rules}

{include 1 Audit.Theorem}

{include 1 Audit.Discussion}

{include 1 Audit.Implementation}

{include 1 Audit.TrustLedger}

{include 1 Audit.Tiers}

{include 1 Audit.RuleAudit}

{include 1 Audit.SyntaxReference}

{include 1 Audit.RuleReference}

{include 1 Audit.Contracts}

{include 1 Audit.Reference}

{include 1 Audit.InitialWords}

{include 1 Audit.PointerReference}
