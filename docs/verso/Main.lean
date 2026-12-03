-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Audit

open Verso Doc Genre Manual

def main := manualMain (%doc Audit) (config := {
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no
})
