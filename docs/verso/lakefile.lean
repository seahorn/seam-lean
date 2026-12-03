-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lake
open Lake DSL

package seamAudit

-- Reuse the user's built, version-matched sibling checkout. Explicit local
-- dependencies avoid fetching second copies of its locked dependencies.
require Cli from "../../../verso/.lake/packages/Cli"
require illuminate from "../../../verso/.lake/packages/illuminate"
require plausible from "../../../verso/.lake/packages/plausible"
require MD4Lean from "../../../verso/.lake/packages/MD4Lean"
require subverso from "../../../verso/.lake/packages/subverso"
require verso from "../../../verso"
require seam from "../.."

@[default_target]
lean_lib Audit

lean_exe audit where
  root := `Main
  supportInterpreter := true
