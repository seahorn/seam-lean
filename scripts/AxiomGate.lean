-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Axiom gate: every constant under `SeaM.` or `SeaMTest.` may depend only on
`propext`, `Classical.choice` and `Quot.sound`. Any other axiom, including
`sorryAx`, fails the gate with a nonzero exit code.

Run from the repository root after `lake build`:

    lake env lean --run scripts/AxiomGate.lean [roots]

With no arguments the roots are `SeaM.lean SeaM SeaMTest.lean SeaMTest`. Each
root is a Lean source file or a directory of source files; every `.lean` file
found is mapped to its module name and imported. The summary line counts
constants per axiom set.
-/
import Lean

open Lean

namespace AxiomGate

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

partial def sourceFiles (p : System.FilePath) : IO (Array System.FilePath) := do
  if ← p.isDir then
    let mut out := #[]
    for entry in ← p.readDir do
      out := out ++ (← sourceFiles entry.path)
    return out
  else if p.extension == some "lean" then return #[p]
  else return #[]

def moduleOf (p : System.FilePath) : Name :=
  ((p.withExtension "").components.filter (· != ".")).foldl Name.str .anonymous

def inScope (n : Name) : Bool :=
  let n := (privateToUserName? n).getD n
  n.getRoot == `SeaM || n.getRoot == `SeaMTest

def run (roots : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let roots := if roots.isEmpty then ["SeaM.lean", "SeaM", "SeaMTest.lean", "SeaMTest"] else roots
  let mut mods : Array Name := #[]
  for r in roots do
    for f in ← sourceFiles r do mods := mods.push (moduleOf f)
  let env ← importModules (mods.qsort (·.toString < ·.toString) |>.map ({ module := · })) {}
  let consts := env.constants.fold (init := #[]) fun acc n _ => if inScope n then acc.push n else acc
  let ctx : Core.Context := { fileName := "<gate>", fileMap := default, maxHeartbeats := 0 }
  let (sets, _) ← ((do
      let mut sets : Array (Name × Array Name) := #[]
      for n in consts do
        sets := sets.push (n, (← collectAxioms n).qsort (·.toString < ·.toString))
      return sets : CoreM (Array (Name × Array Name))).toIO ctx { env })
  let mut counts : Std.HashMap String Nat := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (n, axs) in sets do
    counts := counts.insert (toString axs.toList) (counts.getD (toString axs.toList) 0 + 1)
    if axs.any (fun a => !allowed.contains a) then bad := bad.push (n, axs)
  let summary := counts.toList.toArray.qsort (·.1 < ·.1)
  IO.println s!"axiom gate: {consts.size} constants in {mods.size} modules; sets: \
    {", ".intercalate (summary.toList.map fun (k, v) => s!"{k} x{v}")}"
  for (n, axs) in bad.qsort (·.1.toString < ·.1.toString) do
    IO.eprintln s!"FORBIDDEN {n}: {axs.toList}"
  if bad.isEmpty then
    IO.println "axiom gate: PASS"
    return 0
  IO.println s!"axiom gate: FAIL ({bad.size} constants)"
  return 1

end AxiomGate

def main (args : List String) : IO UInt32 := AxiomGate.run args
