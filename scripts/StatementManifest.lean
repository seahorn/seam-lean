-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Statement manifest: one sorted line per constant under `SeaM.`.

Run from the repository root after `lake build`:

    lake env lean --run scripts/StatementManifest.lean SeaM.lean SeaM [more roots]

Each argument is a Lean source file or a directory of source files; every
`.lean` file found is mapped to its module name and imported. Output fields,
separated by ` | `:

* name (private names normalized, see below);
* kind (axiom, def, theorem, opaque, quot, inductive, ctor, recursor) with
  safety and, for definitions, reducibility hints; for inductives the
  parameter/index counts and constructor list;
* universe parameters;
* the type, pretty-printed on one line with `pp.fullNames`. Attribute-based
  extensions of the imported modules are not loaded, so notation unexpanders
  are absent and applications print in prefix form (`Eq a b`);
* a structural hash of the normalized type expression;
* for definitions and opaques (not theorems): a structural hash of the
  normalized value;
* the axioms the constant depends on, sorted.

Normalization: a private name `_private.<Module>.<k>.<user name>` embeds its
module; it is printed and hashed as `<user name>.«private»`, so moving a file
does not change the manifest. Private constants are listed when their user
name starts with `SeaM.`. Universe parameters are hashed positionally and
printed with macro scopes erased: auto-generated `noConfusion` and
`noConfusionType` bind hygienic universe names that embed the module name.
No other names are rewritten; any other module-dependent internal name would
show up as a difference.

`Expr.hash` ignores binder names and binder info; the pretty-printed type
covers those for statements. Theorem proofs are not hashed. A definition value
is hashed with its proofs erased: every subterm whose type is a proposition is
replaced by a placeholder applied to that proposition, so the proposition is
hashed and the proof is not. A re-proof normally changes no hash; one whose
inferred proposition differs syntactically shows as a value change.

Compare two runs with `diff`; the output is sorted by full line (normalized
name first, but names are not all unique).

Roots must be relative paths from the repository root (module names are built
from path components). Test constants are covered only when `SeaMTest.lean
SeaMTest` are passed as well.

With `--surface <outdir>` the script writes the audit surfaces instead (see
the `AuditSurface` section below and `audit/README.md`):

    lake env lean --run scripts/StatementManifest.lean --surface audit/surface
-/
import Lean

open Lean Meta

namespace StatementManifest

def normName (n : Name) : Name :=
  if isPrivateName n then
    match privateToUserName? n with
    | some u => u ++ `«private»
    | none => n
  else n

/-- Private constants are renamed (see `normName`) and universe parameters
are renamed positionally to `u_1, u_2, ...`. Generated declarations such as
`noConfusionType` bind hygienic universe names that embed the module name. -/
def normExpr (levelParams : List Name) (e : Expr) : Expr :=
  let canon := levelParams.zipIdx.map fun (_, i) => Level.param (Name.mkSimple s!"u_{i+1}")
  (e.instantiateLevelParams levelParams canon).replace fun
    | .const n us => if isPrivateName n then some (.const (normName n) us) else none
    | _ => none

def kindOf : ConstantInfo → String
  | .axiomInfo v => s!"axiom unsafe={v.isUnsafe}"
  | .defnInfo v =>
    let hints := match v.hints with
      | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => s!"regular {h}"
    s!"def safety={repr v.safety} hints={hints}"
  | .thmInfo _ => "theorem"
  | .opaqueInfo v => s!"opaque unsafe={v.isUnsafe}"
  | .quotInfo _ => "quot"
  | .inductInfo v =>
    s!"inductive params={v.numParams} indices={v.numIndices} rec={v.isRec} \
      unsafe={v.isUnsafe} ctors=[{", ".intercalate (v.ctors.map (toString ∘ normName))}]"
  | .ctorInfo v => s!"ctor cidx={v.cidx} params={v.numParams} fields={v.numFields}"
  | .recInfo v => s!"recursor rules={v.rules.length} k={v.k}"

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (fun l => l.trimAscii.toString))

partial def sourceFiles (p : System.FilePath) : IO (Array System.FilePath) := do
  if ← p.isDir then
    let mut out := #[]
    for entry in ← p.readDir do
      out := out ++ (← sourceFiles entry.path)
    return out
  else if p.extension == some "lean" then return #[p]
  else return #[]

def moduleOf (p : System.FilePath) : Name :=
  let parts := (p.withExtension "").components.filter (· != ".")
  parts.foldl Name.str .anonymous

def manifestOptions : Options := ({} : Options)
  |>.set `pp.fullNames true
  |>.set `format.width (1000000 : Nat)
  |>.set `pp.proofs true

/-- Placeholder for an erased proof; never type-checked, only hashed. -/
def proofPlaceholder : Name := `_proof

/-- Replace every proof inside `e` (a subterm whose type is a proposition) by
`proofPlaceholder` applied to that proposition. The proposition stays in the
hash; the proof term does not, so re-proving an obligation inside a definition
(a bound proof, a termination argument) does not change the value hash. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun s => do
    if s.hasLooseBVars then return .continue
    -- `inferType` throws "function expected" on some `noConfusion` applications
    -- inside derived `DecidableEq` bodies (the motive's type does not reduce
    -- to a function type there). Such a subterm is left in place and hashed
    -- as it is; its subterms are still visited.
    try
      if ← Meta.isProof s then
        return .done (mkApp (mkConst proofPlaceholder) (← instantiateMVars (← inferType s)))
      return .continue
    catch _ => return .continue)

/-- Hash of a definition value with its proofs erased (see `eraseProofs`). -/
def valueHash (levelParams : List Name) (v : Expr) : MetaM String := do
  return s!"{(normExpr levelParams (← eraseProofs v)).hash}"

/-- One manifest line: the shared format of the statement manifest and the
audit surfaces. -/
def manifestLine (n : Name) (info : ConstantInfo) : MetaM String := do
  let ty ← withOptions (fun _ => manifestOptions) (ppExpr info.type)
  let tyHash := (normExpr info.levelParams info.type).hash
  let valHash ← match info with
    | .defnInfo v => valueHash info.levelParams v.value
    | .opaqueInfo v => valueHash info.levelParams v.value
    | _ => pure "-"
  let axs := ((← collectAxioms n).map toString).qsort (· < ·)
  return s!"{normName n} | {kindOf info} | {info.levelParams.map (·.eraseMacroScopes)} | \
    {oneLine (toString ty)} | {tyHash} | {valHash} | [{", ".intercalate axs.toList}]"

def manifestContext : Core.Context :=
  { fileName := "<manifest>", fileMap := default, options := manifestOptions, maxHeartbeats := 0 }

def importRoots (roots : List String) : IO Environment := do
  initSearchPath (← findSysroot)
  let mut mods : Array Name := #[]
  for r in roots do
    for f in ← sourceFiles r do mods := mods.push (moduleOf f)
  let sorted := mods.qsort (·.toString < ·.toString)
  IO.eprintln s!"importing {sorted.size} modules"
  importModules (sorted.map ({ module := · })) {}

def run (roots : List String) : IO Unit := do
  let env ← importRoots roots
  let consts := env.constants.fold (init := #[]) fun acc n info =>
    if (`SeaM).isPrefixOf (normName n) then acc.push (n, info) else acc
  let consts := consts.qsort (fun a b => (normName a.1).toString < (normName b.1).toString)
  let (lines, _) ← (MetaM.run' (do
      let mut lines : Array String := #[]
      for (n, info) in consts do
        lines := lines.push (← manifestLine n info)
      return lines)).toIO manifestContext { env }
  -- Sort by the full line: normalized names are not unique (private `match_N`
  -- and splitter copies), and the constant order comes from a hash map.
  for l in lines.qsort (· < ·) do IO.println l
  IO.eprintln s!"{lines.size} constants"

end StatementManifest

/-!
Audit surfaces: `--surface <outdir>`.

Reads the root lists `audit/manual.json` and `audit/conformance.json` and the
rule roots in `validation/closure/theorem-map.json` (every `theorems` entry),
imports `SeaM` and `SeaMTest`, computes one dependency closure per tier and
writes
`<outdir>/{manual,conformance,rules}.txt` in the manifest line format.

The closure of a constant follows its type and, for definitions and opaques,
its value. Theorems contribute their type only, and only when they are roots:
a theorem met inside another constant's type or value is a proof and is not
followed. Constructors are followed from their inductive and the inductive from
its constructors. Auxiliary constants that Lean generates from an inductive
(`rec`, `casesOn`, `brecOn`, `below`, `noConfusion`, `ctorIdx`, `ctorElim`,
`_sizeOf_*`, a constructor's `elim`, ...) are replaced by the inductive. The
walk stops at constants outside `SeaM` (Lean, Std, Init); they are not listed.

Tiers: manual is the closure of the manual roots, cut at the conformance roots
(a conformance root met there is not followed and is not listed: it is
checked by conformance tests, not read) and at the `cut` entries of
`audit/manual.json` (derivation judgments that occur only as hypotheses of
the manual statements; the kernel proves the conclusion for every inhabitant).
The constructors of a cut inductive are cut with it. A cut entry that the
manual walk never meets is an error. Conformance is the closure of the
conformance roots minus manual. Rules is the closure of the rule roots and the
cut judgments minus manual and conformance. So a constant in several closures
goes to the first of manual, conformance, rules.

Rule roots may live in `SeaMTest`: the theorem map names test controls
(refuting examples, negative controls) next to library theorems. They stay in
the rules tier with the other rule roots, so their statements are listed, and
the rules header counts them. Manual and conformance roots must live in `SeaM`.
-/
namespace AuditSurface

open StatementManifest

/-- Root list entry: a constant name and its group (the rule label for rule roots). -/
structure Root where
  name : Name
  group : String

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw <| IO.userError s!"{path}: invalid JSON: {e}"

def expect {α} (path : System.FilePath) (what : String) : Except String α → IO α
  | .ok a => return a
  | .error e => throw <| IO.userError s!"{path}: {what}: {e}"

/-- `{"groups": [{"group": g, "why": w, "roots": [name | {"name": n, "why": w}]}]}` -/
def readRootList (path : System.FilePath) : IO (Array Root) := do
  let j ← readJson path
  let groups ← expect path "groups" (j.getObjValAs? (Array Json) "groups")
  let mut out := #[]
  for g in groups do
    let gname ← expect path "group" (g.getObjValAs? String "group")
    for r in ← expect path s!"{gname}: roots" (g.getObjValAs? (Array Json) "roots") do
      let n ← match r.getStr? with
        | .ok s => pure s
        | .error _ => expect path s!"{gname}: root" (r.getObjValAs? String "name")
      out := out.push { name := n.toName, group := gname }
  return out

/-- The optional `"cut": [{"name": n, "why": w}]` field of a root list: constants
where the closure stops without listing them. -/
def readCut (path : System.FilePath) : IO (Array Root) := do
  let j ← readJson path
  let some cut := (j.getObjVal? "cut").toOption | return #[]
  let mut out := #[]
  for c in ← expect path "cut" cut.getArr? do
    let n ← expect path "cut: name" (c.getObjValAs? String "name")
    let why ← expect path s!"cut {n}: why" (c.getObjValAs? String "why")
    if why.trimAscii.isEmpty then
      throw <| IO.userError s!"{path}: cut {n}: empty why"
    out := out.push { name := n.toName, group := "cut" }
  return out

def readRuleRoots (path : System.FilePath) : IO (Array Root) := do
  let j ← readJson path
  let obj ← expect path "top level" j.getObj?
  let mut out := #[]
  for (label, row) in obj.toArray do
    for t in ← expect path s!"{label}: theorems" (row.getObjValAs? (Array String) "theorems") do
      out := out.push { name := t.toName, group := label }
  return out

def inScope (n : Name) : Bool := (`SeaM).isPrefixOf (normName n)

/-- Last-component names of the declarations Lean derives from an inductive
type or one of its constructors. -/
def derivedSuffixes : List String :=
  ["rec", "recOn", "casesOn", "brecOn", "binductionOn", "below", "ibelow",
   "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim",
   "ctorElimType", "elim", "inj", "injEq", "sizeOf_spec", "_sizeOf_inst", "_flat_ctor"]

def isDerivedSuffix (s : String) : Bool :=
  derivedSuffixes.any (fun d => s == d || s.startsWith (d ++ "_")) || s.startsWith "_sizeOf_"

/-- The inductive type a derived declaration belongs to, if `n` is one. -/
def derivedFrom (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str p s =>
    if isDerivedSuffix s || isAuxRecursor env n || isNoConfusion env n then
      match env.find? p with
      | some (.inductInfo _) => some p
      | some (.ctorInfo c) => some c.induct
      | _ => none
    else none
  | _ => none

/-- Result of a closure walk. -/
structure Walk where
  members : NameSet := {}
  /-- Theorems met inside a type or value: proofs, not followed. -/
  proofs : NameSet := {}
  /-- Cut constants the walk met (a constructor counts as its inductive). -/
  cutHits : NameSet := {}
  /-- Cut constants met from a constant that is not a theorem root, with that
  constant: `(cut, parent)`. -/
  cutFromNonTheorem : Array (Name × Name) := #[]

/-- The body of a statement under all its leading binders. -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

/-- The cut constant that `n` stands for: `n` itself, or the inductive of a
constructor `n`. -/
def cutKey (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo c) => c.induct
  | _ => n

/-- Closure of `roots` through types and definition values; `cut` constants
are neither followed nor listed, and neither are the constructors of a cut
inductive. -/
def closure (env : Environment) (roots : Array Name) (cut : NameSet) : Walk := Id.run do
  let mut w : Walk := {}
  for root in roots do
    -- Entries: constant, whether it is a root, the constant it was met in and
    -- whether that constant is a theorem.
    let mut stack : Array (Name × Bool × Name × Bool) := #[(root, true, root, true)]
    while h : stack.size > 0 do
      let (n, isRoot, parent, fromThm) := stack.back
      stack := stack.pop
      let n := (derivedFrom env n).getD n
      if !inScope n || w.members.contains n then continue
      if cut.contains (cutKey env n) then
        w := { w with cutHits := w.cutHits.insert (cutKey env n) }
        if !fromThm && !w.cutFromNonTheorem.contains (cutKey env n, parent) then
          w := { w with cutFromNonTheorem := w.cutFromNonTheorem.push (cutKey env n, parent) }
        continue
      let some info := env.find? n | continue
      if !isRoot && info matches .thmInfo _ then
        w := { w with proofs := w.proofs.insert n }
        continue
      w := { w with members := w.members.insert n }
      let mut deps := info.type.getUsedConstants
      match info with
      | .defnInfo v => deps := deps ++ v.value.getUsedConstants
      | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants
      | .inductInfo v => deps := deps ++ v.ctors.toArray ++ v.all.toArray
      | .ctorInfo v => deps := deps.push v.induct
      | .recInfo v => deps := deps ++ v.all.toArray
      | _ => pure ()
      let isThm := info matches .thmInfo _
      for d in deps.reverse do stack := stack.push (d, false, n, isThm)
  return w

def kindCounts (env : Environment) (names : Array Name) : String :=
  let count (p : ConstantInfo → Bool) :=
    names.foldl (fun k n => if (env.find? n).any p then k + 1 else k) 0
  s!"def {count (· matches .defnInfo _)}, theorem {count (· matches .thmInfo _)}, \
    inductive {count (· matches .inductInfo _)}, ctor {count (· matches .ctorInfo _)}, \
    opaque {count (· matches .opaqueInfo _)}"

/-- Declarations a reader meets in the source: not constructors, projections,
matchers, instances or names with an internal component. -/
def isSourceDecl (env : Environment) (n : Name) : Bool :=
  let internal := n.components.any fun c => match c with
    | .str _ s => s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_"
    | _ => false
  !internal && !(env.find? n matches some (.ctorInfo _)) && !(env.isProjectionFn n) &&
    !Meta.isInstanceCore env n && !isMatcherCore env n

def checkRoots (env : Environment) (file : String) (roots : Array Root) : IO Bool := do
  let mut ok := true
  for r in roots do
    if !(env.contains r.name) then
      IO.eprintln s!"error: {file}: root {r.name} ({r.group}) is not a constant"
      ok := false
    else if !inScope r.name then
      IO.eprintln s!"error: {file}: root {r.name} ({r.group}) is outside SeaM"
      ok := false
  return ok

/-- Whether `n` is declared in a `SeaMTest` module. -/
def inTestModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`SeaMTest).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

/-- Manual and conformance roots must be library constants. -/
def checkLibraryRoots (env : Environment) (file : String) (roots : Array Root) : IO Bool := do
  let mut ok := true
  for r in roots do
    if inTestModule env r.name then
      IO.eprintln s!"error: {file}: root {r.name} ({r.group}) is declared in SeaMTest"
      ok := false
  return ok

def surface (outDir : System.FilePath) (listMissingDocs : Bool) : IO UInt32 := do
  let manualPath : System.FilePath := "audit/manual.json"
  let confPath : System.FilePath := "audit/conformance.json"
  let rulePath : System.FilePath := "validation/closure/theorem-map.json"
  let manualRoots ← readRootList manualPath
  let cutRoots ← readCut manualPath
  let confRoots ← readRootList confPath
  let ruleRoots ← readRuleRoots rulePath
  -- SeaMTest too: the theorem map names test controls as rule roots.
  let env ← importRoots ["SeaM.lean", "SeaM", "SeaMTest.lean", "SeaMTest"]
  let mut ok := (← checkRoots env manualPath.toString manualRoots)
  ok := (← checkRoots env confPath.toString confRoots) && ok
  ok := (← checkRoots env rulePath.toString ruleRoots) && ok
  ok := (← checkRoots env manualPath.toString cutRoots) && ok
  if ok then
    ok := (← checkLibraryRoots env manualPath.toString manualRoots) && ok
    ok := (← checkLibraryRoots env manualPath.toString cutRoots) && ok
    ok := (← checkLibraryRoots env confPath.toString confRoots) && ok
  let confSet : NameSet := confRoots.foldl (fun s r => s.insert r.name) {}
  let cutSet : NameSet := cutRoots.foldl (fun s r => s.insert r.name) {}
  for r in manualRoots do
    if confSet.contains r.name then
      IO.eprintln s!"error: {r.name} is both a manual and a conformance root"
      ok := false
    if cutSet.contains r.name then
      IO.eprintln s!"error: {r.name} is both a manual root and cut"
      ok := false
  for r in cutRoots do
    if confSet.contains r.name then
      IO.eprintln s!"error: {r.name} is both cut and a conformance root"
      ok := false
    match env.find? r.name with
    | some (.inductInfo v) =>
      -- A judgment: an inductive proposition. A cut type would hide data a
      -- reader must know.
      if !(conclusion v.type matches .sort .zero) then
        IO.eprintln s!"error: {manualPath}: cut {r.name} is not a Prop-valued inductive"
        ok := false
    | _ =>
      IO.eprintln s!"error: {manualPath}: cut {r.name} is not an inductive judgment"
      ok := false
  if !ok then return 1
  let uniq (rs : Array Root) : Array Name :=
    (rs.foldl (fun (s, a) r => if s.contains r.name then (s, a) else (s.insert r.name, a.push r.name))
      (({} : NameSet), #[])).2
  let manual := closure env (uniq manualRoots) (cutSet.foldl (·.insert ·) confSet)
  -- A cut entry the manual walk never meets cuts nothing: fail, so that the
  -- cut list cannot go stale.
  for r in cutRoots do
    if !manual.cutHits.contains r.name then
      IO.eprintln s!"error: {manualPath}: cut {r.name} is not met by the manual closure"
      ok := false
  -- A judgment may be cut only where it occurs in theorem statements: the
  -- kernel then proves the statement for every inhabitant. Met in a definition
  -- or a type, it would be part of what the reader must understand.
  let cutRootSet : NameSet := cutRoots.foldl (fun s r => s.insert r.name) {}
  for (c, parent) in manual.cutFromNonTheorem do
    if cutRootSet.contains c then
      IO.eprintln s!"error: {manualPath}: cut {c} is met in {parent}, which is not a theorem statement"
      ok := false
  -- ... and there only as the head of a top-level hypothesis `(d : J ...)`:
  -- a conclusion that names a cut judgment asserts that a derivation exists,
  -- and a judgment nested in a hypothesis (`¬ J ...`, `J ... → ...`) is used
  -- with a meaning the reader would have to know.
  for r in manualRoots do
    if let some (.thmInfo v) := env.find? r.name then
      let mut ty := v.type
      let mut bad : Array String := #[]
      repeat
        match ty with
        | .forallE _ dom body _ =>
          let head := dom.getAppFn.constName?.map (cutKey env)
          for c in dom.getUsedConstants do
            if cutRootSet.contains (cutKey env c) && head != some (cutKey env c) then
              bad := bad.push s!"{cutKey env c} occurs inside a hypothesis"
          ty := body
        | e =>
          for c in e.getUsedConstants do
            if cutRootSet.contains (cutKey env c) then
              bad := bad.push s!"{cutKey env c} occurs in the conclusion"
          break
      for b in bad do
        IO.eprintln s!"error: {manualPath}: cut {b} of {r.name}"
        ok := false
  if !ok then return 1
  let conf := closure env (uniq confRoots) manual.members
  -- The cut judgments are rules-tier roots: their constructors carry the rule
  -- premises, so a change to them shows in rules.txt.
  let rules := closure env (uniq (ruleRoots ++ cutRoots))
    (manual.members.foldl (·.insert ·) conf.members)
  let testRoots := (uniq ruleRoots).filter (inTestModule env)
  let tiers := #[("manual", manualPath.toString, manualRoots.size,
                  s!"; cut at {cutRoots.size} judgments", manual),
                 ("conformance", confPath.toString, confRoots.size, "", conf),
                 ("rules", rulePath.toString, ruleRoots.size,
                  s!"; {testRoots.size} distinct roots declared in SeaMTest; \
                    {cutRoots.size} cut judgments from {manualPath}", rules)]
  IO.FS.createDirAll outDir
  for (tier, src, nroots, note, w) in tiers do
    let names := w.members.toArray
    let (lines, _) ← (MetaM.run' (names.mapM fun n => do
        manifestLine n ((← getEnv).find? n).get!)).toIO manifestContext { env }
    let header := s!"-- audit surface: {tier}. Generated by `just surface`; do not edit.\n\
      -- roots: {nroots} entries in {src}{note}\n\
      -- constants: {names.size} ({kindCounts env names})\n\
      -- source declarations: {(names.filter (isSourceDecl env)).size} (not constructors, \
        projections, instances, matchers or other generated names)\n"
    let body := "".intercalate ((lines.qsort (· < ·)).toList.map (· ++ "\n"))
    IO.FS.writeFile (outDir / s!"{tier}.txt") (header ++ body)
    IO.eprintln s!"{tier}: {names.size} constants ({kindCounts env names}); \
      {w.proofs.size} theorems met in types or values not followed"
  -- Docstring report for the manual tier (not part of the surface files).
  let decls := manual.members.toArray.filter (isSourceDecl env)
  let mut missing := #[]
  for n in decls do
    let doc ← findSimpleDocString? env n
    if !(doc.any fun d => d.trimAscii.toString.startsWith "Audit:") then missing := missing.push n
  IO.eprintln s!"manual: {missing.size} of {decls.size} source declarations lack an `Audit:` docstring"
  if listMissingDocs then
    for n in missing.qsort (·.toString < ·.toString) do IO.println s!"{normName n}"
  return 0

end AuditSurface

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--surface", out] => AuditSurface.surface out false
  | ["--surface", out, "--missing-docs"] => AuditSurface.surface out true
  | "--surface" :: _ =>
    IO.eprintln "usage: StatementManifest.lean --surface <outdir> [--missing-docs]"
    return 2
  | _ => StatementManifest.run args; return 0
