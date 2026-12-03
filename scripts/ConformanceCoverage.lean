-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Lean half of the conformance coverage gate (`just conformance-coverage`,
driven by `conformance/coverage.py`; see `conformance/coverage.json`).

    lake env lean --run scripts/ConformanceCoverage.lean <request.json>

The request names, per lane, the constructors that the conformance evidence
shows directly (`start`) and the Lean translations the lane applies to every
imported term (`translations`, e.g. `Pointer.Term.erase`). The script reads the
equation lemmas of each translation: an equation `f (C xs) = rhs` says that a
term with head `C` translates to a term containing the constructors named in
`rhs`. It closes each lane's start set under these images and prints the
covered constructors as JSON. A right-hand side that branches (`ite`, `dite`,
a matcher) would make the image conditional; the script then fails rather than
count constructors that might not occur. Constructors built inside a called
function (`SMapList.expand`, `RangeRead.term`) are not counted: the image is an
under-approximation, so a constructor is never claimed covered without cause.

It also checks the two kinds of indirect evidence for conformance roots:

* `bridges`: each named theorem's statement mentions the root and an executed
  root, so the kernel ties the root's meaning to an evaluator the suite runs,
  and every SeaM constant it names is in some audit tier (`tiered`);
* `via`: the root's definition value reaches each named constant through
  definition values (the root is computed by those constants);
* `calledBy`: the definition value of each named constant reaches the root
  (the root is computed whenever those constants are).

Finally it checks that every observation the suite compares compiles
(`scalarObservationsCompile`).

Output: one JSON object `{covered, errors}` on stdout.
-/
import Lean

open Lean Meta

namespace ConformanceCoverage

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw <| IO.userError s!"{path}: invalid JSON: {e}"

def names (j : Json) (key : String) : Array Name :=
  match j.getObjValAs? (Array String) key with
  | .ok a => a.map String.toName
  | .error _ => #[]

def strs (j : Json) : Array String :=
  match j.getArr? with
  | .ok a => a.filterMap fun (x : Json) => x.getStr?.toOption
  | .error _ => #[]

def isCtor (env : Environment) (n : Name) : Bool :=
  env.find? n matches some (.ctorInfo _)

/-- Constructors at term positions of `e`: the head constructor of each
application and, recursively, its explicit arguments. Implicit arguments (sort
and width indices such as `PTy.bv` in `Term.add {s := .bv w}`) are skipped, so
a sort constructor that only indexes a type is not credited. -/
partial def termConstructors (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let rec go (e : Expr) : StateT (Array Name) MetaM Unit := do
    match e with
    | .lam .. | .forallE .. | .letE .. =>
      lambdaLetTelescope e fun _ b => go b
    | .mdata _ b => go b
    | _ =>
      let f := e.getAppFn
      let args := e.getAppArgs
      if let some c := f.constName? then
        if isCtor env c && !(← get).contains c then modify (·.push c)
      if args.isEmpty then return
      let info ← getFunInfoNArgs f args.size
      for h : i in [:args.size] do
        let explicit := match info.paramInfo[i]? with
          | some pi => pi.binderInfo.isExplicit
          | none => true
        if explicit then go args[i]
  let ((), out) ← (go e).run #[]
  return out

/-- Constructor images of one translation: head constructor of the argument
↦ constructors on the right-hand side of its equation. -/
def images (f : Name) : MetaM (Array (Name × Array Name) × Array String) := do
  let env ← getEnv
  let some eqns ← getEqnsFor? f
    | return (#[], #[s!"{f}: no equation lemmas (not a definition by pattern matching?)"])
  let mut out := #[]
  let mut errs := #[]
  for e in eqns do
    let info ← getConstInfo e
    let r ← forallTelescope info.type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return Sum.inl s!"{e}: not an equation"
      let some arg := lhs.getAppArgs.back? | return Sum.inl s!"{e}: no argument"
      let some c := arg.getAppFn.constName? | return Sum.inl s!"{e}: argument is not a constructor"
      if !isCtor env c then return Sum.inl s!"{e}: argument head {c} is not a constructor"
      let used := rhs.getUsedConstants
      if let some b := used.find? (fun u => u == ``ite || u == ``dite ||
          (isMatcherCore env u) || u.isStr && (u.getString!.startsWith "match_")) then
        return Sum.inl s!"{e}: right-hand side branches ({b}); its image would be conditional"
      return Sum.inr (c, ← termConstructors rhs)
    match r with
    | .inl msg => errs := errs.push msg
    | .inr p => out := out.push p
  return (out, errs)

/-- Constants reachable from `n` through definition values (SeaM only). -/
def valueReach (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[n]
  while h : stack.size > 0 do
    let m := stack.back
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    if !(`SeaM).isPrefixOf m then continue
    match env.find? m with
    | some (.defnInfo v) => stack := stack ++ v.value.getUsedConstants
    | _ => pure ()
  return seen

/-- The suite lowers each scalar root as `e.expand.lower` and never calls
`MapExpr.compileObservation`, the function the diagram statements assume
succeeds (`a.compileObservation = some ta`). Check, by definitional unfolding,
that on the scalar sorts the suite compares (`.bv w`; pointer roots erase to
`.bv n`) and on `.bool`, `compileObservation e` is `some e.expand.lower`: every
tested observation compiles, and to the term the suite evaluated. -/
def scalarObservationsCompile : MetaM (Array String) := do
  let mut errs := #[]
  for bvSort in [true, false] do
    let ok ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `w (mkConst ``Nat) fun w => do
      let s := if bvSort then mkApp (mkConst `SeaM.Ty.bv) w else mkConst `SeaM.Ty.bool
      withLocalDeclD `e (mkApp2 (mkConst `SeaM.MapExpr) n s) fun e => do
        let lhs := mkApp3 (mkConst `SeaM.MapExpr.compileObservation) n s e
        let lowered := mkApp3 (mkConst `SeaM.RangeExpr.lower) n s
          (mkApp3 (mkConst `SeaM.MapExpr.expand) n s e)
        let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp2 (mkConst `SeaM.Target) n s) lowered
        withTransparency .all (isDefEq lhs rhs)
    if !ok then
      errs := errs.push s!"MapExpr.compileObservation is not `some (expand.lower)` on sort \
        {if bvSort then "bv" else "bool"}: a tested observation might not compile"
  return errs

def run (req : Json) : MetaM Json := do
  let env ← getEnv
  let mut errs : Array String := #[]
  let lanes ← match req.getObjVal? "lanes" with
    | .ok (.obj kvs) => pure kvs.toArray
    | _ => throwError "request: lanes"
  let mut covered : Array (String × Json) := #[]
  for (lane, spec) in lanes do
    let start := names spec "start"
    for c in start do
      if !isCtor env c then errs := errs.push s!"lane {lane}: {c} is not a constructor"
    let mut edges : Std.HashMap Name (Array Name) := {}
    for f in names spec "translations" do
      if !env.contains f then
        errs := errs.push s!"lane {lane}: translation {f} is not a constant"
        continue
      let (es, ferrs) ← images f
      errs := errs ++ ferrs
      for (c, img) in es do
        edges := edges.insert c ((edges.getD c #[]) ++ img)
    let mut set : NameSet := start.foldl (·.insert ·) {}
    let mut work := start
    while h : work.size > 0 do
      let c := work.back
      work := work.pop
      for d in edges.getD c #[] do
        if !set.contains d then
          set := set.insert d
          work := work.push d
    let sorted := set.toArray.map toString |>.qsort (· < ·)
    covered := covered.push (lane, Json.arr (sorted.map Json.str))
  let executed := names req "executed"
  let tiered : NameSet := (names req "tiered").foldl (·.insert ·) {}
  if let .ok (.obj kvs) := req.getObjVal? "bridges" then
    for (root, thms) in kvs.toArray do
      let root := root.toName
      let thms := strs thms
      if thms.isEmpty then errs := errs.push s!"bridge {root}: no theorems"
      for t in thms do
        match env.find? t.toName with
        | some (.thmInfo v) =>
          let used := v.type.getUsedConstants
          if !used.contains root then
            errs := errs.push s!"bridge {root}: statement of {t} does not mention {root}"
          if !(executed.any used.contains) then
            errs := errs.push s!"bridge {root}: statement of {t} mentions no executed root"
          -- Everything the statement names must be audited somewhere.
          for c in used do
            if (`SeaM).isPrefixOf c && !tiered.contains c then
              errs := errs.push s!"bridge {root}: statement of {t} names {c}, which is in no audit tier \
                (make {t} a conformance root)"
        | _ => errs := errs.push s!"bridge {root}: {t} is not a theorem"
  if let .ok (.obj kvs) := req.getObjVal? "via" then
    for (root, vs) in kvs.toArray do
      let reach := valueReach env root.toName
      let vs := strs vs
      if vs.isEmpty then errs := errs.push s!"via {root}: empty"
      for v in vs do
        if !reach.contains v.toName then
          errs := errs.push s!"via {root}: its definition does not reach {v}"
  if let .ok (.obj kvs) := req.getObjVal? "calledBy" then
    for (root, cs) in kvs.toArray do
      let cs := strs cs
      if cs.isEmpty then errs := errs.push s!"called_by {root}: empty"
      for c in cs do
        if !(valueReach env c.toName).contains root.toName then
          errs := errs.push s!"called_by {root}: the definition of {c} does not reach it"
  errs := errs ++ (← scalarObservationsCompile)
  return Json.mkObj [("covered", Json.mkObj covered.toList),
                     ("errors", Json.arr (errs.map Json.str))]

end ConformanceCoverage

def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: ConformanceCoverage.lean <request.json>"; return 2
  let req ← ConformanceCoverage.readJson path
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `SeaM }] {}
  let ctx : Core.Context := { fileName := "<coverage>", fileMap := default, maxHeartbeats := 0 }
  let (out, _) ← (MetaM.run' (ConformanceCoverage.run req)).toIO ctx { env }
  IO.println out.compress
  return 0
