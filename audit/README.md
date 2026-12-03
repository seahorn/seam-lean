# Audit tiers

The soundness claim of this model is the commuting diagram of the Soundness
chapter: rewrite a term, lower both sides, and the compiled terms mean the same
under `Target.eval`, whenever the rule premises hold. Not every declaration
behind that claim needs the same kind of review. Each Lean constant that the
claim depends on is placed in exactly one tier:

| Tier | How it is checked | Roots |
| --- | --- | --- |
| manual | a person reads it | `audit/manual.json` |
| conformance | executable tests against the C++ implementation (`conformance/`) | `audit/conformance.json` |
| rules | the rule-to-theorem map and the kernel | `validation/closure/theorem-map.json`, and the `cut` of `audit/manual.json` |

Everything else (proofs, helper lemmas, examples, negative controls, `SeaMTest`
apart from the rule roots below) needs no soundness audit: the kernel checks
it, and `just axioms` checks that it uses no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Root lists

The root lists are data. Each is short and names roots only; the rest of each
tier is computed.

- `manual.json`: only what has no other known way to be accepted. The
  statements of the diagram instances with their translation theorems and the
  initial-word contracts, and the equivalence forms they conclude
  (`Target.Equiv`, `Pointer.Term.ObsEquiv`); the global premises A-SEP, A-NULL
  and A-NOWRAP of `SeaM/Core/Premises.lean` with the vocabulary they are
  stated in (A-INB is not a root because no rule theorem uses it); the
  conditions of the initial-word contracts; and the types every statement
  quantifies over (`Ty`, `Ty.Value`, `Env`, `Address`, `Byte`, `Memory`). Its
  `cut` field names the derivation judgments `Derivation` and `SMapDerivation`
  (see below).
- `conformance.json`: everything conformance testing can validate, whether or
  not a test exists yet: the source syntaxes (`Expr`, `RangeExpr`, `MapExpr`,
  `MapEntries`, `Pointer.Term`, `Pointer.Indices`, `Pointer.Entries`,
  `Pointer.CompanionExpr`, `Pointer.KeyedExpr`) with their evaluators and
  lowerings, the target language and `Target.eval`, the byte memory and
  objects, the pointer anchors, the companion targets, the initial-word
  queries, and the bridge theorems of `conformance/coverage.json`, whose
  statements must land in a tier. What no test covers yet is listed in
  `conformance/coverage.json` as awaiting conformance evidence, by lane.
- the rule roots: every theorem named in `theorem-map.json`. Some are test
  controls declared in `SeaMTest` (refuting examples, negative controls); they
  stay in the rules tier, and the header of `rules.txt` counts them. Manual and
  conformance roots must be declared in `SeaM`.

The types the statements quantify over are read, the pointer and companion
ones included (`PTy`, `Value`, `Environment`, `EnvRel`, `observe`, the keyed
environments). Rule side-condition vocabulary (`inFootprint`, `aAlign`, the
index promise predicates) is in the rules tier. `aInb` and `layout` occur only
in `SeaMTest` and in `Derivation.skipPlacedObjects`, which the theorem map does
not name, so they are in no tier.

Entries are grouped; a group or an entry may carry a `"why"` field. Each
`cut` entry needs one.

## Surfaces

`just surface` writes `audit/surface/{manual,conformance,rules}.txt`. Each line
has the format of the statement manifest (`just manifest`): name, kind, universe
parameters, type, type hash, value hash for definitions, axioms. Lines are
sorted; a short header gives the counts.

A tier is the closure of its roots through types and definition values:

- a theorem root contributes its statement, never its proof; a theorem met
  inside another constant's type or value is a proof and is not followed;
- an inductive brings its constructors, and declarations Lean derives from an
  inductive (`rec`, `casesOn`, `noConfusion`, `ctorIdx`, ...) count as the
  inductive itself;
- the walk stops at constants outside `SeaM` (Lean, Std, Init), which are not
  listed;
- the manual closure stops at the conformance roots: a conformance root named in
  a manual statement is checked by tests, not read;
- the manual closure also stops at the `cut` judgments of `manual.json`, and
  at their constructors. A judgment is cut when it occurs only as a hypothesis
  of the manual statements: the kernel proves their conclusion for every
  inhabitant, so the reader need not know which inhabitants exist. The surface
  computation fails on a cut entry that is not a Prop-valued inductive, that
  the manual walk never meets, that it meets outside a theorem statement, or
  that occurs in a manual theorem other than as the head of a top-level
  hypothesis. `RangeDerivation` needs no
  entry: it is reached only through `SMapDerivation`. The cut judgments are
  rules-tier roots, so a change to their constructors shows in `rules.txt`;
- a constant in several closures belongs to the first of manual, conformance,
  rules.

A definition value is hashed with its proofs erased: each subterm whose type
is a proposition is replaced by a placeholder applied to that proposition. So
a change to a proof, inside a theorem or inside a definition, normally changes
no surface (a re-proof whose inferred proposition differs syntactically shows
as a value change); a new lemma that no root uses changes no surface; and a
change to the body of a definition in a tier, or to a proposition it proves,
changes that tier's surface.

## Gate and sign-off

`just surface-check` (part of `just check`) regenerates the surfaces into a
temporary directory and fails on any difference with the checked-in files. It
also fails when the SHA-256 of `audit/surface/manual.txt` differs from
the hash in `audit/manual.accepted`:

    manual audit surface changed: review the diff, then `just surface-accept`

The first line of `audit/manual.accepted` gives the status of that hash:
`status: provisional` for a baseline nobody has reviewed, `status: reviewed`
once the owner has read the surface. `just surface-accept` records the current
hash as provisional; `just surface-accept reviewed`, run only after the
owner's review of the diff of `audit/surface/manual.txt`, records it as
reviewed. The generated chapters read the status from the file. A change to the conformance or rules surface needs only
the regenerated files.

## Conformance coverage

`just conformance-coverage` (part of `just check`) backs the conformance tier
with a mechanical check over the committed evidence of the last conformance
run (`conformance/pointer/evidence/summary.json`). Every constructor of every
inductive in `conformance.txt` must occur in a conformance case, directly from
an importer or as the image of one under the Lean translations the suite
applies (`Pointer.Term.erase`, `MapExpr.expand`, ...), or be listed in
`conformance/coverage.json` under `awaiting_evidence` with a reason. Every
definition root must be executed by the suite, tied to an executed root by a
named theorem or by its definition, or be listed as `awaiting` evidence with a
reason. A listed constructor that becomes covered fails the gate, so the list
shrinks when the evidence grows. `conformance/coverage.py` describes the steps
and `coverage.json` the limits of the evidence.

The manual tier holds only what has no other known way to be accepted.
Anything conformance testing can validate belongs to the conformance tier,
even before a test exists: it is then listed as awaiting conformance evidence
and stays unaudited, like a rewrite awaiting replay, until testing for it
exists and is agreed adequate. Nobody reads it in its place.

## Docstrings

Every manual-tier declaration needs a docstring starting with `Audit:` that says
what the declaration means for the claim. `just surface-docs` lists the
manual-tier declarations that lack one (constructors, projections, instances,
matchers and other generated names are exempt).
