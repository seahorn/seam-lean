# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# Recipes that take *args pass them to the script as "$@", so quoting survives.
set positional-arguments

# Run `just --list` by default.
default:
    @just --list

export LEAN_NUM_THREADS := env_var_or_default("LEAN_NUM_THREADS", "8")

# Build the SeaM and SeaMTest libraries.
build:
    lake build

# Fail if any SeaM/SeaMTest constant uses an axiom outside propext, Classical.choice, Quot.sound.
axioms:
    lake env lean --run scripts/AxiomGate.lean

# Print the statement manifest (default roots: library and tests).
manifest *roots="SeaM.lean SeaM SeaMTest.lean SeaMTest":
    lake env lean --run scripts/StatementManifest.lean {{roots}}

# Regenerate the audit surfaces in audit/surface from the root lists.
surface:
    lake env lean --run scripts/StatementManifest.lean --surface audit/surface

# Fail if the audit surfaces are stale or the manual surface lacks the maintainer's sign-off.
surface-check:
    #!/usr/bin/env bash
    set -euo pipefail
    tmp=$(mktemp -d -t seam-surface.XXXXXX)
    trap 'rm -rf "$tmp"' EXIT
    lake env lean --run scripts/StatementManifest.lean --surface "$tmp"
    if ! diff -ru audit/surface "$tmp"; then
        echo "audit surfaces are out of date: run \`just surface\` and review the diff"
        exit 1
    fi
    status=$(sed -n '1s/^status: //p' audit/manual.accepted)
    case "$status" in provisional|reviewed) ;; *)
        echo "audit/manual.accepted: first line must be \`status: provisional\` or \`status: reviewed\`"; exit 1;; esac
    want=$(awk '!/^status:/ {print $1; exit}' audit/manual.accepted)
    have=$(sha256sum audit/surface/manual.txt | awk '{print $1}')
    if [ "$want" != "$have" ]; then
        echo "manual audit surface changed: review the diff, then \`just surface-accept\`"
        exit 1
    fi
    echo "audit surfaces: PASS (manual surface accepted, status $status)"

# Record the current manual surface in audit/manual.accepted with a status: `provisional` (default, a
# baseline nobody has reviewed) or, only after the owner's review, `just surface-accept reviewed`.
surface-accept status="provisional":
    #!/usr/bin/env bash
    set -euo pipefail
    case "{{status}}" in provisional|reviewed) ;; *)
        echo "usage: just surface-accept [provisional|reviewed]"; exit 2;; esac
    { echo "status: {{status}}"; sha256sum audit/surface/manual.txt; } > audit/manual.accepted
    echo "audit/manual.accepted: status {{status}}"
    # The trust ledger and the tiers chapter quote the status; regenerate them.
    python3 validation/closure/ledger.py
    python3 scripts/tiers_chapter.py

# List manual-tier declarations without an `Audit:` docstring.
surface-docs:
    #!/usr/bin/env bash
    set -euo pipefail
    tmp=$(mktemp -d -t seam-surface.XXXXXX)
    trap 'rm -rf "$tmp"' EXIT
    lake env lean --run scripts/StatementManifest.lean --surface "$tmp" --missing-docs

# Fail unless every constructor of the conformance tier occurs in a conformance case or is listed as
# awaiting conformance evidence, and every definition root is executed, tied to an executed root, or listed
# (conformance/coverage.json).
# `--report` lists the coverage per inductive and root.
conformance-coverage *args:
    python3 conformance/coverage.py "$@"

# Python unit tests of the importers and the conformance harness (no sea-mlir needed).
unit:
    #!/usr/bin/env bash
    set -euo pipefail
    for d in validation conformance conformance/pointer conformance/solver m3; do
        (cd "$d" && python3 -m unittest discover -s . -p 'test*.py')
    done

# Solver lane: Target.eval vs sea-expr-eval (C++ Expr -> z3) and z3 on SMT-LIB; writes
# conformance/solver/evidence. Needs a sea-mlir build with bin/sea-expr-eval (not in check).
# Args: --sea <checkout> (default ../sea-mlir-conf), --build <dir> (default <sea>/build-release), --no-evidence.
solver-conformance *args:
    python3 conformance/solver/run.py "$@"

# Build and check the Verso manual (needs a built Verso checkout at ../verso).
verso:
    python3 scripts/build_verso.py
    python3 scripts/check_verso.py

# Run all gates in order: build, axioms, audit surfaces, unit tests, conformance coverage, verso.
check: build axioms surface-check unit utils-tests conformance-coverage verso

# Check the SPDX header of every code file (utils/spdx.py; REUSE.toml lists the files without one).
spdx:
    python3 utils/spdx.py --check

# Add or repair missing or wrong SPDX headers.
spdx-fix:
    python3 utils/spdx.py --fix

# Private regexes come from $SEA_PRIVACY_TERMS or an untracked .privacy-terms. Args: --exclude PREFIX.
# Scan tracked files for local paths, dates, private labels and names in prose (CONTRIBUTING.md).
privacy *args:
    python3 utils/privacy-check.py "$@"

# Args: --sea-mlir <clone> (default $SEA_MLIR_DIR, else ../sea-mlir), --history <clone>, --exclude PREFIX.
# Fail on a commit cited in tracked files that is not on public main (sea-mlir or seam-lean).
cited-shas *args:
    python3 utils/cited-shas.py "$@"

# Check all unpublished commits, then push the checked branch (CONTRIBUTING.md).
publish branch *args:
    python3 utils/publish.py "$@"

# Install the public-remote pre-push guard; refuses to overwrite a different hook.
install-hooks:
    python3 utils/publish.py --install-hook

# Tests of the publication tools (no network, no sea-mlir needed).
utils-tests:
    python3 utils/tests/privacy-check.py utils/privacy-check.py
    python3 utils/tests/publish.py utils/publish.py
    python3 utils/tests/cited-shas.py utils/cited-shas.py

# Parity coverage: C++ rewrite labels and unlabeled decision sites (validation/closure/sites.json: every
# sea-mlir source classified) vs the Lean map; fails closed; regenerates ProductionMappingAudit.lean;
# checks that the trust ledger chapter is current.
# Args: --production <sea-mlir checkout> (default ../sea-mlir), --rev <rev> (default HEAD).
coverage *args:
    python3 validation/closure/inventory.py "$@"
    lake env lean ProductionMappingAudit.lean > /dev/null
    python3 validation/closure/ledger.py --check

# Regenerate the trust ledger chapter (docs/verso/Audit/TrustLedger.lean) from the audit and
# closure data; fails closed on a malformed or unclassified row. `just ledger --check`: fail if stale.
ledger *args:
    python3 validation/closure/ledger.py "$@"

# Regenerate the reading-list chapter (docs/verso/Audit/Tiers.lean) from the audit surfaces and
# conformance/coverage.json; fails on a manual-surface declaration in no group. `just tiers --check`: fail if stale.
tiers *args:
    python3 scripts/tiers_chapter.py "$@"

# Replay A: prove each exported rule firing of the m3 programs in Lean with bv_decide (not in check).
# Writes m3/results (ignored). Args: --build <sea-mlir build> (default ../sea-mlir-conf/build-release),
# --program/--lane (repeatable), --evidence <file> (summary to commit, e.g. m3/evidence/replay-a.json).
replay-a *args:
    python3 m3/replay_a.py "$@"

# Differential fuzzing of sea-vc --seam with the premise oracle (not in check).
# Args: run [--time S] [--jobs J] [--seed K] [--out DIR] | min FILE VARIANT | check FILE [VARIANT...].
# Tools from $SEA_MLIR_BIN (default ../sea-mlir/build/bin).
fuzz *args:
    python3 validation/fuzz/fuzz.py "$@"
