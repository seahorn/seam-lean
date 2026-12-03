#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Exercise the scanner with generated disclosure fixtures and a scratch tree."""

import importlib.util
import subprocess
import sys
import os
import tempfile
from pathlib import Path

spec = importlib.util.spec_from_file_location("privacy_check", sys.argv[1])
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

# Construct fixture data so the publication scan does not flag this test itself.
person = "Example Person"
local = "/" + "home" + "/developer/project"
examples = [
    local,
    "/" + "ag" + "/project",
    "/" + "tmp" + "/scratch",
    "journal" + "/entry.md",
    "note" + "book",
    "review " + "31",
    "accepted in reviews " + "18-20",
    "R" + "23",
    "round " + "3",
    "2026" + "-11-02",
    "plan " + "B.1",
    "plan " + "B2",
    "plan " + "2.3",
    "plan " + "step",
    "phase " + "4",
    "Phase " + "2",
    "in phase " + "3 we",
]
for value in examples:
    assert list(module.findings("docs/example.md", value)), value
# A dotted or longer identifier ending in phase is a name, not a label.
for value in ["vc.phase " + "1", "--log=vc.phase " + "2>&1", "subphase " + "2"]:
    assert not list(module.findings("docs/example.md", value)), value

terms = [module.re.compile("Example Person"), module.re.compile("examplehost")]
vocabulary = "# BEGIN DETECTION VOCABULARY\nexamplehost\n# END DETECTION VOCABULARY"
assert list(module.findings("utils/privacy-check.py", vocabulary, terms))
assert not list(module.findings("code.cpp", "private: // libraries; hasTrait; r23"))
assert list(module.findings("docs/x.md", "date: " + "2026" + "-10-30"))
assert not list(module.findings("test.test", "%t/home/results; CLAUDE.md"))
# Lean: a review label in a comment or docstring line is found; a Lean name
# (qualified, or in a code span) that looks like one is not.
label = "R" + "12"
for value in [
    "-- fixed in " + label,
    "/-! " + label + " found it",
    "/-- A list:\n* " + label + " found it -/",
]:
    assert list(module.findings("SeaM/X.lean", value)), value
for value in [
    "* `<ns>.A : Prog`, the program, with body `<ns>." + label + "`;",
    "/-- `" + label + "`, the body. -/",
    "/-- A proof of `WF hi " + label + " lo`. -/",
    "-- see Foo." + label + " below",
]:
    assert not list(module.findings("SeaM/X.lean", value)), value
# Outside Lean files the rule is unchanged.
assert list(module.findings("docs/x.md", "`<ns>." + label + "`"))


def hits(path, text):
    return [(number, category) for number, category, _ in module.findings(path, text)]


# The prose rules skip Lean code, where names can look like review labels.
registry = "R" + "0"
review = "Review " + "27"
plan = "Plan " + "2"
for value in [
    "def " + registry + " : Registry := []",
    "  simp only [" + registry + ", Obj.contains, distance]",
    "theorem t : InObject B0 " + registry + " ρ x := by",
    "def P : " + plan + " where",
    'def x := "--" ++ ' + registry,
]:
    assert not hits("SeaM/X.lean", value), value
# A comment after code is prose; the code before it is not.
assert hits("SeaM/X.lean", "def " + registry + " := 1 -- fixed in " + label) == [
    (1, "review-label")
]
# Every line of a docstring or nested block comment is prose, not only its first.
docstring = "/-- The registry.\n" + label + " asked for it. -/\ndef " + registry + " := 1"
assert hits("SeaM/X.lean", docstring) == [(2, "review-label")]
nested = "/- outer /- inner -/\n" + review + " -/ def " + registry + " := 1"
assert hits("SeaM/X.lean", nested) == [(2, "review-provenance")]
# A string literal is prose.
assert hits("SeaM/X.lean", 'def m := "see ' + label + '"') == [(1, "review-label")]
# In Lean a bare `round N` is a round of an algorithm; a numbered review is
# still review provenance there. Elsewhere `round N` is found.
rounds = "Round " + "1 drops `x = 5`; round " + "2 keeps it."
assert not hits("SeaMTest/X.lean", "/-- " + rounds + " -/")
assert (1, "review-provenance") in hits("SeaMTest/X.lean", "-- fixed in review " + "round " + "3")
assert hits("SeaMTest/X.lean", "-- " + review) == [(1, "review-provenance")]
assert hits("docs/x.md", rounds) == [(1, "review-provenance"), (1, "review-provenance")]
# A Verso document is prose, except its fenced code.
verso = "\n".join(
    [
        "import VersoManual",
        "def " + registry + " := 1",
        '#doc (Manual) "Title" =>',
        "As " + label + " asked, `" + registry + "` is a name.",
        "```lean",
        "def " + registry + " := 2 -- " + review,
        "```",
        "After " + review + ".",
    ]
)
assert hits("docs/verso/Audit/X.lean", verso) == [
    (4, "review-label"),
    (6, "review-provenance"),
    (8, "review-provenance"),
]
# Python: comments and strings are prose, code is not.
python = (
    registry + " = 1  # " + label + "\n"
    'def f():\n    """' + review + ' docstring."""\n    return ' + registry + "\n"
)
assert hits("conformance/x.py", python) == [(1, "review-label"), (3, "review-provenance")]
# Names and reviewer phrases are prose rules too.
arie, claude = "Ar" + "ie", "Clau" + "de"
for value in [
    arie + "'s decision",
    "reported by " + claude,
    "the review" + "er observed",
    "the review" + "ers",
    "review " + "round",
]:
    assert hits("docs/x.md", value), value
assert hits("SeaM/X.lean", "-- per " + arie) == [(1, "person-name")]
assert not hits("SeaM/X.lean", "def " + arie + " := 1")
assert not hits("docs/x.md", "CLAUDE" + ".md and a review" + "er's checklist")
# The attribution trailer of a commit message is public; other mentions are not.
trailer = "Co-Authored-By: " + claude + " Opus 5.5 <noreply@anthropic.com>"
assert not hits("COMMIT_MESSAGE.md", "fix: x\n\n" + trailer)
assert hits("COMMIT_MESSAGE.md", "fix: x, as " + claude + " found\n\n" + trailer) == [
    (1, "person-name")
]
# The trailer is exempt in commit messages only, and only in its exact form.
assert hits("docs/x.md", trailer) == [(1, "person-name")]
for value in [
    "Co-Authored-By: " + claude + " and " + arie + " <noreply@anthropic.com>",
    "Co-Authored-By: " + claude + " Opus 5.5 by me <noreply@anthropic.com>",
]:
    assert hits("COMMIT_MESSAGE.md", value), value
# Only a ```lean block of a Verso document is code; any other block is prose.
for fence in ["```", "```text", "```output", "````lean"[:3] + "leanTerm"]:
    document = "\n".join(
        ['#doc (Manual) "Title" =>', fence, "def " + registry + " := 2", "```", "After."]
    )
    assert hits("docs/verso/X.lean", document) == [(3, "review-label")], fence
# A fence closes on a run at least as long as its opening one.
document = "\n".join(
    ['#doc (Manual) "Title" =>', "````lean", "```", "def " + registry + " := 2", "````", label]
)
assert hits("docs/verso/X.lean", document) == [(6, "review-label")]
# A multi-line Lean string is prose on every line, and code resumes after it.
assert hits("SeaM/X.lean", 'def m := "first\n' + label + ' second"\ndef ' + registry + " := 1") == [
    (2, "review-label")
]
assert hits("SeaM/X.lean", 'def m := r#"a "quoted"\n' + label + '"#\ndef ' + registry + " := 1") == [
    (2, "review-label")
]
# A code span is read across line ends; a stray backtick quotes nothing.
assert not hits("SeaM/X.lean", "/-- The body `<ns>.A\n" + label + "` of it. -/")
assert hits("SeaM/X.lean", "/-- A `stray backtick.\nAs " + label + " asked. -/") == [
    (2, "review-label")
]
assert hits("SeaM/X.lean", "/-- The `body\nfoo` and " + label + " `y`. -/") == [(2, "review-label")]
# Only review labels are exempt in code spans; other prose rules still apply.
for value in ["/-- See `" + "review " + "31`. -/", "-- `" + arie + "`"]:
    assert hits("SeaM/X.lean", value), value
# Python f-strings are prose, including their replacement fields.
assert hits("utils/x.py", 'x = f"as ' + label + ' asked {y}"') == [(1, "review-label")]
assert hits("utils/x.py", 'x = f"""{y}\n' + review + '"""') == [(2, "review-provenance")]
# Only the Python pre-push hook is read as Python; other hooks are prose.
assert not hits("utils/hooks/pre-push", registry + " = 1")
assert hits("utils/hooks/pre-commit", registry + "=1") == [(1, "review-label")]
# The credits name the authors: AUTHORS and the README's Authors section, and
# only the person-name rule is lifted there.
credits = "Built by " + arie + " with " + claude + "."
assert not hits("AUTHORS", credits)
assert hits("AUTHORS", credits + " " + label) == [(1, "review-label")]
readme = "\n".join(["# T", credits, "## Authors", credits, "## License", credits])
assert hits("README.md", readme) == [(2, "person-name"), (2, "person-name"),
                                     (6, "person-name"), (6, "person-name")]
assert hits("docs/README.md", "## Authors\n" + credits) == [(2, "person-name"), (2, "person-name")]
assert hits("README.md", "## Authors\n" + local)[0] == (2, "local-path")
# Milestone and question labels of a plan are prose labels; a Lean name, a
# string literal that is only the label, or a lower-case word is not one.
milestone, question = "C" + "4", "Q" + "1"
for value in ["the " + milestone + " coverage table", "(" + question + ")",
              "part of the " + question + " decision"]:
    assert hits("docs/x.md", value) == [(1, "milestone-label")], value
assert hits("SeaM/X.lean", "-- see " + milestone) == [(1, "milestone-label")]
assert hits("conformance/x.py", "x = 1  # " + milestone + " row") == [(1, "milestone-label")]
for path, value in [
    ("SeaMTest/X.lean", "def " + milestone + " : Term 8 .bool := t"),
    ("SeaMTest/X.lean", "/-- `" + milestone + "` is false. -/"),
    ("validation/x.py", "out = run([('" + milestone + "', s5)])\nv = out['" + milestone + "']"),
    ("docs/x.md", "c" + "4 and q" + "1, C" + "10, C" + "0, AC" + "4"),
]:
    assert not hits(path, value), value
# A milestone label in a code span read across lines is a Lean name; an
# f-string is prose as a whole, so a label in it is found.
assert not hits("SeaMTest/X.lean", "/-- The body `<ns>.A\n" + milestone + "` of it. -/")
assert hits("conformance/x.py", "x = f'" + milestone + "'") == [(1, "milestone-label")]
# A directory named for the worktrees it holds is a local layout.
holder = "seam-lean" + "-wt"
for value in [holder, holder + "/feature/build", "x/sea-mlir" + "-wt/y", '"' + holder + '"']:
    assert hits("conformance/x.json", value) == [(1, "local-worktree")], value
for value in ["seam-lean", "swt", "wt/x", "seam-lean" + "-wtx", "bv" + "_wt"]:
    assert not hits("conformance/x.json", value), value
# A file type without a scanner is prose throughout.
assert hits("conformance/x.json", '{"' + registry + '": 1}') == [(1, "review-label")]

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    subprocess.run(["git", "init", "-q", directory], check=True)
    (root / "tracked.md").write_text("safe\n")
    (root / ".gitignore").write_text("generated/\n.privacy-terms\n")
    subprocess.run(["git", "-C", directory, "add", "."], check=True)
    (root / "generated").mkdir()
    (root / "generated" / "log").write_text(local)

    environment = dict(os.environ)
    environment.pop("SEA_PRIVACY_TERMS", None)

    def run(*extra, env=environment):
        return subprocess.run(
            [sys.executable, sys.argv[1], "--root", directory, *extra],
            text=True,
            capture_output=True,
            env=env,
        )

    assert run().returncode == 0  # Git metadata and ignored output are excluded.
    (root / "untracked.md").write_text(local)
    assert run().returncode == 0  # Untracked scratch files are not published.
    subprocess.run(["git", "-C", directory, "add", "untracked.md"], check=True)
    bad = run()
    assert bad.returncode == 1 and "untracked.md:1: local-path" in bad.stdout
    (root / "untracked.md").unlink()
    # The generic scanner works without local configuration.
    (root / "tracked.md").write_text("examplehost")
    assert run().returncode == 0
    terms_file = root / ".privacy-terms"
    terms_file.write_text("# synthetic local terms\n\nexamplehost\nexample-notes\n")
    assert len(module.load_terms(terms_file)) == 2
    assert run().returncode == 1
    (root / "tracked.md").write_text("example-notes")
    assert run().returncode == 1  # Working-tree contents, not the index snapshot.
    (root / "tracked.md").unlink()
    assert run().returncode == 0  # Staged-for-removal files need not exist.
    # Explicit files override the default; missing or invalid files fail closed.
    alternate = root / "generated" / "terms"
    alternate.write_text("other-example\n")
    (root / "tracked.md").write_text("other-example")
    assert run().returncode == 0
    assert run("--terms", str(alternate)).returncode == 1
    # The environment names the terms file when --terms is absent.
    assert run(env=dict(environment, SEA_PRIVACY_TERMS=str(alternate))).returncode == 1
    # Excluded prefixes are not scanned.
    assert run("--terms", str(alternate), "--exclude", "tracked.md").returncode == 0
    assert run("--terms", str(root / "missing")).returncode == 2
    alternate.write_text("[\n")
    assert run("--terms", str(alternate)).returncode == 2
    (root / "tracked.md").unlink()
    (root / "link").symlink_to(local)
    subprocess.run(["git", "-C", directory, "add", "link"], check=True)
    assert run().returncode == 1  # Check even a tracked dangling link's target.
    (root / "link").unlink()
    subprocess.run(["git", "-C", directory, "rm", "-q", "--cached", "link"], check=True)
    # A tracked terms file is itself a finding.
    terms_file.write_text("# synthetic local terms\n")
    subprocess.run(["git", "-C", directory, "add", "-f", ".privacy-terms"], check=True)
    tracked = run()
    assert tracked.returncode == 1 and "tracked-terms" in tracked.stdout
    subprocess.run(["git", "-C", directory, "rm", "-q", "--cached", ".privacy-terms"], check=True)
    # A linked worktree reads the main worktree's terms file.
    terms_file.write_text("examplehost\n")
    subprocess.run(["git", "-C", directory, "rm", "-q", "--cached", "untracked.md"], check=True)
    subprocess.run(
        ["git", "-C", directory, "-c", "user.name=T", "-c", "user.email=t@example.org", "-c", "commit.gpgsign=false",
         "commit", "-q", "-m", "base"],
        check=True,
    )
    with tempfile.TemporaryDirectory() as other:
        linked = Path(other) / "linked"
        subprocess.run(
            ["git", "-C", directory, "worktree", "add", "-q", str(linked)], check=True
        )
        (linked / "tracked.md").write_text("examplehost")
        subprocess.run(["git", "-C", str(linked), "add", "tracked.md"], check=True)
        result = subprocess.run(
            [sys.executable, sys.argv[1], "--root", str(linked)],
            text=True,
            capture_output=True,
            env=environment,
        )
        assert result.stdout.splitlines() == [
            "tracked.md:1: local-term: examplehost",
            "privacy: 1 finding(s)",
        ], result

# Source archives still receive a scan without requiring Git metadata.
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    (root / "source.md").write_text(local)
    result = subprocess.run(
        [sys.executable, sys.argv[1], "--root", directory],
        text=True,
        capture_output=True,
    )
    assert result.returncode == 1 and "source.md:1: local-path" in result.stdout
