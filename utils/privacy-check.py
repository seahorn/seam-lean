#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Check publishable source files for machine-local and unpublished provenance.

Run from any directory:
    python3 utils/privacy-check.py [--root DIR] [--terms FILE] [--exclude PREFIX]...
Optional project-specific regexes come from FILE, $SEA_PRIVACY_TERMS,
ROOT/.privacy-terms or, in a linked worktree, the main worktree's file.
Use one regex per line; blank lines and lines starting with # are ignored.
Keep that file untracked. Missing default files are allowed.
Scans tracked files (including staged additions), using working-tree contents.
Outside a Git checkout, scans the directory tree without Git metadata.
Build outputs, connected corpora and Git metadata are not publication inputs.
The prose rules (review labels, names, reviewer phrases, milestone labels)
apply to prose only:
Markdown and other text files in full, Lean and Python comments, docstrings
and string literals, and the document part of Verso sources except its
```lean blocks. Lean and Python code, where a name can look like a review
label, is not prose. Where the scanner cannot tell code from prose, the text
is prose.
This is a guard against known classes of accidental disclosure, not a secret
scanner. New findings should add a precise pattern and a regression case.
"""

import argparse
import io
import os
import re
import subprocess
import sys
import tokenize
from pathlib import Path

# Detection vocabulary is intentionally explicit. This declaration block is
# excluded from generic rules, but local terms are checked everywhere.
# BEGIN DETECTION VOCABULARY
PATTERNS = {
    "local-path": r"(?<![\w%/])(?:~?/(?:ag|tmp|home|Users)/)[^\s\"'<>`]*",
    "private-notes": r"\b(?:journal/|loose-ends/|handoff[ -]notes?|notebook)\b",
    "review-provenance": r"\b(?:reviews?\s+(?:round\s+)?(?:R)?\d+|round\s+\d+)\b",
    "review-label": r"(?-i:\bR\d{1,3}(?:-\d+)?\b)",
    "plan-label": r"\b(?:plan\s+(?:[A-Z]\.?\d+(?:\.\d+)*|\d+(?:\.\d+)*|step\b)|(?<![\w.])phase\s+\d+)\b",
    "decision-date": r"\b20\d{2}-[01]\d-[0-3]\d\b",
    "person-name": r"(?-i:\b(?:Arie|Claude)\b)",
    "review-phrase": r"\b(?:the\s+reviewers?|review\s+rounds?)\b",
    # Milestone and question labels of a plan (C3, Q1).
    "milestone-label": r"(?-i:\b[CQ][1-9]\b)",
    # A directory named after the worktrees it holds (`<repo>-wt/`).
    "local-worktree": r"(?<![\w.-])[\w.]+(?:-[\w.]+)*-wt(?![\w-])",
}
# Rules about how a text was written. They apply to prose only: code
# identifiers such as `R0` or `Plan 2` look alike.
PROSE_RULES = {
    "review-provenance",
    "review-label",
    "plan-label",
    "person-name",
    "review-phrase",
    "milestone-label",
}
# The attribution trailer of a commit message names the assistant on purpose.
# It is exempt in commit messages (COMMIT_MESSAGE.md) only.
ATTRIBUTION = re.compile(
    r"Co-Authored-By: Claude [A-Z][\w.-]*(?: [\w.-]+)? <noreply@anthropic\.com>"
)
BARE_ROUND = re.compile(r"round\s+\d+", re.I)
# Labels that can also be Lean names (`R0`, `C1`): exempt in Lean names and
# in code spans of Lean comments.
LABEL_RULES = {"review-label", "milestone-label"}
# END DETECTION VOCABULARY
RULES = {name: re.compile(pattern, re.I) for name, pattern in PATTERNS.items()}


def load_terms(path):
    """Read optional local regexes; invalid patterns fail instead of being skipped."""
    return [
        re.compile(line.strip(), re.I)
        for line in path.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]


def quoted(segment):
    """The contents of SEGMENT when it is one quoted string literal, else None."""
    text = segment.strip()
    if len(text) >= 2 and text[0] == text[-1] and text[0] in "'\"":
        return text[1:-1]
    return None


def code_spans(lines, region):
    """Markdown code spans of a comment or document REGION, as column ranges.

    REGION is a list of (row, start, end) pieces in order, one per line. A
    run of N backticks opens a span that the next run of exactly N backticks
    closes, across line ends but not across a blank line. A run without a
    closing run is literal text, so a stray backtick hides nothing.
    """
    text, offsets = "", []
    for row, start, end in region:
        if offsets:
            text += "\n"
        offsets.append((len(text), row, start, end))
        text += lines[row][start:end]
    result = {}
    position = 0
    while True:
        opening = re.compile(r"`+").search(text, position)
        if not opening:
            return result
        closing = re.compile(
            r"(?<!`)" + opening.group() + r"(?!`)|\n[ \t]*\n"
        ).search(text, opening.end())
        if not closing or closing.group().startswith("\n"):
            position = opening.end()
            continue
        for offset, row, start, end in offsets:
            first = max(opening.start(), offset) - offset
            last = min(closing.end(), offset + end - start) - offset
            if first < last:
                result.setdefault(row, []).append((start + first, start + last))
        position = closing.end()


class LeanProse:
    """Prose ranges of a Lean file, scanned with its state carried across lines.

    Comments (`--`, nested `/- -/`, docstrings), string literals (also raw
    and multi-line ones) and the document part of a Verso `#doc` section are
    prose; Lean code, including the ```lean blocks of a document, is not.
    Every other fenced block of a document is prose.
    """

    def __init__(self, lines):
        self.lines = lines
        self.ranges = {}  # row -> [(start, end)] of prose
        self.code = {}  # row -> [(start, end)] of code spans in comments
        self.regions = []  # (markdown, [(row, start, end)]) per comment or string
        self.region = None  # the open region
        self.depth = 0  # open block-comment depth
        self.close = None  # the delimiter that closes an open string
        self.scan_file()
        for markdown, region in self.regions:
            if markdown:
                for row, spans in code_spans(self.lines, region).items():
                    self.code.setdefault(row, []).extend(spans)

    def in_code(self):
        return not self.depth and self.close is None

    def piece(self, row, start, end, markdown=True):
        if self.region is None:
            self.region = []
            self.regions.append((markdown, self.region))
        self.region.append((row, start, end))
        if start < end:
            self.ranges.setdefault(row, []).append((start, end))

    def end_region(self):
        self.region = None

    def scan_file(self):
        document = False
        fence = None  # the open fence of a document block, or None
        lean_block = False
        for row, line in enumerate(self.lines):
            stripped = line.lstrip()
            if not document:
                if self.in_code() and line.startswith("#doc"):
                    document = True
                    self.piece(row, 0, len(line))
                else:
                    self.scan_line(row)
                continue
            if fence is None:
                opening = re.match(r"`{3,}", stripped)
                if opening:
                    fence = opening.group()
                    info = stripped[len(fence) :]
                    lean_block = re.match(r"lean(?![\w.!?'])", info) is not None
                    # The fence line is prose; a block starts a new region.
                    self.end_region()
                    self.piece(row, 0, len(line), markdown=False)
                    if lean_block:
                        self.end_region()
                    continue
                self.piece(row, 0, len(line))
                continue
            closes = re.fullmatch(fence + r"`*\s*", stripped)
            if lean_block:
                if closes and self.in_code():
                    fence = None
                    self.end_region()
                    self.piece(row, 0, len(line), markdown=False)
                    self.end_region()
                else:
                    self.scan_line(row)
                continue
            # A block in another language is prose, without code spans.
            self.piece(row, 0, len(line), markdown=False)
            if closes:
                fence = None
                self.end_region()

    def scan_line(self, row):
        line = self.lines[row]
        j = 0
        while j < len(line):
            if self.depth:
                j = self.comment(row, j, j)
            elif self.close is not None:
                j = self.string(row, j, j)
            elif line.startswith("--", j):
                self.piece(row, j, len(line))
                self.end_region()
                return
            elif line.startswith("/-", j):
                self.depth = 1
                j = self.comment(row, j, j + 2)
            elif line[j] == "'" and line[j + 1 : j + 2] in ('"', "\\"):
                # A character literal: '"' or an escape such as '\"'.
                end = line.find("'", j + 2)
                j = end + 1 if end > 0 else j + 1
            elif line[j] == '"':
                self.close = '"'
                j = self.string(row, j, j + 1)
            elif (raw := re.compile(r'r(#*)"').match(line, j)) and not (
                j and (line[j - 1].isalnum() or line[j - 1] in "_'!?.")
            ):
                self.close = '"' + raw.group(1)
                j = self.string(row, j, raw.end())
            else:
                j += 1
        # An open comment or string continues on the next line.

    def comment(self, row, begin, j):
        """Scan block-comment text from J; the region piece starts at BEGIN."""
        line = self.lines[row]
        while j < len(line) and self.depth:
            if line.startswith("/-", j):
                self.depth, j = self.depth + 1, j + 2
            elif line.startswith("-/", j):
                self.depth, j = self.depth - 1, j + 2
            else:
                j += 1
        self.piece(row, begin, j)
        if not self.depth:
            self.end_region()
        return j

    def string(self, row, begin, j):
        """Scan string text from J; the region piece starts at BEGIN."""
        line = self.lines[row]
        if self.close == '"':
            while j < len(line) and line[j] != '"':
                j += 2 if line[j] == "\\" else 1
            closed = j < len(line)
            j = min(j + 1, len(line))
        else:
            found = line.find(self.close, j)
            closed = found >= 0
            j = found + len(self.close) if closed else len(line)
        # String text is prose, but its backticks quote nothing.
        self.piece(row, begin, j, markdown=False)
        if closed:
            self.close = None
            self.end_region()
        return j


def python_prose(text, lines):
    """Prose ranges of a Python file: comments and string literals.

    An f-string is prose as a whole, with its replacement fields.
    Returns None when the file does not tokenize; then every line is prose.
    """
    ranges = {}
    try:
        tokens = list(tokenize.generate_tokens(io.StringIO(text).readline))
    except (tokenize.TokenError, SyntaxError):
        return None
    fstring_start = getattr(tokenize, "FSTRING_START", -1)
    fstring_middle = getattr(tokenize, "FSTRING_MIDDLE", -1)
    fstring_end = getattr(tokenize, "FSTRING_END", -1)
    opened = []
    for token in tokens:
        if token.type == fstring_start:
            opened.append(token.start)
            continue
        if token.type == fstring_end and opened:
            begin, end = opened.pop(), token.end
        elif token.type in (tokenize.COMMENT, tokenize.STRING, fstring_middle):
            begin, end = token.start, token.end
        else:
            continue
        if opened:
            continue  # Inside an f-string, which is prose as a whole.
        (first, start), (last, stop) = begin, end
        for row in range(first - 1, min(last, len(lines))):
            low = start if row == first - 1 else 0
            high = stop if row == last - 1 else len(lines[row])
            if low < high:
                ranges.setdefault(row, []).append((low, high))
    return ranges


def prose_spans(path, text, lines):
    """Return (prose, code): row -> [(start, end)] column ranges, or None.

    PROSE None means every line is prose throughout. Files in a language
    without a scanner here are prose throughout, so a new file type is
    over-reported rather than skipped. CODE marks Markdown code spans in
    Lean comments and documents, where a review label can be a Lean name.
    """
    if path.endswith(".lean"):
        scanner = LeanProse(lines)
        return scanner.ranges, scanner.code
    if path.endswith(".py") or path == "utils/hooks/pre-push":
        return python_prose(text, lines), {}
    return None, {}


def findings(path, text, local_terms=()):
    """Return (line number, category, matched text), with narrow public exceptions."""
    in_vocabulary = False
    in_authors = False
    lean = path.endswith(".lean")
    lines = text.splitlines()
    prose, code = prose_spans(path, text, lines)
    for number, line in enumerate(lines, 1):
        if path == "utils/privacy-check.py":
            if line == "# BEGIN DETECTION VOCABULARY":
                in_vocabulary = True
                continue
            if line == "# END DETECTION VOCABULARY":
                in_vocabulary = False
                continue
        if path == "README.md" and line.startswith("## "):
            in_authors = line == "## Authors"
        # The contributor instruction filename is public, not an attribution.
        scan = line.replace("CLAUDE.md", "CONTRIBUTOR_FILE")
        for category, regex in list(RULES.items()) + [
            ("local-term", r) for r in local_terms
        ]:
            if in_vocabulary and category != "local-term":
                continue
            if (
                category == "person-name"
                and path == "COMMIT_MESSAGE.md"
                and ATTRIBUTION.fullmatch(line.strip())
            ):
                continue
            # The credits name the authors on purpose: AUTHORS and the README's
            # Authors section. Every other rule still applies there.
            if category == "person-name" and (
                path == "AUTHORS" or (path == "README.md" and in_authors)
            ):
                continue
            if category in PROSE_RULES and prose is not None:
                segments = prose.get(number - 1, [])
            else:
                segments = [(0, len(scan))]
            for start, end in segments:
                for match in regex.finditer(scan[start:end]):
                    column = start + match.start()
                    if category in LABEL_RULES and lean and lean_name(
                        scan, start, column, code.get(number - 1, [])
                    ):
                        continue
                    # A string literal that is only the label is a key in code
                    # (a test case name), not a plan reference.
                    if (
                        category == "milestone-label"
                        and quoted(scan[start:end]) == match.group()
                    ):
                        continue
                    # Lean proofs describe the rounds of an algorithm (an
                    # elimination loop); a numbered review is still found there.
                    if category == "review-provenance" and lean and BARE_ROUND.fullmatch(
                        match.group()
                    ):
                        continue
                    yield number, category, match.group()


def lean_name(line, start, column, code):
    """A label match (LABEL_RULES) at COLUMN that is a Lean name.

    It is qualified (`<ns>.X`, with the dot in the same prose range, which
    starts at START), or inside a Markdown code span of a comment. A review
    label is prose, never qualified and never quoted as code.
    """
    if column > start and line[column - 1] == ".":
        return True
    return any(low <= column < high for low, high in code)


def source_files(root):
    result = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--is-inside-work-tree"],
        capture_output=True,
        text=True,
    )
    if result.returncode:
        if "not a git repository" not in result.stderr:
            raise RuntimeError(result.stderr.strip())
        return sorted(
            str(path.relative_to(root))
            for path in root.rglob("*")
            if ".git" not in path.relative_to(root).parts
            and (path.is_file() or path.is_symlink())
        )
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "--cached", "-z"],
        check=True,
        capture_output=True,
    )
    return sorted(set(result.stdout.decode().split("\0")) - {""})


def default_terms(root):
    """ROOT/.privacy-terms, else that of the main worktree, if present.

    Linked worktrees share the main worktree's file, as in publish.py.
    """
    candidates = [root / ".privacy-terms"]
    result = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--path-format=absolute", "--git-common-dir"],
        capture_output=True,
        text=True,
    )
    if not result.returncode:
        candidates.append(Path(result.stdout.strip()).parent / ".privacy-terms")
    return next((path for path in candidates if path.is_file()), None)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parent.parent
    )
    parser.add_argument(
        "--terms",
        type=Path,
        default=os.environ.get("SEA_PRIVACY_TERMS") or None,
        help="local regex file (default: $SEA_PRIVACY_TERMS, else ROOT/.privacy-terms, "
        "else that of the main worktree)",
    )
    parser.add_argument(
        "--exclude",
        action="append",
        default=[],
        metavar="PREFIX",
        help="skip tracked paths under PREFIX (repeatable)",
    )
    args = parser.parse_args()
    terms_path = args.terms or default_terms(args.root)
    try:
        local_terms = load_terms(terms_path) if terms_path else []
    except (OSError, re.error) as error:
        parser.error(f"cannot load terms: {error}")
    count = 0
    excluded = [prefix.rstrip("/") + "/" for prefix in args.exclude]
    for name in source_files(args.root):
        if any((name + "/").startswith(prefix) for prefix in excluded):
            continue
        if Path(name).name == ".privacy-terms":
            # The private vocabulary itself must stay untracked.
            print(f"{name}:1: tracked-terms: .privacy-terms")
            count += 1
            continue
        path = args.root / name
        if not path.is_file() and not path.is_symlink():
            continue
        # Check the link text rather than following links outside the tree.
        if path.is_symlink():
            text = str(path.readlink())
        else:
            data = path.read_bytes()
            if b"\0" in data:
                continue
            text = data.decode("utf-8", errors="replace")
        for number, category, match in findings(name, text, local_terms):
            print(f"{name}:{number}: {category}: {match}")
            count += 1
    print(f"privacy: {count} finding(s)")
    return int(count != 0)


if __name__ == "__main__":
    sys.exit(main())
