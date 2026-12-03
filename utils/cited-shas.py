#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Check that every commit cited in tracked files is on a public main branch.

Run from any directory:
    python3 utils/cited-shas.py [--sea-mlir DIR] [--history DIR]... [--exclude PREFIX]...

A candidate is a word of 7 to 40 hexadecimal digits, in either case. It may
follow an underscore or the `-g` of `git describe` output. Every candidate is
resolved in this repository, in a sea-mlir clone (default: $SEA_MLIR_DIR,
else `sea-mlir` next to the main worktree) and in each --history clone (for
example an archive of rewritten history).

- A sea-mlir commit passes if it is an ancestor of the public main branch:
  the remote-tracking `main` of the clone's remote for seahorn/sea-mlir.
  A sea-mlir clone without that remote-tracking branch is a setup error.
- A commit of this repository passes if it is on the public main branch of
  seahorn/seam-lean. Without such a remote, or before the first publication
  when the remote has no main yet, none passes: nothing is public.
- A commit that resolves only in a --history clone is unpublished.
- A word with both a digit and a letter that resolves nowhere is reported,
  unless it starts an entry of utils/foreign-hashes.txt: a public commit of
  another project (LLVM, Lean, Verso, a solver build) or a hexadecimal word
  that is not a commit. A word of digits only or of letters only, or a
  binary literal such as 0b1010, that resolves nowhere is not a citation.

The remote-tracking branches are not fetched: fetch them first. A stale
branch can only add findings. Exit: 0 clean, 1 findings, 2 setup error.
"""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import urlsplit

# Not inside a longer word, except after `_` or the `-g` of `git describe`.
HEX = re.compile(r"(?:(?<![0-9A-Za-z])|(?<=-g))[0-9A-Fa-f]{7,40}(?![0-9A-Za-z])")
BINARY = re.compile(r"0b[01]+")


class SetupError(Exception):
    pass


def git(repo, *args, stdin=None):
    result = subprocess.run(
        ["git", "-C", str(repo), *args],
        input=stdin,
        capture_output=True,
        text=True,
    )
    if result.returncode:
        raise SetupError(f"git {args[0]} failed in {repo}")
    return result.stdout


def github_path(url):
    """The `owner/name` of a GitHub URL, lower case, or None."""
    if url.startswith("git@github.com:"):
        path = url[len("git@github.com:") :]
    else:
        try:
            parsed = urlsplit(url)
        except ValueError:
            return None
        if parsed.scheme not in ("https", "ssh") or parsed.hostname != "github.com":
            return None
        path = parsed.path.lstrip("/")
    return path.lower().rstrip("/").removesuffix(".git")


def public_main(repo, name, required=True):
    """The remote-tracking main of the remote for seahorn/NAME, or None.

    A remote without that branch is a setup error if REQUIRED, else None.
    """
    remotes = [
        remote
        for remote in git(repo, "remote").split()
        if github_path(git(repo, "remote", "get-url", remote).strip())
        == "seahorn/" + name
    ]
    if len(remotes) > 1:
        raise SetupError(f"several remotes of {repo} point at seahorn/{name}")
    if not remotes:
        return None
    ref = f"refs/remotes/{remotes[0]}/main"
    if subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "--verify", "-q", ref],
        capture_output=True,
    ).returncode:
        if not required:
            return None
        raise SetupError(f"{repo} has no {ref}: fetch it first")
    return ref


class Repo:
    def __init__(self, label, path, main):
        self.label, self.path, self.main = label, path, main
        self.ancestry = {}

    def resolve(self, words):
        """Map each word to its full commit id, or None."""
        query = "".join(word.lower() + "^{commit}\n" for word in words)
        lines = git(self.path, "cat-file", "--batch-check", stdin=query).splitlines()
        result = {}
        for word, line in zip(words, lines):
            fields = line.split()
            result[word] = fields[0] if len(fields) == 3 and fields[1] == "commit" else None
        return result

    def published(self, sha):
        if self.main is None:
            return False
        if sha not in self.ancestry:
            self.ancestry[sha] = not subprocess.run(
                ["git", "-C", str(self.path), "merge-base", "--is-ancestor", sha, self.main],
                capture_output=True,
            ).returncode
        return self.ancestry[sha]


def citations(root, excluded):
    """Yield (file, line number, word, line text) for candidate words."""
    names = git(root, "ls-files", "--cached", "-z").split("\0")
    for name in sorted(set(names) - {""}):
        if any((name + "/").startswith(prefix) for prefix in excluded):
            continue
        path = root / name
        if path.is_symlink() or not path.is_file():
            continue
        data = path.read_bytes()
        if b"\0" in data:
            continue
        for number, line in enumerate(data.decode("utf-8", "replace").splitlines(), 1):
            for match in HEX.finditer(line):
                yield name, number, match.group(), line


def citation_like(word):
    """A word that is reported when it resolves nowhere."""
    word = word.lower()
    return bool(
        re.search(r"[0-9]", word)
        and re.search(r"[a-f]", word)
        and not BINARY.fullmatch(word)
    )


def foreign_hashes(path):
    """Allowed words: the first field of each line; # starts a comment."""
    allowed = set()
    for line in path.read_text().splitlines():
        fields = line.split("#", 1)[0].split()
        if fields:
            if not re.fullmatch(r"[0-9a-f]{7,40}", fields[0]):
                raise SetupError(f"{path.name}: not a hexadecimal word: {fields[0]}")
            allowed.add(fields[0])
    return allowed


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--sea-mlir", type=Path, default=os.environ.get("SEA_MLIR_DIR"))
    parser.add_argument("--history", type=Path, action="append", default=[])
    parser.add_argument("--exclude", action="append", default=[], metavar="PREFIX")
    args = parser.parse_args()
    try:
        root = Path(git(args.root, "rev-parse", "--show-toplevel").strip())
        if args.sea_mlir is None:
            common = Path(
                git(root, "rev-parse", "--path-format=absolute", "--git-common-dir").strip()
            )
            args.sea_mlir = common.parent.parent / "sea-mlir"
        sea_main = public_main(args.sea_mlir, "sea-mlir")
        if sea_main is None:
            raise SetupError(f"{args.sea_mlir} has no remote for seahorn/sea-mlir")
        repos = [
            # Before the first publication the public remote has no main.
            Repo("seam-lean", root, public_main(root, "seam-lean", required=False)),
            Repo("sea-mlir", args.sea_mlir, sea_main),
            *(Repo("history", path, None) for path in args.history),
        ]
        excluded = [prefix.rstrip("/") + "/" for prefix in args.exclude]
        allowed = foreign_hashes(Path(__file__).with_name("foreign-hashes.txt"))
        found = list(citations(root, excluded))
        words = sorted({word for _, _, word, _ in found})
        resolved = {repo.label + str(repo.path): repo.resolve(words) for repo in repos}
    except (SetupError, OSError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    count = 0
    for name, number, word, line in found:
        hits = [(repo, resolved[repo.label + str(repo.path)][word]) for repo in repos]
        hits = [(repo, sha) for repo, sha in hits if sha]
        if any(repo.label != "history" and repo.published(sha) for repo, sha in hits):
            continue
        if hits:
            rule = hits[0][0].label + "-unpublished"
        elif not citation_like(word) or any(
            word.lower().startswith(prefix) or prefix.startswith(word.lower())
            for prefix in allowed
        ):
            continue
        else:
            rule = "unresolved"
        print(f"{name}:{number}: {rule}: {word}")
        count += 1
    print(f"cited-shas: {count} finding(s)")
    return int(count != 0)


if __name__ == "__main__":
    sys.exit(main())
