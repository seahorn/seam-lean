#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Cited commits are classified against scratch repositories."""

import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

script = Path(sys.argv[1]).resolve()
env = dict(
    os.environ,
    GIT_CONFIG_NOSYSTEM="1",
    GIT_CONFIG_GLOBAL=os.devnull,
    GIT_AUTHOR_NAME="Test",
    GIT_AUTHOR_EMAIL="test@example.org",
    GIT_COMMITTER_NAME="Test",
    GIT_COMMITTER_EMAIL="test@example.org",
    # Fixed dates make every commit id, and so the test, deterministic.
    GIT_AUTHOR_DATE="2000-01-01T00:00:00+0000",
    GIT_COMMITTER_DATE="2000-01-01T00:00:00+0000",
)
env.pop("SEA_MLIR_DIR", None)


def git(repo, *args):
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        env=env,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def commit(repo, message):
    git(repo, "commit", "-q", "--allow-empty", "-m", message)
    return git(repo, "rev-parse", "HEAD")


with tempfile.TemporaryDirectory() as directory:
    top = Path(directory)
    sea, history, project = top / "sea-mlir", top / "archive", top / "project"
    for repo in (sea, history, project):
        git(top, "init", "-q", "-b", "main", repo.name)
    public = commit(sea, "public change")
    git(sea, "remote", "add", "public", "https://github.com/seahorn/sea-mlir.git")
    git(sea, "update-ref", "refs/remotes/public/main", public)
    private = commit(sea, "private change")
    # A private commit whose short id has digits only, found by varying the
    # message; with fixed dates the search ends at the same commit every run.
    for attempt in range(1000):
        digits = commit(sea, f"private change {attempt}")
        if digits[:7].isdigit():
            break
    else:
        raise AssertionError("no commit id with seven leading digits")
    rewritten = commit(history, "rewritten change")
    own = commit(project, "project change")
    lean = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"  # utils/foreign-hashes.txt
    # Built from parts, so the scan of this file does not report them.
    unknown, word = "1234" + "abc", "dead" + "123"
    lines = [
        f"public {public[:7]} and {public}",
        f"private {private[:7]}",
        f"rewritten {rewritten[:9]}",
        f"own {own[:7]}",
        f"unknown {unknown}",
        f"foreign {lean} and {lean[:12]}",
        f"binary literal 0b1110000; decimal 1234567; word {word}, word deadbee",
        f"digits {digits[:7]}",
        f"upper {private[:7].upper()}, described v0.7.0-g{private[:8]}, snake x_{private[:9]}",
        f"inside words x{private[:7]} {private[:7]}x 0x{private[:7]}",
        # A SHA-256 (64 hex digits; evidence's lean_sources_sha256) is no commit
        # word, even when it starts with a private commit id.
        f'"lean_sources_sha256": "{private}{private[:24]}", "x": "{hashlib.sha256(b"x").hexdigest()}"',
    ]
    (project / "cites.md").write_text("\n".join(lines) + "\n")
    git(project, "add", "cites.md")

    def run(*extra):
        return subprocess.run(
            [sys.executable, str(script), "--root", str(project), "--sea-mlir", str(sea), *extra],
            env=env,
            capture_output=True,
            text=True,
        )

    result = run("--history", str(history))
    assert result.returncode == 1, result
    found = [line for line in result.stdout.splitlines() if line.startswith("cites.md:")]
    assert found == [
        f"cites.md:2: sea-mlir-unpublished: {private[:7]}",
        f"cites.md:3: history-unpublished: {rewritten[:9]}",
        f"cites.md:4: seam-lean-unpublished: {own[:7]}",
        f"cites.md:5: unresolved: {unknown}",
        f"cites.md:7: unresolved: {word}",
        f"cites.md:8: sea-mlir-unpublished: {digits[:7]}",
        f"cites.md:9: sea-mlir-unpublished: {private[:7].upper()}",
        f"cites.md:9: sea-mlir-unpublished: {private[:8]}",
        f"cites.md:9: sea-mlir-unpublished: {private[:9]}",
    ], found
    # Without the history clone the rewritten commit is still a finding.
    assert f"cites.md:3: unresolved: {rewritten[:9]}" in run().stdout
    # Before the first publication the project's public remote has no main:
    # nothing is public, and that is not a setup error.
    git(project, "remote", "add", "public", "git@github.com:seahorn/seam-lean.git")
    first = run()
    assert first.returncode == 1, first
    assert f"cites.md:4: seam-lean-unpublished: {own[:7]}" in first.stdout, first
    # A commit on the project's public main passes.
    git(project, "update-ref", "refs/remotes/public/main", own)
    assert "seam-lean-unpublished" not in run().stdout
    # Excluded prefixes are not read.
    (project / "cites.md").unlink()
    git(project, "rm", "-q", "--cached", "cites.md")
    (project / "gone").mkdir()
    (project / "gone" / "x.md").write_text(f"unknown {unknown}\n")
    git(project, "add", "gone/x.md")
    assert run().returncode == 1
    assert run("--exclude", "gone").returncode == 0
    # A sea-mlir clone without a public remote-tracking main is a setup error.
    git(sea, "update-ref", "-d", "refs/remotes/public/main")
    assert run().returncode == 2
