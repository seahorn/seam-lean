# Contributing

## Commits

Commit messages follow [Conventional Commits](https://www.conventionalcommits.org/),
for example `fix(conformance): ...` or `docs(pointer): ...`.

New Lean, Python, shell and TOML files carry the two-line SPDX header
(`just spdx-fix` adds it; `just spdx` checks it).

## Publishing from the development repository

Development happens in the private repository `seahorn/seam-lean-dev`.
The public repository is `seahorn/seam-lean`. The public history must not
contain private material: local paths, notes, internal labels, names of
the people and agents involved, or commits that are not public. Publish a
branch only after its **whole history** is checked; removing a private
reference in a later commit does not remove it from the commits a push
exposes.

The checks:

- `just privacy` scans the tracked files with `utils/privacy-check.py`.
  Rules about how a text was written (review labels, names, reviewer
  phrases, plan labels) apply to prose only: Markdown, comments,
  docstrings and string literals, and the document part of Verso sources
  except its ```` ```lean ```` blocks. Lean and Python code is not prose, so
  a Lean name that looks like a review label passes. Text the scanner
  cannot place is prose. The credits name people on purpose: the name rule
  skips `AUTHORS` and the `## Authors` section of `README.md`.
- `just cited-shas` fails on a commit cited in a tracked file that is not
  on the public `main` of sea-mlir or of this repository. It needs a
  sea-mlir clone whose remote for `seahorn/sea-mlir` is fetched.
- `just publish` checks every commit to publish (files, file names and
  messages) with the privacy check and gitleaks, then pushes the exact
  commit it checked.

Keep the private regexes of the privacy check outside the repository
(`SEA_PRIVACY_TERMS=<regex-file>`), or in an untracked `.privacy-terms`
(one regex per line; Git ignores it). Linked worktrees read the main
worktree's `.privacy-terms`. A tracked `.privacy-terms` is itself a
finding.

### The initial publication

The guard files (`utils/publish.py`, the pre-push hook) assume that
`seahorn/seam-lean` is the public repository. Rename the private
repository to `seahorn/seam-lean-dev` first, and point the development
clones' `origin` at the new name. The public repository starts from one
squashed commit of a checked tree:

1. Create `seahorn/seam-lean`, empty.
2. Build the root commit from the scrubbed tree, then run `just privacy`,
   `just cited-shas` and `just publish main --strict --dry-run` on it. The
   destination has no `main` yet, so `utils/publish.py` checks every commit
   reachable from the branch, and `utils/cited-shas.py` reports every cited
   commit of this repository, since none is public yet. The root commit may
   cite public sea-mlir commits only.
3. `just publish main --strict`.
4. Re-root the development repository on the public root.

### Each publication

1. Start the branch from public `main` and bring onto it the commits
   meant for release.
2. Configure a remote named `public` for `seahorn/seam-lean`, install
   [gitleaks](https://github.com/gitleaks/gitleaks), and set the private
   regexes as above.
3. Check, then publish:

   ```sh
   just install-hooks                    # once: the pre-push guard
   just publish <branch> --strict --dry-run
   just publish <branch> --strict
   ```

   A finding refuses the push; the output names the commit, file, line and
   pattern, never the matching text. `python3 utils/publish.py --agent`
   describes the options.
4. Open the pull request. After the merge, bring public `main` back into
   the development repository.

The pre-push hook applies the same check to any push to the public
repository, and refuses tags: a maintainer makes a release tag after a
separate review. Hooks are local guards against accidents, not
enforcement.

## License

By contributing you agree that your contribution is licensed under the
Apache License v2.0 with LLVM Exceptions (`LICENSE`).

<!-- SPDX-FileCopyrightText: 2026 The seam-lean Authors -->
<!-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception -->
