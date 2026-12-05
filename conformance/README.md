# Executable conformance

These checks compare executable Sea programs with the Lean model of SeaM.
They live with the formalization; they are not part of the sea-mlir release gate.
The exporter is a C++ tool. No Lean dependency is added to sea-mlir.

Run from the Lean checkout:

```sh
python3 conformance/check.py --sea ../sea-mlir-conf --build ../sea-mlir-conf/build-release
```

The command requires the exact exporter revision in `pin.json` and an existing
Release Ninja configuration for that checkout. It builds sea-run and
sea-seam-export, builds the Lean modules, then runs all cases and controls.
Failure of any step fails the gate. It never fetches repositories or installs
packages. `--sea` defaults to sibling sea-mlir and `--build` to its build-conformance.
Use a clean detached worktree at the pin when the shared sea-mlir checkout is
under active development. The example above uses that dedicated worktree.
The gate does not fetch or create it automatically.

The committed evidence was built with clang 23 locally,
configured as follows. This is one working configuration,
not the only valid one:

```sh
git -C ../sea-mlir worktree add --detach ../sea-mlir-conf <pin>
cmake -S ../sea-mlir-conf -B ../sea-mlir-conf/build-release -GNinja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_COMPILER=clang-23 -DCMAKE_CXX_COMPILER=clang++-23 -DLLVM_ENABLE_LLD=ON \
  -DCMAKE_C_COMPILER_LAUNCHER=ccache -DCMAKE_CXX_COMPILER_LAUNCHER=ccache \
  -DMLIR_DIR=../llvm-project/build/lib/cmake/mlir \
  -DZ3_ROOT=../sea-mlir-solvers -DSEA_Z3=../sea-mlir-solvers/bin/z3 \
  -DSEA_ENABLE_YICES=OFF
```

<!-- TODO(v0.8.0-tag): rerun the pointer suite and the solver lane at the
v0.8.0 tag and record the evidence there. -->
The committed pointer-suite and solver-lane evidence was recorded at
sea-mlir ed05bc4 (v0.7.1; its manifests name that commit). It does not
stand for the provisional pin ad732ed in `pin.json`: between the two
`include/sea/Expr` (which sea-expr-eval compiles), the interpreter,
`lib/VC` and sea-run changed, and `check.py` refuses a checkout at another
commit than the pin. The evidence is recorded again at the v0.8.0 tag.

Other hosts may use other compilers and dependency paths.
The evidence manifest records the compiler, the LLVM revision and
fixture/source hashes.
Binary hashes identify the tested local artifacts; they are not expected to
match a rebuild in another directory.

See [the experiment](pointer/README.md) for observations, modes and limitations.

The [solver lane](solver/README.md) (`just solver-conformance`) checks
`Target.eval` on the bit-vector and Boolean target constructors against
sea-expr-eval (the C++ `Expr` to z3 path) and against z3 on SMT-LIB text.
Its evidence is in `solver/evidence`.

`coverage.py` (`just conformance-coverage`, part of `just check`) reads the
committed evidence of the pointer suite and of the solver lane and checks that every constructor of the conformance audit
tier occurs in a case or is listed, with a reason, as awaiting conformance
evidence in `coverage.json`. Listed definitions are unaudited until testing
for them exists and is agreed adequate. The gate needs no C++ checkout. After
a conformance run that changes the evidence, rerun it: a constructor that
became covered must leave the list, and one that is no longer covered must
join it. The committed evidence records the Lean constructors of each
compared root (integer and address results). Constructors that occur only
under memory-sorted roots are therefore not credited.

Generated Lean, traces and results stay under ignored `conformance/results/`.
Maintained-tool evidence goes in `pointer/evidence`. Older dated evidence
is not kept. See sea-mlir/docs/SeamExport.md.

Before running, commit changes in `validation/`, `conformance/`, `SeaM/` and `SeaMTest/`.
The gate requires those Lean inputs to be clean, including untracked files,
and records their status in the manifest. Evidence files may change during a
successful run; review and commit those before the next run.

The manifests of both lanes name the Lean development by content, not by a
seam-lean commit id, which a history rewrite would leave dangling:
`lean_sources_sha256` is the SHA-256 of the sorted lines
`<file sha256>  <path>` of the Lean inputs (every file under `SeaM/` and
`SeaMTest/`, the `*.lean` files at the root, `lakefile.toml`,
`lean-toolchain` and `lake-manifest.json`), and `seam_lean_version` is the
version in `lakefile.toml`; `lean_version` is the Lean toolchain's.
`lean_identity.py` computes them and gives the same value as, from the
repository root,

```sh
{ find SeaM SeaMTest -type f; ls *.lean lakefile.toml lean-toolchain lake-manifest.json; } \
  | LC_ALL=C sort | xargs sha256sum | sha256sum
```

The manifest also records the explicit Ninja build action and the build directory (paths are recorded relative to the repository, else as `<checkout>/<path>` inside another git checkout, named after its main checkout and never after a worktree, else relative to the directory holding the checkouts, else as `external/<name>`; see `portable.py`).

Do not cap the Lean build at 16 GB of virtual memory: PointerCongruence has failed
to compile under that cap. Use a higher limit or no
virtual-memory cap for the build step; the per-case evaluations passed under
that limit. This is an observed build requirement, not a measured peak-RAM claim.
