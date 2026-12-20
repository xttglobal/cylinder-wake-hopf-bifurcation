# Checking the Lean proof

The [hypothesis list and proof index](README.md#formal-verification) accompany [the theorem](lean/Karman/ConcreteWakeRem24.lean), `Karman.Wake.cylinder_wake_rem24`. Its conclusion `Karman.Wake.CylinderWake` is defined in [Statement.lean](lean/Karman/Statement.lean). The theorem takes as hypotheses two published theorems, the certified computations, six data facts and eleven analytic steps proved in the paper. The passages from those sources, runs and sections to the hypotheses are external to Lean. The [certificate checks](REPLAY.md) are separate. In module and theorem names, `RemNN` is a label that orders the files; `ConcreteWakeRem24` holds the final theorem.

## Build

The Lake project is in [lean/](lean/). Run the Lake commands below there. The project pins Lean 4.32.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997). Lake resolves the nine packages from [the manifest](lean/lake-manifest.json). On a first installation allow Lake to fetch them. The optional command `lake exe cache get` downloads precompiled Mathlib.

```sh
export LEAN_NUM_THREADS=2
lake build
```

The project consists of the 821 modules in the import closure of `Karman.ConcreteWakeRem24`, the root `Karman.lean` and `Axioms.lean`. Some modules read data files at elaboration with `include_str`: the six files in `lean/Karman/data/` and the 27 files in `data/cells/`, which the sources reach as `../../data/cells/`. Their SHA-256 digests are written in the sources and checked by `#guard` when the files are compiled; `data/cells/SHA256` lists the cell files. Keep the repository layout when building.

The 821 modules and the Lake files are byte-identical to the sources of the build recorded below. Their source digest is `44b377b8c6e469f0305bde47ada8667fede7c0e3d543e9c660e1b4b864b38edb`; with `Karman.lean` and `Axioms.lean`, which only import the final module and print its axioms, it is `c6ac71d098370891003ecfe4da295eb312dcfae9341f95a2ed93a1d521d615a1`. The digest of the 33 data files, from the repository root, is `14d2c4adde20d9a4e8caac0689e978301d71cb53a5a16c15527b5c6bedffc39d`. Recompute them with GNU tools:

```sh
# in lean/: the built sources, then the whole project
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) ! -path ./Karman.lean ! -path ./Axioms.lean -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
# in the repository root: the data files
find data lean/Karman/data -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

**The build of record.** `lake build` of a tree that contained these 821 modules, these data files and these Lake files, with Lean 4.32.0 and the pinned Mathlib, ended with `Build completed successfully (9556 jobs).` The tree also contained further modules outside this import closure, which account for the larger job count. It was an incremental build: Lake rebuilt three local modules, including `Karman.ConcreteWakeRem24`, and replayed the others from build products whose recorded traces match the hashes of their sources. The log lines for the final module are

```text
ℹ [9554/9556] Built Karman.ConcreteWakeRem24 (17s)
info: Karman/ConcreteWakeRem24.lean:202:0: 'Karman.Wake.cylinder_wake_rem24' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [9555/9556] Built Karman (2.2s)
Build completed successfully (9556 jobs).
```

No build from a clean copy of the published folder was run; `Karman.lean` and `Axioms.lean` of this folder were not part of that build.

## Axioms

```sh
lake env lean Axioms.lean
```

`Axioms.lean` was not run on this folder. The same check is the `#print axioms` line at the end of `lean/Karman/ConcreteWakeRem24.lean`, which the build above elaborated:

```text
'Karman.Wake.cylinder_wake_rem24' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are foundational dependencies of the implication proved in Lean. The report does not discharge the theorem's hypotheses. On the same sources, in a separate control file kept outside the repository, a theorem proved by `sorry` added `sorryAx` to its report, and two examples were rejected with a type mismatch, as they must be: the final theorem without its hypotheses is not a proof of `CylinderWake`, and the envelope of the base on the spline alone does not give the far-field envelope.

No kernel replay with `leanchecker` was run.
