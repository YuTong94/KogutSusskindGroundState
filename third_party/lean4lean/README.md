# Lean4Lean replay for KSVacuum

These sources are the subset of [Lean4Lean at d0d21c1](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) used by the replay executable. See [LICENSE](LICENSE) for Apache 2.0 terms. The implementation follows Lean's C++ kernel closely and may share defects with it. Its metatheory, verification proofs, tests and experimental components are outside this distribution.

From the project root, run `bash verify.sh` and then `bash tools/lean4lean.sh`. The latter command builds the checker with the pinned Lean 4.37.1 toolchain and the project's copy of Batteries. It runs one process. No checker binaries are stored here.

## Changes to upstream

* The Lake package builds the executable and its dependencies only.
* `Lean4Lean/Environment/Basic.lean` omits an import loader that used private Lean environment constructors from an earlier release.
* `Lean4Lean/Replay.lean` adapts the optional import and fresh-environment entry points to the Lean 4.37.1 APIs. The project driver uses `Lean4Lean.Replay.replay` directly.
* `Lean4Lean/Primitive.lean` checks the decreasing argument for the current definition of `Nat.bitwise` using `Nat.bitwise_rec_lemma`. The primitive checks run at build time.
* `Main.lean` replaces the upstream command-line interface with a project driver adapted from [KernelReplay.lean](../../tools/KernelReplay.lean). It requires acceptance of a proof of `True` and a declaration type mismatch for the same term at type `False`. Only external dependencies are preloaded into the checking environment. Every logical declaration from every project module is submitted to the checker, including repeated proofs with a matching statement under fresh names. The driver checks for missing declarations and reports exclusions for generated recursion helpers and runtime implementations.

The separate [archive drivers](../../tools/cross-check) check the transitive dependency closure, including imported theorems.
