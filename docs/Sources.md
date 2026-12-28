# Sources

The mathematical reference is the supplied [December 2026 manuscript](../paper/KS_vacuum.pdf). The proof modules in `KSVacuum/` were written for this repository.

The build configuration and verification infrastructure adapt the supplied [lattice discretization project](https://github.com/YuTong94/LatticeDiscretizationLGT/tree/d16a530c9678a4850d0dcae1c875317efe73aa53). The adapted files are `verify.sh`, `tools/KernelReplay.lean` and `tools/cross-check/`. They use the local module prefix, local theorem inventory and local source checksums. No external project directory is used by the build.

The strict replay handles quotient primitives following [LeanChecker](https://github.com/leanprover/lean4/blob/v4.37.1/src/LeanChecker.lean). The [Lean license](../tools/cross-check/LICENSE.lean4) is included. The kernel binaries are supplied by the toolchain. Mathlib and its dependencies are fetched by Lake at the revisions in [lake-manifest.json](../lake-manifest.json).
