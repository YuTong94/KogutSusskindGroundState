# Sources

The mathematical reference is the supplied [December 2026 manuscript](../paper/KS_vacuum.pdf). The new proof modules in `KSVacuum/` use the manuscript conventions. The adaptations below also use code supplied by the author.

The build configuration and verification infrastructure adapt the supplied [lattice discretization project](https://github.com/YuTong94/LatticeDiscretizationLGT/tree/d16a530c9678a4850d0dcae1c875317efe73aa53). The adapted files are `verify.sh`, `tools/KernelReplay.lean` and `tools/cross-check/`. They use the local module prefix, local theorem inventory and local source checksums. No external project directory is used by the build.

The strict replay handles quotient primitives following [LeanChecker](https://github.com/leanprover/lean4/blob/v4.37.1/src/LeanChecker.lean). The [Lean license](../tools/cross-check/LICENSE.lean4) is included. The kernel binaries are supplied by the toolchain. Mathlib and its dependencies are fetched by Lake at the revisions in [lake-manifest.json](../lake-manifest.json).

## Local exponential coordinates

The eight modules from [SmoothQuaternion](../KSVacuum/SmoothQuaternion.lean) through [HaarLinkChart](../KSVacuum/HaarLinkChart.lean) adapt selected definitions and proofs from [KSRefinement at d16a530](https://github.com/YuTong94/LatticeDiscretizationLGT/tree/d16a530c9678a4850d0dcae1c875317efe73aa53/KSRefinement). They use this project's unit quaternion type, normalized Haar probability and namespace. Only the local dependencies are retained.

| New modules | Source modules |
| --- | --- |
| SmoothQuaternion, SmoothLog | Hamiltonian, AxialLinks, AxialCurvature, QuaternionChart, QuaternionLog |
| HaarCoordinates | WordRemainder, ExponentialLinks, GroupCoordinates |
| AtlasSmooth | SmoothWords, SmoothConstraint, PolarMatrix, ClassicalHessian, LevelDeterminant |
| LinkJacobian, LinkOverlap, LocalHaarVolume, HaarLinkChart | Corresponding modules with the same names |

No original source files or compiled objects in a sibling directory are accessed during verification.
