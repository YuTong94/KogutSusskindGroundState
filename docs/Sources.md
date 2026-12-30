# Sources

The [paper](../paper/UniformGap.pdf) presents the two gap theorems and the quantum circuit construction. Its [LaTeX source](../paper/UniformGap.tex) contains the proofs, the figure and the bibliography. Section 3.2 specifies the Bernstein denominator used by [Smoothing.profile](../KSVacuum/Smoothing.lean).

The [manuscript archive](../paper/archive/2026-12-30/README.md) preserves the texts and numbering used in the development of the formalization. The author supplied the [December draft](../paper/archive/KS_vacuum.pdf) and the source for the [vacuum manuscript](../paper/archive/2026-12-30/KS_vacuum.pdf), including its [LaTeX master](../paper/archive/2026-12-30/KS_vacuum.tex) and [sections](../paper/archive/2026-12-30/vacuum/). The [companion argument](../paper/archive/2026-12-30/theorem1/weak.tex) specifies the smoothing rule. The adaptations below also use code supplied by the author.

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

## Product densities

[YMProductDensity](../KSVacuum/YMProductDensity.lean) adapts the finite product-density proof from [the Wilson Yang–Mills submission](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/F05/PiDensity.lean) via the lattice discretization project above. It includes an adaptation of the [finite product integral proof](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Integral/Pi.lean#L77-L112), copyright © 2023 Xavier Roblot. All rights reserved. The [Apache license](../third_party/OpenAI-YM-20261028/LICENSE), [Mathlib license](../third_party/OpenAI-YM-20261028/third_party_licenses/Mathlib-LICENSE.txt), [upstream NOTICE](../third_party/OpenAI-YM-20261028/NOTICE) and [third-party inventory](../third_party/OpenAI-YM-20261028/THIRD_PARTY.md) are included. These notices cover the complete upstream distribution.

[ResidualVolume](../KSVacuum/ResidualVolume.lean) reuses the scalar-coordinate reindexing proof in KSRefinement.ColorVolume from the same lattice project. It composes that equivalence with the Euclidean-coordinate isometry and normalized link densities.

## Unitary phases

[UnitaryPhases](../KSVacuum/UnitaryPhases.lean) adapts the continuous functional calculus argument for the exponential of the argument in [Mathlib.Analysis.CStarAlgebra.Unitary.Connected](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/CStarAlgebra/Unitary/Connected.lean). Copyright © 2025 Jireh Loreaux. All rights reserved. [Apache 2.0 license](../third_party/OpenAI-YM-20261028/third_party_licenses/Mathlib-LICENSE.txt). The finite spectrum permits the eigenvalue −1.

## Additional checker

The [Lean4Lean subset](../third_party/lean4lean/README.md) comes from [digama0/lean4lean at d0d21c1](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436). Its [Apache 2.0 license](../third_party/lean4lean/LICENSE) is included. The compatibility changes for Lean 4.37.1 and the scope of the local replay are listed with the checker. This is a separate Lake package and is never imported by the proof library.
