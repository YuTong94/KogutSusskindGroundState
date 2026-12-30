# Kernel check records

These checks concern the formal statements in the indicated commits. A theorem with hypotheses still needs a mathematical argument providing them before it can be used for a particular Hamiltonian. The [proof inventory](Progress.md) and [guide to the two path gaps](PinnedGap.md) distinguish intermediate reductions from complete spectral theorems.

## Spin representation of the operator

On 30 December 2026 a fresh build of [6d35c5e](https://github.com/YuTong94/KogutSusskindGroundState/commit/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8) with the locked dependencies and no precompiled project modules passed `bash verify.sh` with Lean 4.37.1. The [operator statement](https://github.com/YuTong94/KogutSusskindGroundState/blob/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8/KSVacuum/PhysicalPinnedOperatorGap.lean) now includes the [product Peter–Weyl action](https://github.com/YuTong94/KogutSusskindGroundState/blob/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8/KSVacuum/PhysicalPinnedRealization.lean), the two domain tests and convergence of the finite-spin compressions. The [reader’s check](https://github.com/YuTong94/KogutSusskindGroundState/blob/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8/paper/CheckPinnedGap.lean) spells out the spin energies and smoothing. The checks for the unmodified Hamiltonian and the time-40 bound also passed.

The [dependency traversal](https://github.com/YuTong94/KogutSusskindGroundState/blob/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8/tools/GapDependencies.lean) from the strengthened [`Physical.FixedBox.theorem_one_operator`](https://github.com/YuTong94/KogutSusskindGroundState/blob/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8/KSVacuum/PhysicalPinnedPath.lean) reached 30,155 local declarations, including 23,499 theorem entries in 3,602 modules. The traversal from `Physical.FixedBox.theorem_one` again reached 29,748 local declarations, including 23,168 theorem entries in 3,555 modules.

An incremental build also passed `bash verify.sh`. The two builds produced byte-for-byte identical proof archives and local manifests. All eight entries in `archive.sha256` matched, including the positive and negative controls. The SHA-256 of `archive.sha256` itself was `876bb163b33a5e7157e325f64bd4500a77fe88c2ba4c5045dd03b02d6a747c5f`. All 4,258 files in `sources.sha256` matched the Git revision.

The project verification script checks the manuscript examples. The archive replays check the library declarations and their dependencies. All 25 theorems named in the manuscript axiom reports are registered for replay.

The strict Lean replay started with an empty kernel environment and checked 127,319 declarations, including 96,478 theorems. It verified all 9,963 registered theorem names. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

Nanoda, con-ron, con-leche and Lean’s regular and paranoid checkers accepted the same 1,281,402,492-byte archive. Lean4Lean replayed all 48,326 local logical entries in 4,238 modules. The export and local replay distinguished 268 repeated proofs and excluded 89 generated recursion helpers and 6 unsafe runtime entries. Every checker accepted its valid control and rejected its ill-typed control.

## Pinned and unpinning gaps

On 30 December 2026, [bc0d8d4](https://github.com/YuTong94/KogutSusskindGroundState/commit/bc0d8d4049e7eff0f850346f34bd2a653879ed3b) passed the project audit and local kernel replay with Lean 4.37.1. The [two path bounds](https://github.com/YuTong94/KogutSusskindGroundState/blob/bc0d8d4049e7eff0f850346f34bd2a653879ed3b/KSVacuum/PhysicalPinnedGap.lean) have one constant for every even $N\ge4$, at $0<x\le X$ with $u=1$ and at $x=X$ with $0\le u\le1$. The [reader’s check](https://github.com/YuTong94/KogutSusskindGroundState/blob/bc0d8d4049e7eff0f850346f34bd2a653879ed3b/paper/CheckPinnedGap.lean) expanded the Hamiltonian and the two variational levels. See the [proof guide](PinnedGap.md) for the roles of $m$ and $X$.

The [dependency traversal](https://github.com/YuTong94/KogutSusskindGroundState/blob/bc0d8d4049e7eff0f850346f34bd2a653879ed3b/tools/GapDependencies.lean) from `Physical.FixedBox.theorem_one` reached 29,748 local declarations, including 23,168 theorem entries in 3,555 modules. It found the small-count bound, the three thermal integrals and the Gaussian comparison, including the winding terms. The [operator version](https://github.com/YuTong94/KogutSusskindGroundState/blob/bc0d8d4049e7eff0f850346f34bd2a653879ed3b/KSVacuum/PhysicalPinnedPath.lean) reached 29,855 local declarations, including 23,262 theorem entries in 3,574 modules. The [matrix version](https://github.com/YuTong94/KogutSusskindGroundState/blob/bc0d8d4049e7eff0f850346f34bd2a653879ed3b/KSVacuum/WeakMaxwellMatrixEndpoint.lean) reached 29,925 local declarations, including 23,294 theorem entries in 3,570 modules.

The strict Lean replay started with an empty kernel environment and checked 127,156 declarations, including 96,338 theorems. It verified all 9,916 registered theorem names. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

Nanoda, con-ron, con-leche and Lean’s regular and paranoid checkers accepted the same 1,279,486,682-byte archive. Lean4Lean replayed all 48,171 local logical entries in 4,221 modules. The export and local replay distinguished 267 repeated proofs and excluded 88 generated recursion helpers and 6 unsafe runtime entries. Every checker accepted its valid control and rejected its ill-typed control.

## Uniform finite-volume gap

On 29 December 2026, a clean checkout with the source tree of [c4f64f2](https://github.com/YuTong94/KogutSusskindGroundState/commit/c4f64f2969a00a3977ed8957a1f21da5b4e72cc5) passed `bash verify.sh` with Lean 4.37.1. Its [proof guide](UniformGap.md) describes [Theorem 1](https://github.com/YuTong94/KogutSusskindGroundState/blob/c4f64f2969a00a3977ed8957a1f21da5b4e72cc5/KSVacuum/PhysicalUniformGap.lean). The bound holds uniformly over all even $N\ge4$ and $x\in[x_0,X]$ for each $0<x_0\le X<\infty$. The [small-coupling pinned estimate](PinnedGap.md) is a separate result proved in a later revision.

The strict replay started from an empty kernel environment. It checked all 8,794 requested theorem names, including `KSVacuum.Physical.UniformGap.theorem_one`, `fixed_volume`, `uniform_vacuum` and `KSVacuum.Physical.dyadic_unpinning`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

A traversal of the constants in the types and proof terms reachable from `theorem_one` found 23,609 project declarations, including 18,460 theorem names in 2,938 modules, counting the root. This dependency set includes `uniform_pinned` and `window_bands`. It excludes `Microscopic.WeakInput`, `Microscopic.CompactInput` and `ThermalFibers`.

Nanoda, con-ron and con-leche accepted the same 1,226,141,165-byte archive. Lean's regular and paranoid checkers also accepted it. Lean4Lean separately replayed all 44,945 local logical entries in 3,889 modules. These included 235 repeated proofs that received fresh names after their statements were compared. The export and local replay excluded 83 generated recursion helpers and six runtime entries. Every checker accepted its valid control and rejected its ill-typed control.

## Matrix trace corollary

The later revision [da0a646](https://github.com/YuTong94/KogutSusskindGroundState/commit/da0a64650b759a47b6fe0d4f6d2feb18566d57b3) adds [the matrix representation of SU(2)](../KSVacuum/PhysicalUniformMatrix.lean) and the theorem `MatrixModel.matrix_gap`. The earlier proof of `theorem_one` is unchanged. The project verification passed for 3,890 modules and all 8,808 registered theorem names. The new export contains all the preceding local declarations plus 26 entries from the matrix module.

Nanoda, con-ron and con-leche accepted the 1,227,717,885-byte export after passing their positive and negative controls. The strict, regular, paranoid and Lean4Lean replays above refer to the preceding revision. A dash in the table indicates an unrecorded check for that revision.

## Method

1. Run `bash verify.sh`. This builds the package, scans the source, follows all logical dependencies of the local declarations, checks the registered theorem names and replays the compiled local declarations in a fresh environment initialized with their external imports.
2. Export every local logical declaration with its transitive dependencies from Lean 4.37.1. Record the source checksums, export checksums, complete local manifest and selected theorem names. The archive excludes generated recursion helpers and runtime-only implementations. The exporter reports the exclusions.
3. Check that each archive driver accepts a valid proof of natural-number addition commutativity and rejects a corrupted proof with a type error. Run the checker on the full archive and revalidate its checksums. The strict Lean driver starts from the empty kernel environment, checks the manifest and restricts the logical axioms to `propext`, `Classical.choice` and `Quot.sound`. Nanoda and the two `--verified` drivers read the proof archive independently. Lean's paranoid replay is an additional Lean check.

## Reproducibility at ebcb3e8

Two separate checkouts produced identical SHA-256 values for every file in the export checksum list. This included the 776,997,158-byte proof archive, the declaration manifest and both control cases. The regular Lean checker also accepted the archive. The additional [Lean4Lean driver](../third_party/lean4lean/README.md) passed both type-checking controls and replayed 16,566 local declarations in 966 modules. That run included 11,193 theorem entries and 20 repeated proofs. It excluded 36 generated recursion helpers and four runtime entries.

The Lean4Lean driver starts with the external imports of the library preloaded and rechecks local declarations in dependency order. It shares algorithms with Lean's implementation. The independent archive readers in the table below check the imported logical dependencies too.

## Lean4Lean and the regular Lean checker

The clean checkout of `1f57815` passed the regular Lean archive check and the Lean4Lean replay. Lean4Lean reported 28,624 declarations in 2,093 modules, with 20,375 theorem entries and 37 repeated proofs. The exclusions were 48 generated recursion helpers and 5 runtime entries.

## Successful checkpoints

The counts below are the numbers reported by each driver on the same input file. The local column includes generated logical declarations. Counts in parentheses are theorem entries. The other columns include dependencies. The raw counts of different drivers need not use the same convention.

| Commit | Modules | Local | Strict Lean | Nanoda | con-ron | con-leche | Paranoid |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| [5651591](https://github.com/YuTong94/KogutSusskindGroundState/commit/565159187ef43aa60d3168c457f26a10fa4f9a50) | 56 | 1,705 (1,274) | 49,011 | 49,011 | 47,049 | 47,049 | — |
| [dc81c56](https://github.com/YuTong94/KogutSusskindGroundState/commit/dc81c566e05878e7399bf25d491a38b2b4041758) | 102 | 2,474 (1,791) | 62,085 | 62,085 | 59,862 | 59,862 | Passed |
| [49ccce6](https://github.com/YuTong94/KogutSusskindGroundState/commit/49ccce65b4662a518c75e99279a8549c3db4507e) | 124 | 2,966 (2,099) | 62,713 | 62,713 | 60,464 | 60,464 | Passed |
| [ded3c5d](https://github.com/YuTong94/KogutSusskindGroundState/commit/ded3c5df9456a238d37900ffb992f37c4bd93deb) | 175 | 4,306 (2,744) | 64,525 | 64,525 | 62,175 | 62,175 | Passed |
| [d8aa415](https://github.com/YuTong94/KogutSusskindGroundState/commit/d8aa4156af9742943fa3292a3409df9ce257c6cd) | 238 | 5,517 (3,737) | 67,565 | 67,565 | 65,163 | 65,163 | Passed |
| [f885185](https://github.com/YuTong94/KogutSusskindGroundState/commit/f885185658aee4bd8c57976d8b5232d799b55f9f) | 274 | 6,109 (4,199) | 68,199 | 68,199 | 65,779 | 65,779 | Passed |
| [361d0c8](https://github.com/YuTong94/KogutSusskindGroundState/commit/361d0c820ab599a2c5b0dcdc8572e8721588f60d) | 361 | 7,591 (5,230) | 70,230 | 70,230 | 67,756 | 67,756 | Passed |
| [60f2d32](https://github.com/YuTong94/KogutSusskindGroundState/commit/60f2d32734f5603475bd3b7bba06d0006d0c2888) | 439 | 8,901 (6,207) | 75,297 | 75,297 | 72,665 | 72,665 | Passed |
| [4213ece](https://github.com/YuTong94/KogutSusskindGroundState/commit/4213ece1a59980d6afac00b793469fadc9af8f6b) | 495 | 9,780 (6,863) | 76,393 | 76,393 | 73,734 | 73,734 | Passed |
| [1d76775](https://github.com/YuTong94/KogutSusskindGroundState/commit/1d767753a62ceab69efc245e168cdf8987e8b36a) | 547 | 10,613 (7,469) | 77,325 | 77,325 | 74,642 | 74,642 | Passed |
| [c3019b8](https://github.com/YuTong94/KogutSusskindGroundState/commit/c3019b8e60c7926465f8ad50350caae6d76cfda8) | 577 | 11,020 (7,772) | 78,019 | 78,019 | 75,330 | 75,330 | Passed |
| [cb984ec](https://github.com/YuTong94/KogutSusskindGroundState/commit/cb984ecb34318797a40467473002ec93d8ae9d60) | 634 | 12,005 (8,244) | 79,436 | 79,436 | 76,735 | 76,735 | Passed |
| [7213c31](https://github.com/YuTong94/KogutSusskindGroundState/commit/7213c31ee314a13beb08813bb86b59b67931e604) | 731 | 13,711 (9,172) | 81,387 | 81,387 | 78,624 | 78,624 | Passed |
| [e2244a3](https://github.com/YuTong94/KogutSusskindGroundState/commit/e2244a349c514d4a6824be4d62eda873907f4f33) | 781 | 14,286 (9,656) | 82,231 | 82,231 | 79,464 | 79,464 | Passed |
| [4950595](https://github.com/YuTong94/KogutSusskindGroundState/commit/4950595c6399577341547df7e397005fa612d629) | 827 | 14,995 (10,192) | 83,405 | 83,405 | 80,618 | 80,618 | Passed |
| [1101018](https://github.com/YuTong94/KogutSusskindGroundState/commit/110101865730a1917f5b08f0c30558b0e90f1198) | 882 | 15,829 (10,650) | 86,397 | 86,397 | 83,530 | 83,530 | Passed |
| [79fe990](https://github.com/YuTong94/KogutSusskindGroundState/commit/79fe9904a9964cc6700085abdfd273eb684b3726) | 931 | 16,331 (11,020) | 89,459 | 89,459 | 86,516 | 86,516 | Passed |
| [ebcb3e8](https://github.com/YuTong94/KogutSusskindGroundState/commit/ebcb3e8bd0a835b9b817ce568e15607d11db0f42) | 966 | 16,566 (11,193) | 89,755 | 89,755 | 86,794 | 86,794 | Passed |
| [b01da24](https://github.com/YuTong94/KogutSusskindGroundState/commit/b01da24f9040cebc177c222a40a83e4a358facfe) | 1,038 | 17,467 (11,822) | 90,766 | 90,766 | 87,776 | 87,776 | Passed |
| [04ab7d2](https://github.com/YuTong94/KogutSusskindGroundState/commit/04ab7d2c24b9a3ade09b9be46835b6527f6740df) | 1,110 | 18,405 (12,559) | 93,292 | 93,292 | 90,272 | 90,272 | Passed |
| [65eebb3](https://github.com/YuTong94/KogutSusskindGroundState/commit/65eebb3132d61b709e4d3c5d6e06d3f4eccbc2f8) | 1,196 | 19,619 (13,513) | 95,136 | 95,136 | 92,088 | 92,088 | Passed |
| [681aa41](https://github.com/YuTong94/KogutSusskindGroundState/commit/681aa41f3168d9aa9dbd29c9505ab05886ea9fc4) | 1,264 | 20,531 (14,200) | 96,215 | 96,215 | 93,157 | 93,157 | Passed |
| [f103a61](https://github.com/YuTong94/KogutSusskindGroundState/commit/f103a61d7d1b689e5b62eb09e64a77ce036e556f) | 1,350 | 21,877 (15,228) | 97,612 | 97,612 | 94,544 | 94,544 | Passed |
| [b78aeea](https://github.com/YuTong94/KogutSusskindGroundState/commit/b78aeead94b7250fc435ecdba1d3707147225cc6) | 1,434 | 23,021 (16,058) | 98,798 | 98,798 | 95,706 | 95,706 | Passed |
| [ab268ac](https://github.com/YuTong94/KogutSusskindGroundState/commit/ab268ac111ee90953dad47bd3c5eca6834e38393) | 1,522 | 23,938 (16,752) | 99,754 | 99,754 | 96,650 | 96,650 | Passed |
| [7c207d5](https://github.com/YuTong94/KogutSusskindGroundState/commit/7c207d56846bbd14db0a802d2aae80e14ce67393) | 1,607 | 24,735 (17,365) | 100,588 | 100,588 | 97,476 | 97,476 | Passed |
| [32b99f5](https://github.com/YuTong94/KogutSusskindGroundState/commit/32b99f5a7bae7167ef3f32652679d55045aef500) | 1,709 | 25,789 (18,130) | 101,824 | 101,824 | 98,692 | 98,692 | Passed |
| [e126aaa](https://github.com/YuTong94/KogutSusskindGroundState/commit/e126aaae4e196a7b4ea88e1fe28a18037ff09b5b) | 1,820 | 26,721 (18,892) | 102,814 | 102,814 | 99,668 | 99,668 | Passed |
| [4d5ec6b](https://github.com/YuTong94/KogutSusskindGroundState/commit/4d5ec6b675877108bec33b3216e004ecf24a31b3) | 1,911 | 27,452 (19,459) | 103,980 | 103,980 | 100,816 | 100,816 | Passed |
| [63789a6](https://github.com/YuTong94/KogutSusskindGroundState/commit/63789a6e316be7bcd3c093824d836a6296e00ac9) | 2,014 | 28,096 (19,962) | 104,779 | 104,779 | 101,601 | 101,601 | Passed |
| [1f57815](https://github.com/YuTong94/KogutSusskindGroundState/commit/1f578150533935e20e9d1a6f67b4d66f13a2266e) | 2,093 | 28,624 (20,375) | 105,313 | 105,313 | 102,125 | 102,125 | Passed |
| [c4f64f2](https://github.com/YuTong94/KogutSusskindGroundState/commit/c4f64f2969a00a3977ed8957a1f21da5b4e72cc5) | 3,889 | 44,945 (32,320) | 123,437 | 123,437 | 119,810 | 119,810 | Passed |
| [da0a646](https://github.com/YuTong94/KogutSusskindGroundState/commit/da0a64650b759a47b6fe0d4f6d2feb18566d57b3) | 3,890 | 44,971 (32,341) | — | 123,502 | 119,875 | 119,875 | — |
| [bc0d8d4](https://github.com/YuTong94/KogutSusskindGroundState/commit/bc0d8d4049e7eff0f850346f34bd2a653879ed3b) | 4,221 | 48,171 (34,753) | 127,156 | 127,156 | 123,491 | 123,491 | Passed |
| [6d35c5e](https://github.com/YuTong94/KogutSusskindGroundState/commit/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8) | 4,238 | 48,326 (34,888) | 127,319 | 127,319 | 123,654 | 123,654 | Passed |

The SHA-256 values identify the particular exported `proof.jsonl` inputs used for replay. The large generated files are excluded from version control. The [instructions in the README](../README.md#cross-checks) regenerate the archive using the files at the corresponding revision.

| Commit | SHA-256 of the checked archive |
| --- | --- |
| 5651591 | `fe5b8940c26fe248026698fb37275a4ce2679a749f1b948473a95a7407c9fb33` |
| dc81c56 | `f367dbba94aafe3b95893a2671537fae0c514581b91089e85dedf1e73dd12435` |
| 49ccce6 | `f062d09d94f2a496821bada00eafc303814bda565313e68ca13820383f0aa607` |
| ded3c5d | `97d87f8f14548c274316bea397e7488ed60308e2675332638a7cec8a6547d837` |
| d8aa415 | `1b8f384de3a14981e6f8bf86e194ea8cc15c4293592acc152bc44ab80a85e9b5` |
| f885185 | `752d1871a5da3c55c092a192db3f63b973e416b9023a0e0569c786567f7d75d6` |
| 361d0c8 | `53a43d656e8b7cf5619b9370e1ed03289861ae5690f85e7335ff951bb8075356` |
| 60f2d32 | `d262bbda11a267afed6c29bf88a0bb5fe4829bc849df3849b198e2bfd10763c6` |
| 4213ece | `157cf527856428eb50809265e4aacaa1ecd3f6078f5301554882a2c71d25d32a` |
| 1d76775 | `0505eb422fd6606ed5381b7c52b183cd79492a21e3590d11078b1e74afec70f4` |
| c3019b8 | `eca4e24e87a559f169031dbbc5a1820e4440f66417cd2193da10658fa6da5f33` |
| cb984ec | `a6eb0cdb5e50d2c2b3138fce8897df7de17f3fb9fe635e462e8f52088a95ba67` |
| 7213c31 | `fe84733eb183fed15c79e8220e19b3a7bd31edda05dbadd09d1bedbc88a54fbe` |
| e2244a3 | `29a9e99ef651103c49125cc2e7360d494aefe2beddff5fd85104c4a8bef18e12` |
| 4950595 | `52a4daa3bb5277cdcde813823be95681e6aa60298cb9d976b1187fd73aaf91d8` |
| 1101018 | `21d434f547a094effd4badf8f26128d2b0259f22249b27584244bf8d47e01897` |
| 79fe990 | `8a4d2eb4beabd575c177895dce206ad3f258af36a3c1586502afda71534bfa99` |
| ebcb3e8 | `1e567dc3d351374227ea53c72de2d75836038e21624ce265caec4072d9da5c29` |
| b01da24 | `75ed047ea81758b6dd830d1c3d1279f73d061230072bc3c7e09349d4d883ca80` |
| 04ab7d2 | `324aef765725228add749638069b5bb8f0d48840a984551f501e2d49e65cbe8e` |
| 65eebb3 | `b194d1e151e0c969d9b6be5e50309e1cdeb19833216193a137e83fcee57e543b` |
| 681aa41 | `7a5d389f9a2393e23db589a139411022a28bf993cfcb47631277e4dcb921e2e5` |
| f103a61 | `51617217a9ecc8a20089553cb8757328acb2ffae1c711efb98ece40eb05b669e` |
| b78aeea | `79f22eaf37a7f512dd72f00e922964d3764b1bc42d8227129b36cdae5adba279` |
| ab268ac | `19dfd28828176a5a58312518d803ed24072f03717646b9d49aecd9d95a271711` |
| 7c207d5 | `4de268b325b27aa6e766d8c3def1f1bf5ff77f433494772c85629c7023f69d6d` |
| 32b99f5 | `950647368f2be7b4d7e186b15b58f418ea604a141daa58c3cbf57259bf169206` |
| e126aaa | `b1a7eacea6ff9e9cb20f83c98ba4a9ea97d7ab0f0fca52a143841ca7759408f4` |
| 4d5ec6b | `fd6efb993eba511d483c1c1d65fa646ec6af7b3b82d84f8ea78808299202e244` |
| 63789a6 | `0ea2d9cafafbdf6658f5ffc08c0e4cce3b276184e31bd0a6c2b33ee9a4a6b050` |
| 1f57815 | `3cae61c94190a66ee7968b55e7db6f1775aef0a572ebe9a00b077e86e5afdf9c` |
| c4f64f2 | `dc17001ba1b5021f3fdcf7f69ffa780a85eb9943220c93109888f56052676cc0` |
| da0a646 | `4bdc90e2be5a5b82db42eeb9637f1b1ec630fee99027c1f830bb39f17983733c` |
| bc0d8d4 | `7f35ab926accaeb36f15fde5c4d5f87ca01e753fc09ba627f9ef14b4e31d84b4` |
| 6d35c5e | `ad7e8bbc39d120a1c4ce777a187b7cee952e920ebf9bb6d789d23b86cda6a842` |
