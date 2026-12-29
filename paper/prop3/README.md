# Regular histories, Proposition 3

Read the [compiled proof](../Proposition3Audit.pdf) or start with the [LaTeX master](../Proposition3Audit.tex). The master includes the six files in this directory. The manuscript is [KS_vacuum.pdf](../KS_vacuum.pdf), SHA-256 `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`. The Lean references use repository revision `3528e454fcc4d977f871a60d1d7cc7a33f3a4921`.

The Lean and manuscript links are relative to this checkout. The LaTeX sources and the finite checks run on their own.

The Lean references in the typeset notes describe the earlier revision. The table below links to current verification work. Each Lean declaration retains its own hypotheses.

## Reading and verification order

| Target | Proof in these notes | Lean starting points |
| --- | --- | --- |
| Draft (29) | [Sections 1–2](linear.tex), Theorem 1.1. Sections 1.3 and 2.2 give a finite-grid route. Section 1.4 compares scalar gauges. Proposition 2.3 isolates the failed substitution. | [Full-cover path theorem](../../KSVacuum/EllipticCoverEnergyFlowPaths.lean), [path proof map](../../docs/UnequalGrids.md#absolutely-continuous-paths-on-the-full-cover), [rectangular connectors](../../KSVacuum/EllipticPeriodicFormRows.lean), [Rectangular circulation bounds](../../KSVacuum/EllipticPeriodicUniform.lean), [cover minima and uniqueness](../../KSVacuum/EllipticCoverEnergyUniqueness.lean), [rectangular descent](../../KSVacuum/EllipticCoverEnergyRectangle.lean), [Cover equations and boundary estimates](../../KSVacuum/EllipticCoverBoundary.lean), [cover extraction](../../KSVacuum/EllipticCoverCompactness.lean), [periodic resolvents](../../KSVacuum/EllipticCoverWalkPeriodic.lean), [successive finite lifts](../../KSVacuum/EllipticBlockWords.lean), [integrable time profiles](../../KSVacuum/EllipticTimedRows.lean), [unit pitch](../../KSVacuum/EllipticUnitRead.lean), [minimizing paths](../../KSVacuum/EllipticMinimumRows.lean), [linear connectors](../../KSVacuum/EllipticConnectedFaces.lean), [finite periodic bounds](../../KSVacuum/EllipticIntermediate.lean), [interpolated curls](../../KSVacuum/EllipticEstimates.lean), [exact velocity](../../KSVacuum/EllipticColumnPath.lean), [scope](../../docs/UnequalGrids.md#intermediate-circulations-on-finite-tori) |
| Positive cells and draft (19) | [Corollary 2.4](linear.tex). Keep the factor one half in the physical quadratic form and evaluate on the spatial and temporal cover. | [Cover matrices](../../KSVacuum/EllipticCoverEnergyFlowMatrices.lean), [cover action on finite data](../../KSVacuum/EllipticCoverEnergyFlowActual.lean), [All rectangular bounds](../../KSVacuum/EllipticPeriodicFormUniform.lean), [gradient kernel on rectangles](../../KSVacuum/EllipticPeriodicFormGradient.lean), [trace on rectangles](../../KSVacuum/EllipticPeriodicFormEstimate.lean), [Rectangular cell matrices and sums](../../KSVacuum/EllipticPeriodicFormNormalization.lean), [weighted rectangular entry bound](../../KSVacuum/EllipticPeriodicFormBound.lean), [exact grouping of child values](../../KSVacuum/EllipticBlockProduct.lean), [finite periodic cells](../../KSVacuum/EllipticPositiveCells.lean), [normalization](../../KSVacuum/EllipticNormalization.lean), [gradient kernel](../../KSVacuum/EllipticCellGauge.lean), [trace inequality](../../KSVacuum/EllipticAssignedTrace.lean), [scope](../../docs/UnequalGrids.md#positive-assignments-and-the-local-trace-bound) |
| Proposition 11, geometry | [Section 3](fiber.tex), Proposition 3.1. Construct the rectangular forest, six-link inverse and Jacobian, prove the gap and the stationary margin. | [StarOperator](../../KSVacuum/StarOperator.lean), [SixDeterminant](../../KSVacuum/SixDeterminant.lean), [CubeLaw](../../KSVacuum/CubeLaw.lean), [WindowFamily](../../KSVacuum/WindowFamily.lean) |
| Proposition 11, integration | [Section 4](expansion.tex). Use a smooth extension on the entire smaller image. The variance recursion in Lemma 4.1 starts directly from `accurate`. The normalized expansion uses the labeled remainder. | [ConstrainedIntegration](../../KSVacuum/ConstrainedIntegration.lean), [RegularPartition](../../KSVacuum/RegularPartition.lean), [EighthDegree](../../KSVacuum/EighthDegree.lean) |
| Proposition 11, uniform iteration | [Section 5](expansion.tex) and [Section 10.2](assembly.tex). Prove full-span composition first, then estimate errors from discarding intermediate slots for the finite ladder. | [TensorLevel](../../KSVacuum/TensorLevel.lean), [TensorClosure](../../KSVacuum/TensorClosure.lean), [LocalSources](../../KSVacuum/LocalSources.lean) |
| Initial list and draft (13) | [Section 6](initial.tex). The proof uses the small-time classical path, connected face series, a product barrier and conditional bridge survival. | [Hamiltonian](../../KSVacuum/Hamiltonian.lean), [PhysicalPotential](../../KSVacuum/PhysicalPotential.lean) |
| Draft (12), (24), (30) and the exceptional probabilities | [Sections 7–8](tails.tex). Establish the unrestricted microscopic bound, then uniform-grid tails, pressure oscillation, and the reflected-word induction in that order. | [MicroRing](../../KSVacuum/MicroRing.lean), [FineTests](../../KSVacuum/FineTests.lean) |
| Proposition 3 | [Theorem 9.1 and Sections 10–11](assembly.tex). Separate the pushforward error from the history-ratio error. Use one scalar per time for each fixed list. | [FineHistory](../../KSVacuum/FineHistory.lean), [MicroMatch](../../KSVacuum/MicroMatch.lean), [PhysicalReference](../../KSVacuum/PhysicalReference.lean), [NeumannChart](../../KSVacuum/NeumannChart.lean) |

## Scope

The analytic steps involving finite-dimensional heat kernels, Brownian bridges, the nonlinear reconstruction, and reflection estimates still need Lean proofs. The last two sections describe how the resulting estimates match the project records. The weak-box inputs `first`, `second` and `half` require the additional pinned Gaussian comparisons of manuscript §6. The [fiber version](../../KSVacuum/FiberComparison.lean) also requires `layers`. The present proof makes no claim to finish those comparisons or Theorem 1.

## Reproduce the build and finite checks

From the directory containing `Proposition3Audit.tex`, use a TeX installation with `latexmk`, pdfLaTeX, Latin Modern, `microtype`, `cleveref` and standard AMS packages. The checks use Python 3.10 or later and its standard library.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=/tmp/ks-prop3-check Proposition3Audit.tex
python3 prop3/checks.py
```

The script checks the two one-sided electric traces and the magnetic interpolation numerically, including zero momentum. It uses exact arithmetic for composite flux and star identities on unequal test grids, the large scalar-adjoint difference, the retained derivative orders and comparisons of three log-integral expansions. The finite calculations check formulas and signs. The estimates uniform in depth, volume and mesh are proved in the text.
