# Theorem 1 proof notes

Read the [proof notes](../archive/2026-12-30/Theorem1Audit.pdf) or build the [LaTeX master](../archive/2026-12-30/Theorem1Audit.tex). Theorem 1 and the draft section numbers in the notes refer to the [archived vacuum-preparation draft](../archive/KS_vacuum.pdf), SHA-256 `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`. The [current paper](../UniformGap.pdf) gives the preparation path as Theorem 2 and the circuit result as Theorem 3. The short-distance argument uses the [Proposition 3 companion](../archive/2026-12-30/Proposition3Audit.pdf), called RH, with its own [proof guide](../prop3/README.md). References to commit `17f43ea` describe the earlier formalization.

## What Lean verifies

**Theorem 1 of [UniformGap](../UniformGap.pdf) is proved in Lean 4.37.1.** Commit `3314499` contains [`KSVacuum.Physical.UniformGap.theorem_one`](../../KSVacuum/PhysicalUniformGap.lean). For every $0<x_0\le X<\infty$ there is a single $\gamma(x_0,X)>0$ such that

$$
 E_1(N,x)-E_0(N,x)\ge\gamma(x_0,X)
 \qquad (N\ge4\ \text{even},\quad x_0\le x\le X).
$$

Here $x=g^2L$, the lattice spacing in these units is $x/N$, and energies are measured in units of $g^2$. The two lowest energies, counted with multiplicity, are those of the [unpinned Hamiltonian](../../KSVacuum/PhysicalUniformForm.lean) on the gauge-invariant Hilbert space. In the notation of these notes the operator is $\mathcal L_{x,0}/x$. The bound may depend on both ends of the interval.

**Lean also proves both spectral inequalities in Theorem 1 of the vacuum draft.** For every sufficiently large $m=2^j$ and every $X>0$, [FixedBox.theorem_one](../../KSVacuum/PhysicalPinnedGap.lean) gives one $\gamma(m,X)>0$ for all even $N\ge4$, both for $\mathcal L_{x,1}$ with $0<x\le X$ and for $\mathcal L_{X,u}$ with $0\le u\le1$. The pitch is chosen before $X$ and the denominator is the one specified in [Section 1](../archive/2026-12-30/theorem1/weak.tex).

[The operator theorem](../../KSVacuum/PhysicalPinnedPath.lean) gives the same bound for a simple isolated ground energy of a self-adjoint Hamiltonian on the invariant Hilbert space. The [matrix theorem](../../KSVacuum/WeakMaxwellMatrixEndpoint.lean) uses the fundamental representation for each link. See the [proof guide](../../docs/PinnedGap.md) and [expanded reader check](../CheckPinnedGap.lean).

The circuit construction and its gate-complexity analysis are presented in natural language.

## Mathematical argument in the notes

- For the explicit [smoothing denominator](../../KSVacuum/Smoothing.lean) and a sufficiently large fixed dyadic ratio, the two physical gap lower bounds are uniform in the even side count at fixed upper box size. Sections 1–3 give the bound log(2)/41 for every even N ≥ 4 at sufficiently small positive x. The upper endpoint of this small-x interval depends on the fixed ratio and is not numerically calibrated. Section 4 treats compact intervals away from zero.
- Sections 5–7 construct a polynomial circuit in the lattice count and requested precision bits for fixed polynomial-time computable box size. The output is compared in the uncut space after internal measurement records are discarded. No success postselection is needed. Section 7.4 makes explicit the existential fixed threshold and the treatment of bounded exceptions.
- Appendix A gives a direct check of the weak-coupling well and of the error of the exact cell amplitudes. Appendix B derives the two-band estimate on boxes with arbitrary exterior pins. Both allow the corresponding mathematical arguments to be read independently of their Lean counterparts.
- [Appendix C](../archive/2026-12-30/theorem1/parameters.tex) tracks the pressure and volume factors as the interval of box sizes changes. It gives an optional uniform padding rule from rational bounds on X and one universal integer. The integer is independent of X and has no numerical calibration.

## Standalone Lean check

[TheoremOneThreshold.lean](../../KSVacuum/TheoremOneThreshold.lean) proves the time-40 estimate directly against the project's oscillator envelope, constructs `KSVacuum.TheoremOne.forty`, and verifies log(2)/41 > 1/60. Its theorem `small_box_of_fiber` takes a `FiberInput` with this time and 36 ≤ m. The [unconditional theorem](../../KSVacuum/WeakGaussianAll.lean) `Physical.eventual_floor` gives the bound for all sufficiently large integer pitches. [Threshold.lean](Threshold.lean) checks the time-40 estimates and the conditional reduction. [CheckPinnedGap.lean](../CheckPinnedGap.lean) checks the unconditional lower bound. The standard `bash verify.sh` command runs both files.

To check the time-40 statements separately after building the project, use the `run_lean_limited` function in the [repository guide](../../README.md) from the repository root.

```sh
lake --no-build query +KSVacuum.TheoremOneThreshold:transImports >/dev/null &&
  run_lean_limited lake env lean -DwarningAsError=true paper/theorem1/Threshold.lean
```

## Verification map

[The paired histories](../../KSVacuum/CoverKernelThermalPair.lean) share their terminal coefficients and the scalar doubles exactly with the period. [Physical.gaussian_layers](../../KSVacuum/PhysicalGaussianEndpoint.lean) constructs the Gaussian data, and [GaussianLayers.thermal](../../KSVacuum/PhysicalGaussianPath.lean) supplies `ThermalFibers` at the chosen parameters. The [three fixed-closure comparisons](../../KSVacuum/CoverKernelLayerActual.lean) use one conversion for the short period at strength $1$ and the long period at strengths $1$ and $1/2$. [ThermalInput.complete](../../KSVacuum/CoverKernelThermalComplete.lean) gives the weak input of [Physical.thermal_path](../../KSVacuum/PhysicalThermalPath.lean).

The earlier [`Physical.fiber_reduction`](../../KSVacuum/FiberReduction.lean) takes a `FiberInput` and separate `CompactInput` records as hypotheses. Its conclusion includes both gap inequalities and the eventual [FromCells](../../KSVacuum/CellSeed.lean) statement. The compact proof now uses [`BareCompact`](../../KSVacuum/MicroLocalCompact.lean) directly.

| Mathematical step | New argument | Lean entry points |
| --- | --- | --- |
| Regular measures and tails | RH §§9–10 and [§1.2](../archive/2026-12-30/theorem1/weak.tex). Include the actual density error in an invariant version of the action before tree fixing. | [FineHistory](../../KSVacuum/FineHistory.lean), [FineTests](../../KSVacuum/FineTests.lean), [MicroMatch](../../KSVacuum/MicroMatch.lean) |
| Terminal chart at a fixed closure | [§§1.3–1.4](../archive/2026-12-30/theorem1/weak.tex). One Haar closure, exact volume, twisted words and a Maxwell bound. The same chart exponent 34 handles all three comparisons. | [WeakTerminalInsert](../../KSVacuum/WeakTerminalInsert.lean), [WeakTerminalJacobian](../../KSVacuum/WeakTerminalJacobian.lean), [WeakMaxwellLower](../../KSVacuum/WeakMaxwellLower.lean), [ChartDensity](../../KSVacuum/ChartDensity.lean), [ChartOffset](../../KSVacuum/ChartOffset.lean), [FreeAction](../../KSVacuum/FreeAction.lean), [FiberChart](../../KSVacuum/FiberChart.lean) |
| Quotient by redundant directions | [§§2.1–2.2](../archive/2026-12-30/theorem1/layers.tex). The determinant on the actual quotient follows by factoring the parameter kernel before taking the complementary block. | [CircleSplit](../../KSVacuum/CircleSplit.lean), [IntervalSeam](../../KSVacuum/IntervalSeam.lean), [IntervalReference](../../KSVacuum/IntervalReference.lean), [StarOperator](../../KSVacuum/StarOperator.lean), [SixDeterminant](../../KSVacuum/SixDeterminant.lean) |
| Common Hessian on the time cover | [§§2.3–2.4](../archive/2026-12-30/theorem1/layers.tex). Use a two-layer cell, keep spatial images, extend the rooted stationary identity to bounded twisted fields and prove the uniform spectral window. | [LogDensity](../../KSVacuum/LogDensity.lean), [RotationImages](../../KSVacuum/RotationImages.lean), [ColoredOperator](../../KSVacuum/ColoredOperator.lean), [GaussianLayer](../../KSVacuum/GaussianLayer.lean), [GaussianStack](../../KSVacuum/GaussianStack.lean) |
| Fixed-closure Gaussian identity | [§2.5](../archive/2026-12-30/theorem1/layers.tex). Separate the microscopic tree Jacobian from the longitudinal integral. Use the actual oscillator frequencies and the same insertion mesh at both lengths. | [FreeIntervals](../../KSVacuum/FreeIntervals.lean), [GaussianInsertions](../../KSVacuum/GaussianInsertions.lean), [FiberLedger](../../KSVacuum/FiberLedger.lean), [FiberComparison](../../KSVacuum/FiberComparison.lean) |
| Shrinking-box trace ratio | [§3](../archive/2026-12-30/theorem1/spectrum.tex). The three pairs are short at strength one, long at one and long at one half. Use one marked slice for the tilted force estimate. | [SampledEnergy](../../KSVacuum/SampledEnergy.lean), [PhysicalDoubling](../../KSVacuum/PhysicalDoubling.lean), [TrotterTrace](../../KSVacuum/TrotterTrace.lean), [FirstFailure](../../KSVacuum/FirstFailure.lean), [DirectGap](../../KSVacuum/DirectGap.lean), [FiniteCount](../../KSVacuum/FiniteCount.lean) |
| Explicit finite-volume constant | [§4](../archive/2026-12-30/theorem1/compact.tex). The full kernel is compared at physical time 20, then the rank-one estimate on the first two modes passes to the gauge sector by the variational principle. | [PWHeatTable](../../KSVacuum/PWHeatTable.lean), [PhysicalMultiplier](../../KSVacuum/PhysicalMultiplier.lean), [PWHeatRows](../../KSVacuum/PWHeatRows.lean), [PWHeatRemainder](../../KSVacuum/PWHeatRemainder.lean), [PWFiniteGap](../../KSVacuum/PWFiniteGap.lean) |
| Positive box sizes | RH §11, [§4](../archive/2026-12-30/theorem1/compact.tex) and [Appendix B](../archive/2026-12-30/theorem1/bands.tex). Choose the trace cap before the stricter stop. Compare subprobabilities before decoding, then use the two actual marginal densities. | [NeumannChart](../../KSVacuum/NeumannChart.lean), [NeumannTwoBands](../../KSVacuum/NeumannTwoBands.lean), [PhysicalReference](../../KSVacuum/PhysicalReference.lean), [CompactTransfer](../../KSVacuum/CompactTransfer.lean), [BareRange](../../KSVacuum/BareRange.lean), [MicroLocalCompact](../../KSVacuum/MicroLocalCompact.lean), [TheoremOneBound](../../KSVacuum/TheoremOneBound.lean) |
| Link basis, Casimir and moments | [§5](../archive/2026-12-30/theorem1/preparation.tex). Normalized coefficients, exact polynomial moments, local tree pullbacks and the kinetic eigenvalues. | [Verification guide](../../docs/LinkBasis.md), [PWBasis](../../KSVacuum/PWBasis.lean), [PWCasimir](../../KSVacuum/PWCasimir.lean), [PWIntegrate](../../KSVacuum/PWIntegrate.lean), [PWDigits](../../KSVacuum/PWDigits.lean) |
| Computable seed | [§5](../archive/2026-12-30/theorem1/preparation.tex) and [Appendix A](../archive/2026-12-30/theorem1/well.tex). Approximate conditional bin masses from below and use a specific rounded matrix and polar factor. | [ScheduledGaussian](../../KSVacuum/ScheduledGaussian.lean), [SmoothSeed](../../KSVacuum/SmoothSeed.lean), [InitialCovariance](../../KSVacuum/InitialCovariance.lean), [TreeWaves](../../KSVacuum/TreeWaves.lean) |
| Adiabatic evolution and gates | [§6](../archive/2026-12-30/theorem1/circuits.tex). The full derivative permits time `S^1000`. A relative derivative estimate also justifies `S^530`. Positive quadrature and two reflections implement the nonlocal multiplier compression. | [Schedule note](../../docs/Schedule.md#the-revised-main-proof), [MainCutoff](../../KSVacuum/MainCutoff.lean), [HopfNodes](../../KSVacuum/HopfNodes.lean), [CodeSchedule](../../KSVacuum/CodeSchedule.lean), [Candidate](../../KSVacuum/Candidate.lean), [shorter variant](../../KSVacuum/ScheduledRamps.lean) |
| Endpoint precision | [§7](../archive/2026-12-30/theorem1/precision.tex). The common full cutoff has an exponential spin tail. Choose the register with lowest median energy across independent outputs. | [UnrestrictedGap](../../KSVacuum/UnrestrictedGap.lean), [CommonReadout](../../KSVacuum/CommonReadout.lean), [SelectionPicker](../../KSVacuum/SelectionPicker.lean), [Unconditional](../../KSVacuum/Unconditional.lean), [AllInputs](../../KSVacuum/AllInputs.lean), [TaylorReadout](../../KSVacuum/TaylorReadout.lean), [ScheduleExistence](../../KSVacuum/ScheduleExistence.lean), [error budget](../../docs/Schedule.md#selection-after-discarding-the-records) |

The [`FiberChart.physical` and `FiberChart.quadratic`](../../KSVacuum/FiberChart.lean) fields require exact integral identities before the asymptotic estimates. The [reconstruction of the physical integrals](../../KSVacuum/WeakTerminalPair.lean) and [Gaussian reduction](../../KSVacuum/CoverKernelLayerCumulative.lean) establish the identities before the trace comparison.

## Reproduction

From `paper/` run the following commands using pdfLaTeX with Latin Modern, `microtype`, `cleveref`, the AMS packages and the other packages imported by the master.

```sh
out=$(mktemp -d)
latexmk -norc -cd -pdf -interaction=nonstopmode -halt-on-error -outdir="$out" \
  -pdflatex="pdflatex -no-shell-escape %O %S" archive/2026-12-30/Theorem1Audit.tex
python3 theorem1/checks.py
```

[The finite checks](checks.py) need Python 3.10 or newer and only the standard library.

- Six exact integer determinant calculations test the quotient for a step from four or five spatial sites to two with pitch two, with both seam signs and two time lengths. These small grids include a deliberately unequal case outside the even-count theorem.
- Twelve Gaussian comparisons use these same maps. One calculation solves the zero-output constraints for the reserved links and forms the free Hessian. The coarse covariance is computed separately from the pinned tree section as in the matrix identity of §2.4. Their combined integral is compared to the full tree integral and to the temporal Fourier determinant of the sampled oscillator. The determinant calculations in this comparison use floating point.
- Twelve additional tests check temporal images and twists, including three-colour rotations. Sixteen microscopic tests check Gaussian normalization with a pin mixing free frequencies. Eighteen test grids check winding distributions and the sampled frequency floor.
- Further checks cover Peter–Weyl coefficients, the discarded-record selection rule, and the size estimates.

These small finite tests do not establish a limit, simulate the large circuit or certify the analytic inputs.

See the [archive](../archive/2026-12-30/README.md) for the other manuscripts and their build commands. The standalone Lean check needs the project checkout and dependencies.
