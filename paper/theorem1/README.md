# Theorem 1 proof notes

Read the [PDF](../Theorem1Audit.pdf) or build the [LaTeX master](../Theorem1Audit.tex). The short-distance argument is in the [Proposition 3 companion](../Proposition3Audit.pdf), called RH, with its own [proof guide](../prop3/README.md). The target is Theorem 1 on page 1 of [KS_vacuum.pdf](../KS_vacuum.pdf). The manuscript SHA-256 is `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`.

This is a proposed mathematical proof for review and later formalization. It depends on the regular-history estimates proved in RH. **Theorem 1 remains open in Lean.** The numerical threshold has since been integrated into the library. No change to the manuscript or proof sources in `KSVacuum/` is required to read these notes.

## What is proved in the notes

- For the explicit [smoothing denominator](../../KSVacuum/Smoothing.lean) and a sufficiently large fixed dyadic ratio, the two physical gap lower bounds are uniform in the even side count at fixed upper box size. Sections 1–3 give the bound log(2)/41 for every even N ≥ 4 at sufficiently small positive x. The upper endpoint of this small-x interval depends on the fixed ratio and is not numerically calibrated. Section 4 treats compact intervals away from zero.
- Sections 5–7 construct a polynomial circuit in the lattice count and requested precision bits for fixed polynomial-time computable box size. The output is compared in the uncut space after internal measurement records are discarded. No success postselection is needed. Section 7.4 makes explicit the existential fixed threshold and the treatment of bounded exceptions.
- Appendix A gives a direct check of the weak-coupling well and of the error of the exact cell amplitudes. Appendix B derives the two-band estimate on boxes with arbitrary exterior pins. Both allow the corresponding mathematical arguments to be read independently of their Lean counterparts.
- [Appendix C](parameters.tex) tracks the pressure and volume factors as the interval of box sizes changes. It gives an optional uniform padding rule from rational bounds on X and one universal integer. The integer is independent of X and has no numerical calibration.

## Standalone Lean check

[TheoremOneThreshold.lean](../../KSVacuum/TheoremOneThreshold.lean) proves the time-40 estimate directly against the project's oscillator envelope, constructs `KSVacuum.TheoremOne.forty`, and verifies log(2)/41 > 1/60. Its theorem `small_box_of_fiber` gives the log(2)/41 conclusion **assuming** a `FiberInput` with this time and 36 ≤ m. The companion [Threshold.lean](Threshold.lean) checks the public statements. After building the project, run this from the repository root.

```sh
lake env lean -DwarningAsError=true paper/theorem1/Threshold.lean
```

## Verification map

The top-level [Physical.fiber_reduction](../../KSVacuum/FiberReduction.lean) assumes `X > 0`, `36 ≤ m`, dyadic `m`, a fixed `Physical.Microscopic.FiberInput`, and a `CompactInput` for each `0 < x₀ ≤ X`. Its conclusion includes both gap inequalities and the eventual [FromCells](../../KSVacuum/CellSeed.lean) statement. The gate and preprocessing bounds require separate work even after that implication is applied.

| Mathematical step | New argument | Lean entry points |
| --- | --- | --- |
| Regular measures and tails | RH §§9–10 and [§1.2](weak.tex). Include the actual density error in an invariant version of the action before tree fixing. | [FineHistory](../../KSVacuum/FineHistory.lean), [FineTests](../../KSVacuum/FineTests.lean), [MicroMatch](../../KSVacuum/MicroMatch.lean) |
| Terminal chart at a fixed closure | [§§1.3–1.4](weak.tex). One Haar closure, exact volume, twisted words and a Maxwell bound. The same chart exponent 34 handles all three comparisons. | [ChartDensity](../../KSVacuum/ChartDensity.lean), [ChartOffset](../../KSVacuum/ChartOffset.lean), [FreeAction](../../KSVacuum/FreeAction.lean), [FiberChart](../../KSVacuum/FiberChart.lean) |
| Quotient by redundant directions | [§§2.1–2.2](layers.tex). The determinant on the actual quotient follows by factoring the parameter kernel before taking the complementary block. | [CircleSplit](../../KSVacuum/CircleSplit.lean), [IntervalSeam](../../KSVacuum/IntervalSeam.lean), [IntervalReference](../../KSVacuum/IntervalReference.lean), [StarOperator](../../KSVacuum/StarOperator.lean), [SixDeterminant](../../KSVacuum/SixDeterminant.lean) |
| Common Hessian on the time cover | [§§2.3–2.4](layers.tex). Use a two-layer cell, keep spatial images, extend the rooted stationary identity to bounded twisted fields and prove the uniform spectral window. | [LogDensity](../../KSVacuum/LogDensity.lean), [RotationImages](../../KSVacuum/RotationImages.lean), [ColoredOperator](../../KSVacuum/ColoredOperator.lean), [GaussianLayer](../../KSVacuum/GaussianLayer.lean), [GaussianStack](../../KSVacuum/GaussianStack.lean) |
| Fixed-closure Gaussian identity | [§2.5](layers.tex). Separate the microscopic tree Jacobian from the longitudinal integral. Use the actual oscillator frequencies and the same insertion mesh at both lengths. | [FreeIntervals](../../KSVacuum/FreeIntervals.lean), [GaussianInsertions](../../KSVacuum/GaussianInsertions.lean), [FiberLedger](../../KSVacuum/FiberLedger.lean), [FiberComparison](../../KSVacuum/FiberComparison.lean) |
| Shrinking-box trace ratio | [§3](spectrum.tex). The three pairs are short at strength one, long at one and long at one half. Use one marked slice for the tilted force estimate. | [SampledEnergy](../../KSVacuum/SampledEnergy.lean), [PhysicalDoubling](../../KSVacuum/PhysicalDoubling.lean), [TrotterTrace](../../KSVacuum/TrotterTrace.lean), [FirstFailure](../../KSVacuum/FirstFailure.lean), [DirectGap](../../KSVacuum/DirectGap.lean), [FiniteCount](../../KSVacuum/FiniteCount.lean) |
| Explicit finite-volume constant | [§4](compact.tex). The full kernel is compared at physical time 20, then the rank-one estimate on the first two modes passes to the gauge sector by the variational principle. | [PWHeatTable](../../KSVacuum/PWHeatTable.lean), [PhysicalMultiplier](../../KSVacuum/PhysicalMultiplier.lean), [PWHeatRows](../../KSVacuum/PWHeatRows.lean), [PWHeatRemainder](../../KSVacuum/PWHeatRemainder.lean), [PWFiniteGap](../../KSVacuum/PWFiniteGap.lean) |
| Positive box sizes | RH §11, [§4](compact.tex) and [Appendix B](bands.tex). Choose the trace cap before the stricter stop. Compare subprobabilities before decoding, then use the two actual marginal densities. | [NeumannChart](../../KSVacuum/NeumannChart.lean), [NeumannTwoBands](../../KSVacuum/NeumannTwoBands.lean), [PhysicalReference](../../KSVacuum/PhysicalReference.lean), [CompactTransfer](../../KSVacuum/CompactTransfer.lean), [BareRange](../../KSVacuum/BareRange.lean), [TheoremOneBound](../../KSVacuum/TheoremOneBound.lean) |
| Link basis, Casimir and moments | [§5](preparation.tex). Normalized coefficients, exact polynomial moments, local tree pullbacks and the kinetic eigenvalues. | [Verification guide](../../docs/LinkBasis.md), [PWBasis](../../KSVacuum/PWBasis.lean), [PWCasimir](../../KSVacuum/PWCasimir.lean), [PWIntegrate](../../KSVacuum/PWIntegrate.lean), [PWDigits](../../KSVacuum/PWDigits.lean) |
| Computable seed | [§5](preparation.tex) and [Appendix A](well.tex). Approximate conditional bin masses from below and use a specific rounded matrix and polar factor. | [ScheduledGaussian](../../KSVacuum/ScheduledGaussian.lean), [SmoothSeed](../../KSVacuum/SmoothSeed.lean), [InitialCovariance](../../KSVacuum/InitialCovariance.lean), [TreeWaves](../../KSVacuum/TreeWaves.lean) |
| Adiabatic evolution and gates | [§6](circuits.tex). The full derivative permits time `S^1000`. A relative derivative estimate also justifies `S^530`. Positive quadrature and two reflections implement the nonlocal multiplier compression. | [Schedule note](../../docs/Schedule.md#the-revised-main-proof), [MainCutoff](../../KSVacuum/MainCutoff.lean), [HopfNodes](../../KSVacuum/HopfNodes.lean), [CodeSchedule](../../KSVacuum/CodeSchedule.lean), [Candidate](../../KSVacuum/Candidate.lean), [shorter variant](../../KSVacuum/ScheduledRamps.lean) |
| Endpoint precision | [§7](precision.tex). The common full cutoff has an exponential spin tail. Choose the register with lowest median energy across independent outputs. | [UnrestrictedGap](../../KSVacuum/UnrestrictedGap.lean), [CommonReadout](../../KSVacuum/CommonReadout.lean), [SelectionPicker](../../KSVacuum/SelectionPicker.lean), [Unconditional](../../KSVacuum/Unconditional.lean), [AllInputs](../../KSVacuum/AllInputs.lean), [TaylorReadout](../../KSVacuum/TaylorReadout.lean), [ScheduleExistence](../../KSVacuum/ScheduleExistence.lean), [error budget](../../docs/Schedule.md#selection-after-discarding-the-records) |

The core outstanding constructions in Lean are the RH measures and estimates, the `FiberComparison` fields `layers`, `short`, `long`, `first`, `second`, `half`, `tails`, and the uniform `CompactInput.histories`. The `FiberChart.physical` and `FiberChart.quadratic` fields are equalities before asymptotic estimates. A multiplicative approximation for the final trace alone would leave these fields unproved. The circuit proof also requires a computational model and uniform bit and gate bounds for the stated algorithms.

## Reproduction

From the directory containing `Theorem1Audit.tex` run the following commands using pdfLaTeX with Latin Modern, `microtype`, `cleveref`, the AMS packages and the other packages imported by the master.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=/tmp/ks-theorem1-check Theorem1Audit.tex
python3 theorem1/checks.py
```

[The finite checks](checks.py) need Python 3.10 or newer and only the standard library.

- Six exact integer determinant calculations test the quotient for a step from four or five spatial sites to two with pitch two, with both seam signs and two time lengths. These small grids include a deliberately unequal case outside the even-count theorem.
- Twelve Gaussian comparisons use these same maps. One calculation solves the zero-output constraints for the reserved links and forms the free Hessian. The coarse covariance is computed separately from the pinned tree section as in the matrix identity of §2.4. Their combined integral is compared to the full tree integral and to the temporal Fourier determinant of the sampled oscillator. The determinant calculations in this comparison use floating point.
- Twelve additional tests check temporal images and twists, including three-colour rotations. Sixteen microscopic tests check Gaussian normalization with a pin mixing free frequencies. Eighteen test grids check winding distributions and the sampled frequency floor.
- Further checks cover Peter–Weyl coefficients, the discarded-record selection rule, and the size estimates.

These small finite tests do not establish a limit, simulate the large circuit or certify the analytic inputs.

The companion can be rebuilt separately with the same command using `Proposition3Audit.tex`. The two LaTeX builds and Python tests also work from the extracted source archive. The standalone Lean check needs the project checkout and dependencies. Relative links into `KSVacuum/`, `docs/` and the manuscript refer to that checkout.
