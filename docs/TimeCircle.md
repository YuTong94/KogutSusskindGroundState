# The normalization on a time circle

Section 6.1 requires one additive term proportional to the length. A constant per circle would survive taking twice the short log trace minus the long one. The formalization separates three issues.

## Volume

[Circle.split_law](../KSVacuum/CircleSplit.lean) splits Lebesgue measure into quotient variables and based potentials and temporal translations. The triangular determinant works even when a color is fixed. [Interval.internal_gradients](../KSVacuum/IntervalSeam.lean) and [IntervalReference](../KSVacuum/IntervalReference.lean) track the lost parameters through a reduction. [StarVolume](../KSVacuum/StarVolume.lean) changes the six reserved real components per star and color, allowing measurable triangular translations.

## Determinants on the cover

One time cell can contain a full parity period. At a given step, let H(j) be real matrices of size d indexed by integer time displacement j. [Fiber](../KSVacuum/LogDensity.lean) requires the following uniform input.

* For α > 0 the row sums over columns and j, weighted by exp(α|j|), are bounded by M. The [definition](../KSVacuum/CoverSymbol.lean) includes absolute summability.
* At every real frequency the matrix Fourier symbol is Hermitian with eigenvalues in [a,b] for 0 < a ≤ b.

For a twist O the [real Hessian](../KSVacuum/ColoredOperator.lean) sums the entries from every lift of the time difference, applying the corresponding integer power of O on color. The [Fourier identity](../KSVacuum/CoverImages.lean) and [common color basis](../KSVacuum/RotationFrames.lean) factor the determinant. [Positivity](../KSVacuum/TwistedPositive.lean) is proved for the full real matrix.

[LogPeriod](../KSVacuum/LogPeriod.lean) truncates the trace series of the rescaled contraction after a number of terms proportional to the shorter period. The spectral tail and the weighted Fourier bound both decay exponentially at this choice. Frequencies below the shorter period have identical averages on both circles. The Cauchy limit of the density supplies the common slope.

[GaussianLayer](../KSVacuum/GaussianLayer.lean) includes the ordinary positive Jacobian per cell. For T cells and j colors, the error in the log integral is at most

```
T d j (2b/a + 4) exp(-γ T) / 2
γ = (a/b) α / (2 max(2, 1 + M/b)).
```

This holds at every positive variance, with the same slope for every orthogonal twist. The slope can depend on the kernel, cell Jacobian, number of colors and variance.

## Uniformity and the thermal charts

[Periods](../KSVacuum/GaussianStack.lean) numbers the reductions from coarse to fine. It requires Tᵢ ≥ log²(1/x) + i and x² Tᵢ dᵢ j ≤ A Tᵢ³. For other period bounds one can use the estimate [before summation](../KSVacuum/GaussianStack.lean). The summed error at either length is at most Cx for all sufficiently small x. There is no bound on the number of reductions.

[Conversion.offset](../KSVacuum/FiberOffset.lean) integrates the inequalities over a single Haar probability. [FiberChart.thermal](../KSVacuum/FiberChart.lean) compensates the scalar discrepancy by translating the action and the chart normalization together. This uses half the residual allowance, which eventually dominates Cx. The physical integral is unchanged. [FiberComparison.assemble](../KSVacuum/FiberComparison.lean) uses the same layers, Jacobians and extensive constants at all three comparisons, including the half-strength insertion.

## The physical terminal charts

[Physical.thermal_path](../KSVacuum/PhysicalThermalPath.lean) uses the compact-interval theorem directly. [ThermalInput.complete](../KSVacuum/CoverKernelThermalComplete.lean) passes from the actual paired histories to the weak comparison. The remaining hypothesis `ThermalFibers` asks for fixed-closure charts for the short circle at full strength and the doubled circle at full and half strength. All three must use one `Conversion`.

The following steps identify what is already proved and what the final assembly must supply.

1. **Physical integral.** [restore_law](../KSVacuum/WeakTerminalRestore.lean) restores independent Haar links from the spatial tree, temporal root transports and one closing variable. [disintegrate](../KSVacuum/WeakTerminalInsert.lean) averages over gauge orbits. [domain_iff](../KSVacuum/WeakTerminalTest.lean), [the angular domain](../KSVacuum/WeakTerminalCube.lean) and [weight_product](../KSVacuum/WeakTerminalJacobian.lean) supply the tests and density. The next identity is `FiberChart.physical`. It requires combining this disintegration with the angular change of variables, including the vanishing contribution outside the chart. The gauge average permits the representative action to depend on the frame.
2. **Comparison on the chart.** [Twisted.maxwell](../KSVacuum/WeakMaxwellLower.lean) bounds the quadratic action with the twist applied on the cover. [Twisted.eval_cutoff](../KSVacuum/WeakMaxwellClipped.lean) controls replacing the smooth cutoff by the angular logarithm for a supplied family of words. The actual loop products, their linear readings and their third length moment still have to be identified to obtain `HalfWords`.
3. **Gaussian normalization.** [FiberChart.quadratic](../KSVacuum/FiberChart.lean) equates the microscopic amplitude to a terminal integral times the Gaussian layer factors and one microscopic exponential. The [argument at fixed closure](../paper/theorem1/layers.tex) requires the actual quotient Jacobians, twisted minimum, Hessian estimates, period bounds and free-mode normalization. These are needed for the particular spatial responses in [ScheduledRun.matrix](../KSVacuum/CoverKernelThermalAxes.lean). The common shift then follows from the comparison above.
