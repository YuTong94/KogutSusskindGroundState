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

[Physical.dyadic_gaussian](../KSVacuum/PhysicalGaussianDyadic.lean) reduces the full-pin weak endpoint to [GaussianLayers](../KSVacuum/PhysicalGaussianPath.lean). It requires one set of bounds for all admissible sizes as the coupling tends to zero. The compact-interval estimate and the unpinning estimate are unconditional. **The uniform full-pin endpoint remains open in Lean.**

1. **Physical integral.** [restore_law](../KSVacuum/WeakTerminalRestore.lean) restores independent Haar links from the spatial tree, temporal root transports and one closing variable. [integrated](../KSVacuum/WeakTerminalIntegral.lean) combines disintegration with the angular change of variables. [short_physical and long_physical](../KSVacuum/WeakTerminalPair.lean) give the required extensive scalar on the two circles.
2. **Comparison on the chart.** [Twisted.maxwell](../KSVacuum/WeakMaxwellLower.lean) bounds the quadratic action. [Realizes.halfWords](../KSVacuum/WeakHalfRealizes.lean) supplies the chart error for the actual scheduled products. [fibers_of_gaussian](../KSVacuum/CoverKernelLayerPair.lean) combines the estimates and the physical identities with the three fixed-closure Gaussian amplitude laws.
3. **Microscopic normalization.** [microscopic_action](../KSVacuum/WeakMicroAction.lean) identifies the assigned action with the normal modes and a based gradient energy, including the twisted seam. [initial_amplitude](../KSVacuum/CoverKernelLayerInitial.lean) computes the common scalar before any block is eliminated.
4. **Gaussian layers.** [FreeStep](../KSVacuum/CoverKernelLayerCount.lean) records the exact dimensions and Jacobian. [Blocks.periods](../KSVacuum/CoverKernelLayerStack.lean) verifies the summability hypotheses. [circle_minimum](../KSVacuum/WeakMaxwellMinimum.lean) proves the minimum at each twist. [Stencil.image](../KSVacuum/WeakGaussianImage.lean) sums all windings. [physical_fiber](../KSVacuum/WeakSymbolPhysical.lean) proves a uniform spectral window at all real frequencies for the numbered forest stencil by testing ordinary periodic repetitions. [quotient_law](../KSVacuum/WeakQuotientActual.lean) gives the Jacobian for the fixed-twist quotient. [fine_pin](../KSVacuum/CoverKernelLayerPin.lean) identifies the first variation of the observed pin.
5. **Remaining assembly.** [gaussian_of_reductions](../KSVacuum/CoverKernelLayerReduction.lean) needs a common kernel for each pair of layers and the actual Gaussian reductions at both lengths, including the half-strength insertion. For [FreeStep.reduction](../KSVacuum/WeakQuotientStep.lean) the translated quadratic form must agree with the numbered kernel in the same coordinates as the quotient Jacobian. These steps must compose between the specified microscopic and terminal integrals.
