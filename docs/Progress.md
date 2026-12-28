# Proof inventory

All theorem names in this guide are in the `KSVacuum` namespace. The paper uses even side lengths at least four. Several geometric results hold for every positive length.

## Spatial potential and the classical well

| Claim | Lean result |
| --- | --- |
| Maximal first grid, first ratio in [m,m²), intervals of length n or n+1 | [Plan.first_maximal, Plan.first_pitch, Grid.knot_step](../KSVacuum/Grid.lean) |
| At most 1 + floor(log₂ N) reductions | [Plan.manuscript_depth](../KSVacuum/Grid.lean) |
| Independent tent weights from pairs of uniform draws | [tent_law](../KSVacuum/Average.lean) |
| Left and right gauge action on the actual connector words, also for nonunit links | [detour_gauge](../KSVacuum/Transport.lean) |
| Exact rule including the fallback, arbitrary radial cutoff satisfying the stated bounds | [Grid.block_gauge, Plan.reduce_exact_unitary, Plan.reduce_ball](../KSVacuum/Blocking.lean) |
| Every step preserves rooted periods on flat configurations | [Plan.period_of_flat](../KSVacuum/Blocking.lean) |
| Flat unit fields with both periods trivial admit a periodic trivializing frame | [pureGauge_iff, PureGauge.trivializes](../KSVacuum/Flat.lean) |
| Magnetic trace identity, gauge invariance, uniform bounds on the multiplication potential | [trace_distance, magnetic_gauge, Plan.potential_bounds, Plan.endpoint_bounds](../KSVacuum/Potential.lean) |
| Equation (2), gauge invariance, 0 ≤ P ≤ 16, and the zero set of the pinned classical energy for the manuscript plan | [pinN_spec](../KSVacuum/Potential.lean) |

The finite torus is represented by periodic fields on the integer cover. The magnetic sum uses exactly N² representatives. The proof of the zero set first constructs a frame on the cover and then proves its periodicity from the two root windings. The quantitative estimates use a separate periodic tree gauge below.

## Lemma 2

The three main entry points are [lemma_two_linear](../KSVacuum/LemmaTwo.lean), [pinN_cubic](../KSVacuum/Cubic.lean) and [lemma_two_gradient](../KSVacuum/LemmaTwo.lean). These statements quantify over the actual reduction plan and every admissible radial profile. The quaternion lift uses the half-angle convention of the draft.

* [Smoothing](../KSVacuum/Smoothing.lean) and [Regularity](../KSVacuum/Regularity.lean) give one explicit piecewise-polynomial smoothing on [9/20, 11/20] and prove C⁴ regularity of the full finite-array pin. The denominator is at least both 1/2 and the input radius.
* [Derivative](../KSVacuum/Derivative.lean) differentiates the nonlinear products for skew quaternion inputs. [Linear](../KSVacuum/Linear.lean) constructs B as a real linear map, proves cancellation on periodic gradients and gives exact response on constant fields. [Rows](../KSVacuum/Rows.lean) proves that the longitudinal offset drops out, including the unequal stage. [Packing](../KSVacuum/Packing.lean) and [LinearBound](../KSVacuum/LinearBound.lean) prove the squared operator bound 32m per direction.
* [QuaternionError](../KSVacuum/QuaternionError.lean) and [Cubic](../KSVacuum/Cubic.lean) bound the remainder after subtracting half the sum of the two squared linearized periods by 6144 N¹⁵ ε³ whenever each input angle has norm at most ε. The same estimate holds with the total Euclidean norm as ε.
* [Curvature](../KSVacuum/Curvature.lean) and [RegularBlock](../KSVacuum/RegularBlock.lean) bound detours by filling rectangles, prove that regular inputs activate exact normalization and control the resulting coarse curvature.
* [Velocity](../KSVacuum/Velocity.lean), [ConnectorError](../KSVacuum/ConnectorError.lean) and [Moving](../KSVacuum/Moving.lean) track differentiable curves with arbitrary infinitesimal gauge corrections. [SiteSums](../KSVacuum/SiteSums.lean) and [StepEnergy](../KSVacuum/StepEnergy.lean) sum the resulting bounds with leading constant one in a uniform step.
* [Multiscale](../KSVacuum/Multiscale.lean), [Gradient](../KSVacuum/Gradient.lean) and [LemmaTwo](../KSVacuum/LemmaTwo.lean) iterate the bounds. If the round distances on the exact inputs are at most δⱼ with 4m⁴δⱼ ≤ 1/4, the squared gradient is at most 128m exp((8+16m⁴) 4m⁴ Σδⱼ) P. The squared gradient is defined by duality as the supremum of squared derivatives over periodic angular directions of energy at most one. The inequalities in `pinN_gradient` also apply individually to directions of arbitrary norm.

## Oscillator and tree coordinates (§§5.1 and 7.1)

* [Cycle](../KSVacuum/Cycle.lean), [RowVariance](../KSVacuum/RowVariance.lean) and [Hodge](../KSVacuum/Hodge.lean) prove a periodic pointwise variance inequality with constant N/12, its row-sum consequences and the lattice Hodge identity by summation by parts. In [Oscillator](../KSVacuum/Oscillator.lean), `Hodge.rayleigh_lower` bounds the squared-frequency quotient on the orthogonal complement of gradients below by 5α/6 for 0 ≤ α ≤ 1, for every plan. At full strength this improves the draft's 4/5. This direct real-space argument uses the convex averaging formula for the actual B.
* [PeriodError](../KSVacuum/PeriodError.lean), [Tree](../KSVacuum/Tree.lean) and [OuterWell](../KSVacuum/OuterWell.lean) use the coordinate tree that follows the bottom row and then goes up each column. For m ≥ 36 each residual link has round distance at most 4πN³√W from identity, including inputs failing the regularity test.
* [TreeMap](../KSVacuum/TreeMap.lean) differentiates the tree fixing and shows that the resulting map subtracts a periodic gradient and preserves the stiffness. In [Transverse](../KSVacuum/Transverse.lean), `treeMap_inverse` uses an actual orthogonal projection in a finite Hilbert space to recover the unique transverse field. The inverse has norm at most one. The forward map has squared norm at most 50N⁴.
* [AngularLog](../KSVacuum/AngularLog.lean) constructs shortest angular logarithms with uniqueness on the open ball of radius 2π. [TreeGauge](../KSVacuum/TreeGauge.lean) proves the based orbit criterion, residual simultaneous conjugation and the reverse chart on 5N‖A‖ < 2π.
* [WellExpansion](../KSVacuum/WellExpansion.lean) and [TreeChart](../KSVacuum/TreeChart.lean) prove the classical estimates for the actual transverse coordinate A = B₀⁻¹F. The remainder after subtracting half the stiffness from W is bounded by 6250 N⁹‖A‖³. If 37500 N⁹‖A‖ ≤ 1 then W ≥ ‖A‖²/4. If ‖A‖ ≥ s ≥ 0 then W ≥ s²/(32π²N⁸) for m ≥ 36. A choice of shortest log at the antipode suffices for the latter bound. No smoothness at that point is used.

The tree statements above address the classical potential. They leave the chart measure, kinetic-form comparison and localization of the two physical eigenvalues open.

## Global regularity and exceptional histories (§§2, 6.3 and 7)

* [RadialBound](../KSVacuum/RadialBound.lean) proves that the chosen denominator is 1-Lipschitz and the resulting quaternion normalization is 4-Lipschitz. [PinLipschitz](../KSVacuum/PinLipschitz.lean) propagates this through actual word products and averages. In the maximum link norm the pin has Lipschitz constant at most 16N² for m ≥ 36, and at most 512N⁶ for every m ≥ 2.
* [Laplacian](../KSVacuum/Laplacian.lean) proves the local double-commutator formula for a sum of second derivatives along curves. [LinkDirections](../KSVacuum/LinkDirections.lean) constructs all 6N² angular directions, proves their energy identity and obtains a sum of squared partial derivatives by duality. [PhysicalGradient](../KSVacuum/PhysicalGradient.lean) connects this calculation to the actual smooth P = P_N/x with κ = x.
* [CorrectedCurve](../KSVacuum/CorrectedCurve.lean) implements gauge corrections by time-dependent frames. In [FirstFailure](../KSVacuum/FirstFailure.lean), `physicalPin_failure_bound` charges a term C k⁴/x at the first failed input count k, with C = 128 exp(growth(m²) Σδ). The remaining term is C m P. These tests use chordal plaquette thresholds and the normalization criterion. The expectation of the penalty in [SpatialTilt](../KSVacuum/SpatialTilt.lean) is a sum of weighted event probabilities at just one time. The unpinned probability estimates and selection of thresholds for the terminal part still require proof.

## Sampled and continuous traces (§§4–6)

[HeatTrace](../KSVacuum/HeatTrace.lean) defines a countable ordered spectrum with a summable heat trace for each positive time. Multiplicity is retained and no gap is assumed. It proves both shifted-trace inequalities using infinite sums.

The following parts of the insertion argument are verified.

* [TracePower](../KSVacuum/TracePower.lean) and [LogConvex](../KSVacuum/LogConvex.lean) give a real-variable proof of log convexity of even trace powers along symmetric matrix paths with H′ = CH + HC. The proof diagonalizes at a single point and controls off-diagonal terms by a polynomial inequality.
* [InterlaceMatrix](../KSVacuum/InterlaceMatrix.lean) constructs the symmetric dilation of the two-sided exponential. [Commutator](../KSVacuum/Commutator.lean) computes the tangent at zero, including reversal of the real trace. The log convexity and tangent results hold for arbitrary real symmetric matrices of finite size, with nonzero insertion. [TraceLimit](../KSVacuum/TraceLimit.lean) transfers the inequality under convergence of the two sampled traces and the endpoint commutator trace. This latter convergence for the physical model remains an input.
* [Doubling](../KSVacuum/Doubling.lean) derives the factor 1/16 from the interlaced trace and its derivative and proves the geometric bootstrap under the condition Dⱼ ≤ 1. [Tilt](../KSVacuum/Tilt.lean) proves the strength comparison for integrable ring weights and the cost of an exceptional term under a tilted measure. [Refinement](../KSVacuum/Refinement.lean) gives explicit mesh-squared error bounds assuming the insertion steps, tilt comparison and convergence of the sampled traces to the continuous ones.
* [Matching](../KSVacuum/Matching.lean) proves the conditional result `Matched.gap`. A common scalar in the sampled comparisons at t and 2t cancels. With t ≤ T, a reference shifted trace at most 1.1 and combined log errors at most 3/20, the physical gap is at least log(2)/T. It suffices to control the upper error at the shorter time and the lower error at the longer one.

## Compact range and joining (§4)

[CompactRange](../KSVacuum/CompactRange.lean) proves `Bands.Costs.gap`. The positive lower bound depends on the fixed costs and x₀. Neither N nor the number of intermediate scales appears in the bound. Its hypotheses include the two initial trace comparisons, the probability of passing all tests, a coarsest-level band comparison and comparisons for individual transitions on matching parents. The reference laws must also be related to the physical kernels and the two eigenvectors.

* [Terminal](../KSVacuum/Terminal.lean) integrates a bounded density on events and proves a terminal mass bound using a lower bound on the mass of a ball. [CompactGap](../KSVacuum/CompactGap.lean) separates the scale determining C* from that required for failure probability ≤ 10⁻⁶/C*.
* [Disintegrate](../KSVacuum/Disintegrate.lean) disintegrates the target law on a standard Borel space. It proves that almost every source pair can be compared against target fields with identical band data. [BandStep](../KSVacuum/BandStep.lean) proves propagation of measure domination for independent sources, with subprobability kernels. [PinLabels](../KSVacuum/PinLabels.lean) proves the comparison after pushing forward dominated label densities. [Joining](../KSVacuum/Joining.lean) iterates over changing label and field spaces and bounds the two physical marginals. [ScaleLoss](../KSVacuum/ScaleLoss.lean) bounds the logarithmic losses for vᵣr³ ≤ V using q = 1/50.
* [Rectangles](../KSVacuum/Rectangles.lean) and [RowMass](../KSVacuum/RowMass.lean) convert domination on rectangles to an almost-everywhere lower bound using a countable dense family in measure. [KernelRows](../KSVacuum/KernelRows.lean) and [SlabMass](../KSVacuum/SlabMass.lean) prove the Hilbert–Schmidt estimate for real L² rows. [Balanced](../KSVacuum/Balanced.lean) and [CompactTransfer](../KSVacuum/CompactTransfer.lean) prove the balanced sign test and gap estimate using both cross terms.

## Cube estimates and two-band costs (§4.1)

* [Schur](../KSVacuum/Schur.lean) and [InverseDecay](../KSVacuum/InverseDecay.lean) prove stability under exponential conjugation and bounds for a solution at one coordinate. The assumptions are lower quadratic-form, weighted row and column bounds and a summability estimate on the weights.
* [WeightedCovariance](../KSVacuum/WeightedCovariance.lean) derives the weighted covariance estimate from the weak Neumann energy and covariance identities. Existence, regularity and the derivation of those identities on the box remain open. [TiltVariance](../KSVacuum/TiltVariance.lean) uses the second derivative of the log moment generating function to prove subgaussian tails. [CubeMass](../KSVacuum/CubeMass.lean) proves the multiplicative probability bound for all coordinates via actual conditional measures, given variance control for all tilts and localization of the means.
* [BoundaryMass](../KSVacuum/BoundaryMass.lean) controls endpoint densities and verifies the one-coordinate integration by parts. [MeanGradient](../KSVacuum/MeanGradient.lean) gives a bound on the gradient at the mean from a Taylor majorant and individual variances. It closes the continuity argument using the inverse estimate. Applying these to the particular cube requires the analytic derivative and boundary bounds.
* [TiltDerivative](../KSVacuum/TiltDerivative.lean) differentiates normalized expectations of bounded functions under a change in potential. [MarginalScore](../KSVacuum/MarginalScore.lean) proves the log marginal derivative formula and compares scores via covariance. [DensityRatio](../KSVacuum/DensityRatio.lean) proves the normalization step and r⁴ collar cost. [Collars](../KSVacuum/Collars.lean) bounds the sum of all collar widths and proves convergence to zero as the coarsest spacing decreases.

## Normal modes and Gaussian trace (§5.1)

These results use real-space estimates on the actual discrete transverse Hessian. The constants are loose, independent of N and sufficient for the trace argument.

* [OscillatorSpace](../KSVacuum/OscillatorSpace.lean) constructs the angular subspace perpendicular to the gradients, its curl, its two linear windings and the stiffness operator as a sum of adjoint squares. [NormalModes](../KSVacuum/NormalModes.lean) diagonalizes that operator. [ConstantModes](../KSVacuum/ConstantModes.lean), [FreeKernel](../KSVacuum/FreeKernel.lean) and [FreeModes](../KSVacuum/FreeModes.lean) exhibit the six constant directions isometrically, prove they are the whole free kernel and bound every remaining frequency below by 3.
* [WindowShift](../KSVacuum/WindowShift.lean), [RowRank](../KSVacuum/RowRank.lean) and [WindowRank](../KSVacuum/WindowRank.lean) prove a square-averaging estimate. Low modes retain a fixed fraction of their mass after averaging on windows of width 1 + floor(N/(4R)). The sum of the retained masses is bounded by Bessel’s inequality. [ModeCount](../KSVacuum/ModeCount.lean) proves at most 512R² modes at frequency ≤ R, for integers R ≥ 1. This avoids assuming a Fourier multiplicity formula.
* [HeatModes](../KSVacuum/HeatModes.lean) sums the shells. [Occupations](../KSVacuum/Occupations.lean) proves the countable oscillator product formula. [UniformOscillator](../KSVacuum/UniformOscillator.lean) bounds that product uniformly in N by a function tending to one. [BasisTrace](../KSVacuum/BasisTrace.lean), [PinRows](../KSVacuum/PinRows.lean) and [ZeroPoint](../KSVacuum/ZeroPoint.lean) give 0 ≤ E₀ − e_f ≤ 256 + 64m at the level of the frequency sums.
* [FockSector](../KSVacuum/FockSector.lean) compares an orthonormal family to a Hilbert basis of occupation states by Parseval and Bessel, allowing mixing within degenerate eigenspaces. [ReferenceSpectrum](../KSVacuum/ReferenceSpectrum.lean) obtains a gap at least 9/10 at strength one and a single time threshold for Q ≤ 1.1. It checks rounding to a multiple of 32. These sector statements assume an occupation basis with the specified energy support and a sector containing the vacuum.
* [GaussianConstant](../KSVacuum/GaussianConstant.lean) verifies the translated six-dimensional integral, including the factor 1/(t⁶α³). [RingJensen](../KSVacuum/RingJensen.lean) gives the one-insertion upper bound and [GaussianGradient](../KSVacuum/GaussianGradient.lean) controls the actual Fréchet gradient. [GaussianTrace](../KSVacuum/GaussianTrace.lean) assembles the sampled bounds and mesh-squared error under explicit ring hypotheses. The unprojected ring representation, its free marginal, the operator-to-ring identities and the identification of the physical oscillator with the number basis require further work.

## Open work

The remaining inputs include the regular-history estimates, identification of the relevant heat kernels, the local matching and filling estimates, trace matching, semiclassical localization and circuit construction.
