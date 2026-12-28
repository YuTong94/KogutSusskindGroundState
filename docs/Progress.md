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

## Open work

The regular-history, spectral and circuit statements of the draft are still unproved here. In particular no claim about a uniform quantum gap follows solely from the classical zero set.
