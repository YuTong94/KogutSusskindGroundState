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

The finite torus is represented by periodic fields on the integer cover. The magnetic sum uses exactly N² representatives. The proof of the zero set first constructs a frame on the cover and then proves its periodicity from the two root windings. It does not give a quantitative estimate near the minimum.

## Lemma 2

The three main entry points are [lemma_two_linear](../KSVacuum/LemmaTwo.lean), [pinN_cubic](../KSVacuum/Cubic.lean) and [lemma_two_gradient](../KSVacuum/LemmaTwo.lean). These statements quantify over the actual reduction plan and every admissible radial profile. The quaternion lift uses the half-angle convention of the draft.

* [Smoothing](../KSVacuum/Smoothing.lean) and [Regularity](../KSVacuum/Regularity.lean) give one explicit piecewise-polynomial smoothing on [9/20, 11/20] and prove C⁴ regularity of the full finite-array pin. The denominator is at least both 1/2 and the input radius.
* [Derivative](../KSVacuum/Derivative.lean) differentiates the nonlinear products for skew quaternion inputs. [Linear](../KSVacuum/Linear.lean) constructs B as a real linear map, proves cancellation on periodic gradients and gives exact response on constant fields. [Rows](../KSVacuum/Rows.lean) proves that the longitudinal offset drops out, including the unequal stage. [Packing](../KSVacuum/Packing.lean) and [LinearBound](../KSVacuum/LinearBound.lean) prove the squared operator bound 32m per direction.
* [QuaternionError](../KSVacuum/QuaternionError.lean) and [Cubic](../KSVacuum/Cubic.lean) bound the remainder after subtracting half the sum of the two squared linearized periods by 6144 N¹⁵ ε³ whenever each input angle has norm at most ε. The same estimate holds with the total Euclidean norm as ε.
* [Curvature](../KSVacuum/Curvature.lean) and [RegularBlock](../KSVacuum/RegularBlock.lean) bound detours by filling rectangles, prove that regular inputs activate exact normalization and control the resulting coarse curvature.
* [Velocity](../KSVacuum/Velocity.lean), [ConnectorError](../KSVacuum/ConnectorError.lean) and [Moving](../KSVacuum/Moving.lean) track differentiable curves with arbitrary infinitesimal gauge corrections. [SiteSums](../KSVacuum/SiteSums.lean) and [StepEnergy](../KSVacuum/StepEnergy.lean) sum the resulting bounds with leading constant one in a uniform step.
* [Multiscale](../KSVacuum/Multiscale.lean), [Gradient](../KSVacuum/Gradient.lean) and [LemmaTwo](../KSVacuum/LemmaTwo.lean) iterate the bounds. If the round distances on the exact inputs are at most δⱼ with 4m⁴δⱼ ≤ 1/4, the squared gradient is at most 128m exp((8+16m⁴) 4m⁴ Σδⱼ) P. The squared gradient is defined by duality as the supremum of squared derivatives over periodic angular directions of energy at most one. The inequalities in `pinN_gradient` also apply individually to directions of arbitrary norm.

## Open work

The regular-history, spectral and circuit statements of the draft are still unproved here. In particular no claim about a uniform quantum gap follows solely from the classical zero set.
