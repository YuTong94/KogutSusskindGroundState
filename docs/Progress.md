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

## Open work

The regular-history, spectral and circuit statements of the draft are still unproved here. In particular no claim about a uniform quantum gap follows solely from the classical zero set.
