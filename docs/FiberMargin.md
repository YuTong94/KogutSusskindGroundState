# The stationary plaquette margin

[Mesh.Successor.interior](../KSVacuum/RectMarginConclusion.lean) proves the half-threshold estimate and both ball inclusions at the end of [§3 of the revised Proposition 3 argument](../paper/archive/2026-12-30/prop3/fiber.tex). The variables $k,z,\rho$ denote the single blocking ratio, child spacing and fixed threshold multiplier. Put $\eta=49/100$ and $\tau(z)=\rho z^\eta$.

Assume the parent plaquettes have round distance at most $\tau(kz)$ from identity. For every $|\sigma|\le 1$, the field reconstructed at the classical stationary point has round plaquette distances at most $\tau(z)/2$. With either that point or the corrected point as $u$, the [scalar integration domain](../KSVacuum/RectMarginTube.lean) satisfies

\[
 \overline B_\infty(u,b_k\tau(z))\ \subseteq\
 \mathcal D_{\rm reg}\ \subseteq\
 \overline B_\infty(0,C_k\tau(z))\ \subseteq\
 \overline B_\infty(0,R).
\]

Here $b_k$ is half the local ball slope, $C_k$ is the free angle bound and $R$ is the common convexity radius from the [Hessian comparison](FiberHessian.md). The scalar coordinates use a separate real label for each free link and colour.

## Hypotheses and order of choices

* [Successor](../KSVacuum/RectMarginSuccessor.lean) specifies the two rectangular spatial grids and the accumulated pitch before and after the step. It requires the actual translated segments on both axes, a uniform clock, two periodic response families with common microscopic periods, the [coupling of draws](../KSVacuum/EllipticCascade.lean) on each axis, and [stencils on a common square](../KSVacuum/EllipticPeriodicFormStencil.lean). The two spatial periods may differ.
* The cover responses must satisfy the complete grid and [cell estimates](../KSVacuum/EllipticCoverEnergyFlowUniform.lean) for an allowed aspect and decay rate. The nonquadratic tensors must obey the marked bounds, and the higher classical tensors must be invariant under simultaneous colour rotations. There is no assumption about which minimizer realizes a given circulation.
* [Linearized.price_ready](../KSVacuum/RectBlockEstimate.lean) gives the ratio condition for all sufficiently large $k$. The price depends only on the common aspect and decay bounds and the fixed angle chart. The threshold condition is $E(1+\log k)k^{\eta-2}\le 1/(6\pi)$.
* For fixed parameters and positive influence rate, [spacing_ready](../KSVacuum/RectMarginThreshold.lean) gives all the remaining smallness conditions for sufficiently small positive $z$. The parent periods must admit the indicated local window. Its depth is the maximum of the fixed gauge comparison radius and a logarithmic cutoff plus ten.

## Why the differential has the required size

1. [Differentiation of the word](../KSVacuum/RectBlockDifferential.lean) includes the two outgoing connectors. [The stationary tangent](../KSVacuum/RectLiftTangent.lean) reads back to the prescribed infinitesimal parent field. [Minimality](../KSVacuum/RectLiftMinimum.lean) follows by exponentiating each competing skew field, comparing with the stationary point for its own nonlinear readout and passing to the quadratic limit. This proves the comparison against all skew fields obeying the linear constraint.
2. [Periodized pulse sums](../KSVacuum/EllipticCoverEnergyFlowSeriesColumns.lean) give the finite minimizing field. [Passage through the local integral](../KSVacuum/EllipticCoverEnergyFlowSeriesAssignment.lean) identifies the cover quadratic form on periodic inputs with the assigned finite cell. [Summing over the rectangular torus](../KSVacuum/RectBlockEnergy.lean) gives the minimum energy summed over three colours.
3. [The connector correction](../KSVacuum/RectBlockGauge.lean) is a gradient. The block map takes a fine gradient to the gradient of the potential sampled at the anchors. [Real projection contracts the energy](../KSVacuum/EllipticPeriodicFormAmount.lean). A coarse gradient can therefore be removed by a skew potential extended to the fine cells. [Each channel](../KSVacuum/RectBlockIndependent.lean) minimizes over complex data modulo periodic gradients. [The explicit readout](../KSVacuum/RectBlockRealization.lean) keeps spatial links at the retained planes and averages the temporal density.
4. [The two minima](../KSVacuum/EllipticPeriodicFormTwoLevels.lean) agree up to the exact time rescaling $1/k$. The lower inequality follows by compression. For the upper inequality the interpolating history is invariant under translations through either original period, so it [descends to the rectangle](../KSVacuum/EllipticPeriodicFormSubdivision.lean). Equality gives [all intermediate readouts](../KSVacuum/EllipticPeriodicFormCoincidence.lean).
5. The [shifted weighted rows](../KSVacuum/EllipticPeriodicFormShifted.lean) apply at any time plane. [Their center](../KSVacuum/EllipticPeriodicFormStencilSite.lean) is the parent of the observed site. The [tree filling bound](../KSVacuum/RectBlockGrowth.lean) fits inside the exponential weight. [The resulting circulation estimate](../KSVacuum/RectBlockEstimate.lean) is uniform in the ratio, both periods and the number of time slices.

## Returning to the nonlinear domain

For parent chordal curvature at most $\delta$ and cutoff depth $S$, [stationary_margin](../KSVacuum/RectLiftEstimate.lean) bounds the child chord by

\[
 E\frac{1+\log k}{k^2}\delta + C\big((S+10)\delta\big)^2 + C' e^{-\mu S}.
\]

The [tree cutoff](../KSVacuum/RectLiftAngles.lean) uses the linear growth bound on the retained angles. The [second derivative estimate](../KSVacuum/RectLiftFace.lean) bounds the Taylor remainder in the maximum norm. [The logarithmic cutoff](../KSVacuum/RectMarginDepth.lean) makes the exponential factor at most $z^5$. [The exact chord relation](../KSVacuum/RectMarginRound.lean) uses $2\sin(\delta/4)$ for a round radius $\delta$ on the radius-two sphere. [The corrected displacement](../KSVacuum/RectMarginDrift.lean) costs $O(|z|)$, leaving half the inner radius for the corrected ball.

## The first and subsequent steps

[Mesh.first_step](../KSVacuum/RectMarginStep.lean) constructs the two grids starting from the identity stencil and the two irregular partitions. [Mesh.later_step](../KSVacuum/RectMarginStep.lean) starts from the two original words at an arbitrary accumulated positive factor. It uses the [translated periods and coupled weights](../KSVacuum/RectMarginLater.lean) for exact subsequent blocks. Both constructions use a uniform time partition and the specified origins, aspect and rate bounds.

[StepData.responses and StepData.assignment](../KSVacuum/RectMarginRates.lean) supply the minimizing responses and the same cell bounds at every supported step. [Mesh.uniform_margin](../KSVacuum/RectMarginUniform.lean) puts the spacing choice outside all the counts, meshes, allowed grids, tensors and parent fields. The constraints on the window size, ratio and tensor bounds remain explicit. The conclusion supplies the nested domains used for the [variance expansion](VarianceExpansion.md). The [bounds on the generated tensors](CoverRecursion.md) enter the iteration in §7 of [the paper](../paper/UniformGap.pdf).
