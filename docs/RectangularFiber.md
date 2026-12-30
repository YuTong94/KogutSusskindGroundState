# Rectangular fibers

The starting point is [the geometry and change of variables in the Proposition 3 audit](../paper/archive/2026-12-30/prop3/fiber.tex). [Mesh.regular_pushforward](../KSVacuum/RectFiberRegularIntegral.lean) integrates over all children below a positive pitch-dependent curvature threshold. It uses the exact blocked parent field, the normalized Jacobian and the subset of the free cube that reconstructs regular children.

All geometric declarations are in `KSVacuum.Haar.Forest.Rect`. A `Mesh k N M T n m l` has fine periods `N,M,T` and coarse periods `n,m,l`. Its minimum pitch is `k`, called $l$ in the manuscript. The three axes allow independent periodic knot words with gaps $k$ or $k+1$, even positive parent periods and $k ≥ 100$. [slab](../KSVacuum/RectForestGrid.lean) specializes to the floor knots of the first spatial grid and a uniform temporal pitch. [physical_separation](../KSVacuum/RectForestBonds.lean) uses the bond labels of the physical ring measure.

## Haar coordinates and paths

* [Mesh.advance and Mesh.avoids](../KSVacuum/RectForestBlack.lean) verify the forest rule. White cells reduce nonzero offsets in order. In black cells the path first advances to the next white cell. The [height](../KSVacuum/RectForestRule.lean) bounds the number of steps by $3k+1$. Each anchor has identity gauge.
* [Routing.joint](../KSVacuum/ForestHaar.lean) gives the product measure for an oriented rooted forest. The existing cube formalization now uses this common argument. [Mesh.separate_haar](../KSVacuum/RectForestDisintegration.lean) separates the internal gauges, outward oriented reserved links and unreserved free links. Their counts are $V-v$, $3v$ and $2(V-v)$, where $V=NMT$ and $v=nml$. Thus there are $6(V-v)$ real free coordinates. [Mesh.local_count](../KSVacuum/RectForestLabels.lean) bounds the unreserved labels rooted in a given parent cell by $3(k+1)^3$.
* [Mesh.word_factor](../KSVacuum/RectWordFactor.lean) is a group identity. A displacement parallel to the link cancels by [path composition](../KSVacuum/RectWordDetour.lean). For a transverse displacement, the central segment misses the anchor set. The far connector misses black anchors, and the initial connector contributes precisely its first link. [Mesh.word_separate](../KSVacuum/RectWordCoordinates.lean) expresses the result as a single reserved link times a word depending only on the residual coordinates.
* [Mesh.block_measurable](../KSVacuum/RectWordBlock.lean) uses independent differences of uniform draws, the normalized quaternion average and the straight path at zero. [Mesh.out_back and Mesh.block_gauge](../KSVacuum/RectWordEquivariance.lean) hold for both branches.

## Solving for the six reserved links

The local unknowns $Y$ are three colors by six links, using the half-angle exponential from [HaarCoordinates](../KSVacuum/HaarCoordinates.lean). For output $j$ and draw $z$, let $i(j,z)$ be the slot selected by the first-link theorem. The [coefficient](../KSVacuum/RectFiberCoordinates.lean) is the reference reserved link at that slot, multiplied by the remaining word and the inverse desired output. The equation uses

$$
q_j(C,Y)=\operatorname{avg}_z\left[\exp(\operatorname{embed}(Y_{i(j,z)}))\,C_{jz}\right].
$$

[Mesh.assemble_mean and Mesh.assemble_iff](../KSVacuum/RectFiberOutput.lean) relate this equation to the exact output on the original finite torus. The [logarithm of the normalized mean](../KSVacuum/RectStarChart.lean) is analytic near one. Its derivative recovers each half-angle tangent vector. [chosen_response](../KSVacuum/RectWordResponse.lean) identifies the average of the selected slot with the manuscript’s six-link matrix. The existing [StarOperator](../KSVacuum/StarOperator.lean) now allows any signed spatial length of magnitude at least the pitch.

[StarBlock.flat_determinant](../KSVacuum/RectStarJacobian.lean) gives the absolute determinant $k^{-24}$ for the nonlinear equation at flat data. [StarBlock.implicit_branch](../KSVacuum/RectStarInverse.lean) applies the analytic inverse function theorem to $(C,Y)↦(C,F(C,Y))$. This gives the local branch and its uniqueness directly. [StarBlock.patch_exists](../KSVacuum/RectStarPatch.lean) gives a common pair of positive radii for each pitch, independent of the periods. If every coefficient is within the free radius of one, the solution is inside half the reserved radius. Throughout the two balls the mean norms exceed $1/2$, the moving determinants are between $k^{-24}/2$ and $2k^{-24}$, and their log absolute values are analytic.

[Mesh.block_reconstruct and Mesh.branch_unique](../KSVacuum/RectFiberBranch.lean) give exact reconstruction and uniqueness within these radii for all stars simultaneously. [Mesh.variation_det](../KSVacuum/RectFiberDerivative.lean) recenters the input at the actual reserved links and differentiates the output in its own translated chart. The derivative is block diagonal at fixed residual data.

## The measure statement

[ArrayChart.area](../KSVacuum/ArrayChartGlobal.lean) proves the change of variables for a finite product of unit quaternions on an injective regular measurable set. It uses right-translated exponential charts, the [identity between the fixed and moving determinants](../KSVacuum/ArrayChartIdentity.lean), Euclidean change of variables and a countable disjoint cover. The translated coordinate densities cancel. [Mesh.haar_derivative](../KSVacuum/RectFiberConjugate.lean) puts the star derivative in this convention.

Fix residual data $R$ and a continuous selection $A(B)$ of reference reserved links on a measurable set $S$ of parent fields. Assume `Nearby` on $S$, the uniform bound on the coefficients above. Write $X(B)$ for the reconstructed reserved links. [Mesh.reserved_substitution](../KSVacuum/RectFiberSubstitution.lean) proves for every nonnegative extended-real function $f$

$$
\int_{X(S)} f(X)\,dX =
\int_S \left(\prod_s |\det D_s|^{-1}\right) f(X(B))\,dB.
$$

Both measures are product probability Haar. No derivatives of $A$ enter the formula. Uniqueness is only asserted on the small branch.

## Full branch integral

[Mesh.insert_integral](../KSVacuum/RectFiberJoint.lean) integrates the preceding identity over the unreserved links. [ArrayChart.free_substitution](../KSVacuum/ArrayChartExpansion.lean) then translates those links relative to a measurable parent-dependent reference $Z(B)$. The two transformations act in this order, as in the revised manuscript. [Mesh.fiber_integral](../KSVacuum/RectFiberIntegral.lean) restores the independent internal gauges. For any measurable set $D$ of pairs $(B,y)$ inside the free chart satisfying the coefficient bound, it gives

$$
\int_{\mathrm{branch}(D)} f(U)\,dU =
\int dH\int dB\int_{D_B} J(B,y) f(\Phi(H,B,y))\,dy .
$$

Here $A$ is continuous, $Z$ is measurable, and $f$ is measurable and nonnegative. The internal and parent measures are normalized Haar and the free measure is Lebesgue. [Mesh.inverse_fiber and Mesh.fiber_inverse](../KSVacuum/RectFiberReadback.lean) verify recovery in both directions using the exact block and the logarithm of the free residuals. [Mesh.volume_positive and Mesh.volume_log](../KSVacuum/RectFiberPositive.lean) give the positive density and its log as a sum. Its real value is the reserved product above times $\prod_e \mathrm{haarJac}(d,y_e)$ from the [proved exponential chart law](../KSVacuum/HaarLinkChart.lean).

## The normalized density

[ExponentialDensity.formula](../KSVacuum/ExponentialDensityNormalized.lean) gives the exact density relative to coordinate Lebesgue measure. In the manuscript's half-angle convention, the complete density in [Mesh.full_integral](../KSVacuum/RectFiberFormula.lean) is

$$
J_B(y)=\prod_s|\det D_s|^{-1}
\prod_e\frac{1}{16\pi^2}\operatorname{sinc}^2(\|y_e\|_2/2).
$$

Here $\operatorname{sinc}(t)=\sin(t)/t$ away from zero and $\operatorname{sinc}(0)=1$. The norm in this formula is Euclidean. The open scalar cube for the chart uses the maximum norm on each triple.

* [The radial calculation](../KSVacuum/ExponentialDensityDeterminant.lean) evaluates the determinant in translated Lie algebra coordinates. It separates the radial eigenvalue from the two angular directions.
* [The exact Hopf sampling law](../KSVacuum/ExponentialDensityCube.lean) calibrates the density against probability Haar. [Uniqueness at the midpoint](../KSVacuum/ExponentialDensityMidpoint.lean), [a local inverse](../KSVacuum/ExponentialDensitySheet.lean) and [equality of the two local measures](../KSVacuum/ExponentialDensityMass.lean) fix the scale by the determinant $16\pi^2$ of the transition. The normalization uses no quadrature approximation.

## Curvature thresholds and coverage

Curvature is the chordal quaternion distance between the two ways round a positive unit face, maximized over the lattice. This is also the distance of the plaquette product from the identity. [Mesh.reference](../KSVacuum/RectFillReference.lean) places identity in the interior of each half-open cell and the parent link at a crossing. Its curvature is bounded by the parent's, and [all straight transports](../KSVacuum/RectFillStraight.lean) give the prescribed parent links, including the negative directions.

The [signed rectangle estimate](../KSVacuum/RectFillArea.lean) counts the displaced plaquettes. [Mesh.coeff_bound](../KSVacuum/RectFiberControl.lean) gives the explicit sufficient bound

$$
\|C_s-1\|_\infty \leq 3(5k+1)d + 2k(k+1)\delta
$$

for parent curvature at most $\delta$ and all free triples in the cube of radius $d$. The proof compares the actual words directly to the target and uses the exact factorization in forest coordinates. This avoids choosing any global trivialization of a possibly winding parent.

[Window](../KSVacuum/RectFiberWindow.lean) chooses strictly positive radii depending only on the pitch and the six-link inverse. The [child radius](../KSVacuum/RectFiberCoverageRadius.lean) also controls the curvature of the output using [Mesh.block_curvature](../KSVacuum/RectFillBlock.lean), with factor $17(k+1)^2$. Two coverage results are available in [RectFiberCoverage](../KSVacuum/RectFiberCoverage.lean).

* **Mesh.preimage** takes a child within the logarithm and chart tolerances whose output satisfies the parent curvature bound.
* **Mesh.covered** needs only the smaller child curvature bound. **Mesh.all_regular** gives the inverse and exact reconstruction of the original child, including its gauges.

The proof compares each child link to its blocked reference after the [coordinate frame change](../KSVacuum/RectFillCompare.lean). The bound in that frame is $8(k+1)^2\delta_f$. [Forest gauge stability](../KSVacuum/ForestStability.lean) costs at most twice the depth plus one. [The free and reserved logs](../KSVacuum/RectFiberDeviation.lean) are therefore $O_k(\delta_f)$. Local uniqueness identifies the solution.

[Mesh.sheet_integral](../KSVacuum/RectFiberDisintegration.lean) specializes the earlier change of variables to the entire regular parent set times the cube. [Mesh.pushforward](../KSVacuum/RectFiberPushforward.lean) and [Mesh.regular_pushforward](../KSVacuum/RectFiberRegularIntegral.lean) integrate any finite nonnegative measurable parent observable against an invariant nonnegative child weight, using the full cube and the regular-child slice respectively. Internal Haar gauges integrate to one. The results use positive thresholds at fixed pitch. Relating these thresholds to all the scales and cutoffs of the multistep integration is a further task.

## Finite range and differentiability

[Mesh.compress](../KSVacuum/RectLocalProjection.lean) projects a maximum-coordinate radius $kt$ to radius $t$, using integer lifts across periodic seams. [Mesh.fields_local](../KSVacuum/RectFiberRange.lean) gives radii nine in the parent links and five in the free variables, measured from the parent cell containing the child edge origin. Each [star factor](../KSVacuum/RectFiberStarRange.lean) needs only eight and four, respectively. [Mesh.fields_family](../KSVacuum/RectFamilyInverse.lean) proves analytic dependence along jointly analytic families of the parent field and free coordinates. [Mesh.log_density_family](../KSVacuum/RectFamilyDensity.lean) proves smoothness of the full log density at admitted points.

[TreeChart.path](../KSVacuum/RectTreePath.lean) bounds the cutoff logarithm of a lifted tree loop by $2K r\delta$ using only plaquettes in the box of radius $r$ about its root. Here $K$ controls the smooth cutoff on the unit sphere. Lean verifies [vanishing on tree edges](../KSVacuum/RectTreeLoop.lean), [adjoint covariance](../KSVacuum/RectTreeSmooth.lean), and [dependence after reconstruction](../KSVacuum/RectTreeRestriction.lean) within radii $\lfloor r/k\rfloor+10$ and $\lfloor r/k\rfloor+6$.

## The flat lower bound

[Mesh.free_squares](../KSVacuum/RectFiberCoercive.lean) proves a nonlinear estimate on the whole admitted cube. It bounds the squared free-coordinate norms by a pitch-dependent multiple of the sum of squared child plaquette errors. A global curvature maximum would cost an extra factor of the volume. Instead [a periodic fold](../KSVacuum/RectFoldPoint.lean) keeps each relevant neighborhood fixed. Outside, each link maps to a step of length zero or one in either orientation. Thus each new face is trivial or controlled by an original face. [Local control](../KSVacuum/RectFoldLocal.lean) and [translated window sums](../KSVacuum/RectFoldSum.lean) give a bound independent of the periods.

[Linearized.coercivity](../KSVacuum/RectFlatVariation.lean) applies the quadratic limit to the analytic curve $\Phi_1(tY)$. [Linearized.flat_gap](../KSVacuum/RectFlatGap.lean) applies the earlier trace theorem for the rectangular assigned matrices, with the actual colour and time conventions. It gives a positive multiple of $\sum_{e,i}Y_{e,i}^2$ bounded by the sum of the assigned quadratic forms on the variation. The constant uses the trace scale and the blocking pitch.

On the full cover [TreeChart.chi_deriv](../KSVacuum/RectTreeLinear.lean) identifies the derivative as an additive circulation. [TreeChart.unchanged](../KSVacuum/RectTreeGrowth.lean) uses the linear growth of the tree potential and [cancellation in both arguments](../KSVacuum/EllipticCoverEnergyFlowInvariance.lean). [TreeChart.free_limit](../KSVacuum/RectTreeAction.lean) takes the quadratic limit of the nonlinear tree contribution, summing all lifted entries at each fundamental-domain root. The proof uses [dominated convergence](../KSVacuum/RectTreeQuadratic.lean) for the infinite matrix sums.

## From the flat bound to the corrected action

The [fiber Hessian proof map](FiberHessian.md) connects the cover trace and periodic readback to the full classical Hessian, the marked derivative sums, and both stationary charts at small-curvature parents on sufficiently large tori. It also describes [the parent derivatives](FiberHessian.md#dependence-on-the-parent) and the effect of distant changes. See [the stationary margin](FiberMargin.md) for its dependence on the ratio and §§6–7 of [the paper](../paper/UniformGap.pdf) for integration and iteration.
