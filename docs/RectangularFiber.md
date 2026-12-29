# Rectangular fibers

The starting point is [the geometry and change of variables in the Proposition 3 audit](../paper/prop3/fiber.tex). The main result so far is [Mesh.fiber_integral](../KSVacuum/RectFiberIntegral.lean). It disintegrates the original product Haar measure on the regular inverse branch described below into internal gauge, parent and free coordinates.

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

## Outstanding steps

The coefficient hypothesis must still follow from a local curvature hypothesis in suitable tree frames. Coverage of regular preimages requires comparing the reconstructed references with arbitrary regular children. The explicit sine formula for the normalized exponential volume element remains to be identified with the verified chart density. The uniform convexity, stationary margin and subsequent estimates in the audit remain open.
