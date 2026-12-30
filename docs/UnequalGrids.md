# A direct construction of the lifting maps

[UniformLift.lean](../KSVacuum/UniformLift.lean) proves the linear right-inverse conclusion of Appendix B by a discrete argument. The lift also commutes with gradients. No estimate here depends on the number of levels, the size of the torus or the arrangement of the two first lengths.

## Conventions

Write K = bn with n ≥ 100 and b ≥ 1. Lengths on the fine cover in the code are integers. A fine step has physical length 1/K. The successive knots p have gaps n or n+1, the retained knots are tⱼ = p(bj), and there are m retained sites in a fine period N. Here m denotes the **number of output sites**. The paper uses m for a pitch. In the manuscript application b is a power of that pitch.

At node j draw A and B independently from the two nominal tents of radii b and n. The fine position is p(bj+A)+B. Each tent is exactly the difference of two uniform digits. [JoinedAverage](../KSVacuum/JoinedAverage.lean) combines the digits into a single difference S of digits of length K. The discrepancy of the sampled position from tⱼ+S is at most K/100. The same draw is used at j and j+1 for a spatial segment. The segment is half open, with a multiplier 1/K. [CompositeWeights](../KSVacuum/CompositeWeights.lean) verifies the φ and hψ formulas by testing on a point mass.

## A transition supported inside a cell

Let H(d) be the probability that a difference of two uniform digits of length ⌊K/20⌋ is strictly less than d−⌊K/2⌋. On a cell starting at tⱼ take d=x−tⱼ and put

* A₀u(x) = uⱼ + H(d)(uⱼ₊₁−uⱼ),
* A₁w(x) = K(H(d+1)−H(d))wⱼ.

These are preliminary extensions on the cover. H is zero through 0.43 K and one from 0.56 K. The scaled first difference is bounded by 25 and the scaled second difference by 625. This gives control across the endpoints of each cell too. The two extensions commute with the gradients including the factor K on the fine side.

Let αⱼ and βⱼ be the average coefficients on the right and left neighbors in the nodal readback of A₀. A nonzero coefficient requires S > 0.4 K or −S > 0.4 K, respectively. [DrawTail](../KSVacuum/DrawTail.lean) counts the tail by an injection. Both coefficients lie in [0,1/5].

Nodal readback gives the three coefficients βⱼ, 1−αⱼ−βⱼ, αⱼ. For the longitudinal case, take a primitive on the cover, commute the gradient and telescope the segment. The coefficients become βⱼ, 1−αⱼ−βⱼ₊₁, αⱼ₊₁. Taking the primitive before passage to the cycle allows arbitrary mean.

Both cyclic operators have diagonal ≥ 3/5 and two other coefficients ≤ 1/5, even if neighbors coincide modulo the period. [StencilBound](../KSVacuum/StencilBound.lean) proves an inverse norm bound of 5 by a quadratic estimate. Apply the appropriate inverse **before** the preliminary extension. Readback now gives the input exactly. Commutation follows by injectivity on the edge side.

## Two axes and time

For each axis the sum of squared values plus squared scaled differences is at most 40,000,000 K times the sum of squared input values. Tensoring gives a squared bound of 40,000,000² in the fine norm with measure K⁻² times counting measure. Only first spatial derivatives enter this result. [ComplexLift](../KSVacuum/ComplexLift.lean) and [SpatialChannels](../KSVacuum/SpatialChannels.lean) treat real and imaginary parts, both spatial orientations and the temporal average. The maps are independent of the time symbol D.

Theorems `Uneven.arbitrary` and `Uneven.manuscript` exhibit R₀ and R satisfying MR₀ = I, LR = I, Lg = GM, and RG = gR₀, with the Sobolev bounds above. The first theorem allows independent patterns, and the second takes the project's concrete `Grid`. This construction supplies feasible fields. Energy minimization and spatial decay of minimizing fields are separate questions.

## The linear constrained minimum

[UnevenSaddle](../KSVacuum/UnevenSaddle.lean) proves the finite periodic inverse theorem and characterizes the minimum. Its hypotheses on the grid are the same as above. The aspect c ranges over any closed positive interval [c₀,c₁] and the temporal angle τ is arbitrary. The constants are intentionally large. All estimates use one color and periodic forward differences.

### Interpolation estimates

A fixed pair of subtracted digits in the two tents leaves a disjoint packing of positions as the remaining digits and output index vary. This gives an ℓ² contraction for the scalar readout on each axis with the fine weight 1/K. For the edge readout the segments of a fixed draw partition the cycle. Cauchy–Schwarz and the length bound give squared norm at most 3. The two-axis map consequently has norm at most 3 on fields.

Use the paper's piecewise linear nodal interpolation and the longitudinal density K divided by the actual interval length. These commute with gradients. Call their composition with readout S. For a shifted segment normalized by the unshifted width the relative error on a constant is at most 1/100. Bound the variation on the segment and at the observed point by telescoping over three adjacent intervals. Counting those windows, including repeated cells on small periods, proves the squared error estimate

    ‖S U − U‖² ≤ 7,000 ‖∇space U‖² + ‖U‖² / 100.

For the scalar channel this implies a Poincaré estimate with squared constant 7,100 on ker M. For a general field the squared operator norm of S is at most 144.

### Exact frequency calculation

[SlabFactor](../KSVacuum/SlabFactor.lean) defines A using the finite Fourier transform on the actual N by N torus. It realizes the energy in the curl representation of Appendix B as ‖A Y‖². The three Fourier outputs are the two components of (D X − q b) / √c and the spatial curl multiplied by √F. D is exp(iτ)−1 and q uses the scaled forward phases. For p = |q| the coefficient has F(0) = c(2 + cos τ)/3. The proof gives

    c / (3 + (c p)²) ≤ F(p,τ) ≤ c.

For the lower endpoint of the cosine, put x = cp/2. The relevant cancellation reduces to x² sinh x ≤ (3 + x²)(x cosh x − sinh x), proved by differentiation on the positive half-line. The bound holds also at p = 0 by the specified value. We use these inequalities for real frequencies.

Orthogonally split Y = T + g v by the three-component Fourier symbol. The zero symbol is left entirely in T. Split T = U + V at p² = 1. The Lagrange identity and the bounds on F control ‖∇space U‖² + ‖V‖² by twice (3/c + c) times the energy. When LY = 0, ST is a gradient. Orthogonality and the interpolation estimate then bound ‖T‖² by 30,000 (3/c + c) times the energy. Finally w = v − R₀ Mv satisfies Mw = 0 and Y − g w = T − R L T. This proves a uniform bound on distance to the admissible gradients.

### Choice of gauge and scope

We use the **actual M** in the last row of the saddle system in place of the auxiliary continuous-tent approximation used in Appendix B. Thus the projection in [ProjectedCoercivity](../KSVacuum/ProjectedCoercivity.lean) is onto the range of M*. The constraint and the minimized energy are unchanged. For an arbitrary scalar multiplier f put d = g*Y − M*f. Testing against w removes the f term. Testing against R₀ f controls f by the field and d. This argument uses the derivative bound on the constructed lift and needs no derivative bound on M*.

The Euclidean coordinates for the fine field and fine scalar are their values divided by K. The gauge, field and constraint rows in [SaddleOperator](../KSVacuum/SaddleOperator.lean) take the form

    A* A Y + g d + L* λ = x
                      LY = b
                    −M d = z.

The W norm implemented in [SlabParameters](../KSVacuum/SlabParameters.lean) is the sum of the three norms of Y, A Y and g*Y. It agrees with the square-root-of-sum-of-squares convention up to √3. The forcing bound is tested against every field in this norm. The estimate is uniform with B = 3/c₀ + c₁. It gives injectivity, hence bijectivity in the finite-dimensional system.

At x = z = 0, testing against g d proves d = 0. [SaddleMinimum](../KSVacuum/SaddleMinimum.lean) proves the exact energy excess identity for every feasible competitor. Equality holds precisely up to gradients of ker M. The linear minimizer vanishes in energy on coarse gradients.

The periodic theorem uses the stated slab symbol as the energy definition. It does not derive the oscillator boundary action from a continuum time integral. The spatial estimates below use finite tori directly. In particular they do not require any bound on the first spatial derivatives of the actual M*.

## Temporal decay

[TemporalDecay](../KSVacuum/TemporalDecay.lean) works on every positive period and allows an arbitrary offset in the sampled angles. The statement uses cyclic distance to the forcing time and the maximum of the three Euclidean component norms. The compact aspect interval fixes a number ρ strictly between zero and one. At distance d, the inverse coefficient applied to a fixed forcing is bounded by a constant times ρᵈ times the norm of that forcing.

The proof changes the inner product using a fixed positive matrix Q built at angle zero. In this inner product T = Q⁻¹ J is self-adjoint, where J is the saddle matrix. Both T and its inverse are uniformly bounded. A small fixed step applied to T² contracts the error. The exact first-harmonic dependence of J on time makes the nth iterate a trigonometric polynomial of degree at most 2n. The discrete Fourier sum of that polynomial vanishes when the cyclic distance is greater than 2n. The approximation error gives the claimed bound without passing to an infinite cover.

[TemporalDiagonal](../KSVacuum/TemporalDiagonal.lean) uses the same polynomials to compare the time-diagonal block for any two periods and offsets. A polynomial of degree below both periods has exactly the same sampled mean. The remaining error is exponentially small in the shorter period. This comparison concerns the linear inverse, with the spatial torus and pattern held fixed.

## Space and time together

[SlabRows](../KSVacuum/SlabRows.lean) gives `local_patterns` for independent periodic patterns and `local_manuscript` for the grid of the paper. Write B = 3/c₀ + c₁ for a compact aspect interval [c₀,c₁] with c₀ > 0. The length parameters, pattern, number of coarse sites, time period T and frequency offset are arbitrary within these hypotheses. The proof produces γ = jointExponent(B)/2 > 0 and C = rowConstant(B), depending only on B.

Let i and j be oriented coarse links. Use the maximum of the two cyclic spatial distances between their sites, plus the cyclic time distance of d from zero, for D(i,j,d). Write Eᵈⱼᵢ for the d-th finite Fourier coefficient of the complex polarized form of the constrained minimum. Then

* ∑_{d,i} exp(γD(i,j,d)) |Eᵈⱼᵢ| ≤ C for each j, and the corresponding column sum has the same bound.
* Let S consist of any fine links whose sites lie within KR microscopic steps of the actual knot for output site x, in the maximum metric. For the minimizing response Yᵈᵢ to a unit input i, the sum of exp(γD(i,x,d)) ‖Yᵈᵢ‖₂,S over d and i is at most C exp(spatialExponent(B) R). The fine entries in this norm already include the factor 1/K. The exact convention is in [SlabWindow](../KSVacuum/SlabWindow.lean).

The sign in the first result follows by testing the first saddle equation against the other minimizer. The penalty vanishes. Feasibility then identifies the form with the negative of the corresponding multiplier entry, as proved in [SlabEffective](../KSVacuum/SlabEffective.lean).

### Spatial estimate

For the stiffness F(c,p,t), with t the cosine of the time frequency, [SlabMasses](../KSVacuum/SlabMasses.lean) proves

```text
F(c,p,t) = ∑_{n≥0} (4/c) (1 + (−1)ⁿ t) / (p² + ((n+1)π/c)²).
```

[SlabCotangent](../KSVacuum/SlabCotangent.lean) evaluates the partial fractions of cotangent on the imaginary axis. [SlabSeries](../KSVacuum/SlabSeries.lean) separates even and odd frequencies and uses the Basel sum for p = 0. In particular each weight is nonnegative and every mass is at least π/c.

For a positive exponential weight w, conjugate the spatial gradient by w and by 1/w. Suppose both changes in operator norm are at most ε. [SlabShifted](../KSVacuum/SlabShifted.lean) bounds the change of the massive inverse as a relative form error, at most 6εc/π when this number is at most one. [SlabMixture](../KSVacuum/SlabMixture.lean) sums the errors using Cauchy–Schwarz with the positive weights above. [SlabRealInverse](../KSVacuum/SlabRealInverse.lean) identifies the inverse in the actual spatial Fourier variables. This gives control of the magnetic part even when its stiffness becomes small at high frequencies.

[SlabCurlBound](../KSVacuum/SlabCurlBound.lean) combines this estimate with the two electric components. [SlabSystemShift](../KSVacuum/SlabSystemShift.lean) treats the entire saddle form, including the exact scalar average, and [SlabConjugate](../KSVacuum/SlabConjugate.lean) absorbs the resulting relative error using the unweighted estimate. The weights are exp(β dist(z,x)/K) on the fine grid and their values at the actual knots on the coarse grid. The stencil bound of 4K, positivity of the kernels and comparison of knot distances give a uniform admissible β > 0 in [SlabSpatialRate](../KSVacuum/SlabSpatialRate.lean).

[SlabSpacetime](../KSVacuum/SlabSpacetime.lean) interpolates the spatial estimate with the unweighted estimate in cyclic time. Both exponents are halved. Another factor of two makes the shell sums converge uniformly in all the periods. All comparisons take place on finite grids and use real time frequencies.

### Intermediate scales

The [revised regular-history argument](../paper/archive/2026-12-30/prop3/linear.tex) works directly with the forcing in the stationarity equation. For a fine source bounded by (H/K) exp(α dist(z,x)/K), [green_physical](../KSVacuum/EllipticLocal.lean) gives

```text
‖1_{dist(z,·) ≤ KR} d G₀(P) v‖₂ ≤ C(B) R (1 + log(1/R)) H,   1/K ≤ R ≤ 1.
```

Here G₀(p) = tanh(cp)/(2p), with G₀(0) = c/2. The proof splits the source on the square of twice the radius. On the outside, a weighted maximum principle and the gradient bound on a source-free square yield the logarithm after summation over odd masses. The inside uses the global square estimate and counts distinct residues, so the square may wrap around either period.

For a multiplier T the [row bound](../KSVacuum/EllipticRow.lean) means the sum over x of |T(z,x)| exp(α dist(z,x)/K) is bounded uniformly in z. Positivity and the exponential barrier bound every finite product of mixtures of the identity and the normalized resolvents a²/(a²+P²). The cost depends on the sum of inverse squared masses. The [limit argument](../KSVacuum/EllipticLimit.lean) applies to each matrix entry. It gives a bound for Sₜ(p) = sinh(tcp)/sinh(cp) with Sₜ(0) = t, uniform for 0 ≤ t ≤ 1.

[EllipticQuotients](../KSVacuum/EllipticQuotients.lean) proves row estimates after a spatial derivative on (1−A)/p² and (t−Sₜ)/p², where A(p) = cp/sinh(cp). The finite telescoping sum is grouped according to the first resolvent retained in each term. This controls the derivative even as t approaches 1. The definitions include the zero mode.

### From a coarse impulse to the interpolated fields

[EllipticTraceSmoothing](../KSVacuum/EllipticTraceSmoothing.lean) proves a weighted square-to-pointwise bound with one spatial derivative for A and B₀ = sech(cp). Fourier inversion bounds each entry of the first two normalized resolvents together by C/K². Cauchy–Schwarz with the doubled exponential weight then gives C/K. A third resolvent supplies the derivative. The remaining factors use the product estimate. [Translation of the entire square](../KSVacuum/EllipticTranslation.lean) gives the corresponding local-norm propagation for Sₜ.

[SlabColumnMass](../KSVacuum/SlabColumnMass.lean) uses the exact partition by shifted segments and the contraction of the nodal map. In one dimension K times the column sum is exactly 1 for the edge map and at most 1 for the node map. This gives a weighted pointwise estimate for the [physical force](../KSVacuum/SlabForcing.lean) −L*λ. The saddle penalty vanishes. No derivative bound on the adjoint of the scalar average is assumed.

[EllipticBalance](../KSVacuum/EllipticBalance.lean) obtains the two stationarity identities in physical time. Our coefficient index d is the source plane minus the observation plane, so d−1 is the next observation plane. [EllipticPath](../KSVacuum/EllipticPath.lean) interpolates the two spatial components with linear longitudinal part and hyperbolic transverse part. Its curl is the bridge of the endpoint curls. [EllipticPathDerivative](../KSVacuum/EllipticPathDerivative.lean) checks the oscillator equation. [EllipticColumnPath](../KSVacuum/EllipticColumnPath.lean) identifies the derivative after subtracting the spatial gradient of the fixed temporal sum with the electric formula, including the endpoints.

[EllipticEstimates](../KSVacuum/EllipticEstimates.lean) bounds K times the electric component at every site and the Euclidean norm of the magnetic component on every square. The latter has the extra R(1+log(1/R)) factor. Both decay exponentially in cyclic time distance plus actual spatial distance divided by K.

### Intermediate circulations on finite tori

[intermediate_patterns](../KSVacuum/EllipticIntermediate.lean) fixes an aspect interval and supplies a common positive exponent and a finite bound for all periodic words with first ratio n ≥ 100, all positive subsequent products b, and all spatial and temporal periods. [intermediate_manuscript](../KSVacuum/EllipticIntermediate.lean) specializes the result to the floor rule. The input is a single oriented coarse link. The sum ranges over every such link and every cyclic source time.

For readback after r fine steps with K = rP, the observed spatial face has weighted absolute row sum at most C(1+log P)/P². A temporal face over any interval of length 1/P contained in the slab has bound C/P². The weights are exp(γ d) from the actual [half-open cell](../KSVacuum/EllipticHalfOpen.lean). [Readback](../KSVacuum/EllipticReadback.lean) includes direct microscopic faces and the true tensor stencils of independent unequal words. [The circulation identities](../KSVacuum/EllipticCirculation.lean) use signed sums of angles without dividing by area. The covering proof works even when stencils wrap around the torus.

### Minimization and connectors

[finite_patterns](../KSVacuum/EllipticPositiveCells.lean) combines the circulation and cell bounds on the same family of finite square tori. [finite_manuscript](../KSVacuum/EllipticPositiveCells.lean) is the floor-rule specialization. Both use one complexified colour. A time index in an input field counts forward. The index d in a convolution column counts from observation to source, so the next plane of a slab indexed by d is d−1.

* [Stationary.polarization](../KSVacuum/EllipticRing.lean) sums the boundary work on the circle. [normalized_entry](../KSVacuum/EllipticNormalization.lean) identifies the answer on a pair of impulses as one half of the effective entry. The test field is in the conjugate slot. The two normalized identities also check the multiplier sign.
* [lifted_excess](../KSVacuum/EllipticLiftedMinimum.lean) gives the exact energy difference for every competing cyclic history of endpoints. [Trial.decomposition](../KSVacuum/EllipticTrialPower.lean) allows any absolutely continuous spatial path between endpoints with a specified almost-everywhere derivative and integrable power. The temporal angle density is constant on each unit slab. The [mixed term](../KSVacuum/EllipticTestWork.lean) integrates to zero. At equality the spatial path [agrees everywhere](../KSVacuum/EllipticTrialEquality.lean) with the interpolant. The auxiliary third component of the path is immaterial. [lifted_least](../KSVacuum/EllipticLeast.lean) now minimizes among those paths.
* The outgoing linear connectors can be [oriented lattice paths](../KSVacuum/EllipticRoute.lean) from an anchor to each site of the nodal average. The proof uses just the integral of a gradient along each route. The [connector calculation](../KSVacuum/EllipticConnectors.lean) gives the nodal average minus the scaled anchor value. [connected_feasible and middle_feasible](../KSVacuum/EllipticConnectedRead.lean) construct the two gradient corrections, including the time differences. [connected_unique](../KSVacuum/EllipticConnectedMinimum.lean) proves equality of curvatures. At intermediate readback the [vertex offsets cancel](../KSVacuum/EllipticFaceOffsets.lean) on both kinds of faces. [minimum_patterns](../KSVacuum/EllipticMinimumRows.lean) bounds the actual readbacks of any choices of constrained minimizing paths.

### Positive assignments and the local trace bound

The [cell matrix](../KSVacuum/EllipticCellEntries.lean) integrates the polarized density on one half-open cell of one slab. The matrix is [positive semidefinite](../KSVacuum/EllipticCellGram.lean), [kills gradients](../KSVacuum/EllipticCellGauge.lean) and has [uniformly bounded absolute entries summed with the exponential of the maximum source distance](../KSVacuum/EllipticCellNorm.lean). [connected_local](../KSVacuum/EllipticConnectedFaces.lean) identifies its quadratic value with the restricted action of any minimum, and summing recovers the whole minimum.

[assigned_trace](../KSVacuum/EllipticAssignedTrace.lean) bounds the squared absolute circulation of each coarse plaquette by 8192 B times the sum over the same slab within seven spatial grid steps in the maximum metric. Here B can be 3/c₀ + c₁ for c in [c₀,c₁]. The proof uses a [common neighborhood](../KSVacuum/EllipticTraceSupport.lean) for all four edge functionals, the [electric circulation derivative](../KSVacuum/EllipticTraceDerivative.lean) and [one integration by parts](../KSVacuum/EllipticTraceIntegral.lean) with weight t−1.

### Unit pitch and redistribution in time

[UnitAxis](../KSVacuum/UnitAxis.lean) includes exact identity sampling at K = 1. The tent width is at least one fine spacing, so the nodal tent at unit pitch is a point mass. [finite_unit](../KSVacuum/EllipticUnitRead.lean) uses the same constants from [finite_axes](../KSVacuum/EllipticPositiveCells.lean) as the unequal words.

A [temporal profile](../KSVacuum/EllipticTimeProfile.lean) can be any integrable node field of prescribed integral b. Adding the spatial gradient of tb minus its accumulated integral preserves both endpoints. The change leaves the [two electric fields, magnetic field and every restricted action](../KSVacuum/EllipticProfileAction.lean) unchanged. The temporal edge over a subinterval of length R uses its mean density, because the readback already incorporates the intermediate pitch. [Both face circulations](../KSVacuum/EllipticProfileFaces.lean) agree exactly. [PositiveCells.profiles](../KSVacuum/EllipticTimedMinimum.lean) gives minimizers for every choice of profiles at the minimizing endpoints, while [timed_axes](../KSVacuum/EllipticTimedRows.lean) gives (29) for arbitrary minimizing representatives.

### Subdivision in time

[SplitTime.minimum](../KSVacuum/EllipticSplitMinimum.lean) takes p child intervals of equal duration, with k = rp. At child spacing, write bⱼ for the Euclidean temporal input. The matching condition is ∑ bⱼ = pb. On the jth interval the gradient correction starts with ∑_{i<j} (b−bᵢ) and ends at the next partial sum. The [comparison identity](../KSVacuum/EllipticSegmentPower.lean) splits every child action into nonnegative excess, 1/p times the corresponding parent integral and an endpoint difference. The differences [cancel](../KSVacuum/EllipticSplitAction.lean) even for variable temporal allocations. A [recovery path](../KSVacuum/EllipticSegmentRecovery.lean) proves attainment.

[TimedPieces.realize_minimum](../KSVacuum/EllipticSplitTimed.lean) accepts integrable densities within individual children. At **every** minimum, the [spatial and temporal circulations](../KSVacuum/EllipticSplitFaces.lean) coincide with those in the parent interpolant at the corresponding time and spacing. [Chain.least_iff](../KSVacuum/EllipticSplitChains.lean) combines the slabs on the circle, including the last time seam.

### Successive lifts on finite square tori

[Blocking.finite_words](../KSVacuum/EllipticBlockWords.lean) gives common constants for the two estimates and composition, with independent first words of pitch n ≥ 100, any accumulated positive ratio q, and an additional uniform factor p ≥ 100. The listed face bounds in [Blocking.Rows](../KSVacuum/EllipticBlockRows.lean) apply to every output time and every child time index. [Blocking.finite_composition](../KSVacuum/EllipticBlockComposition.lean) also allows the initial step from identity sampling and a final step of ratio one, by [Cascade.first and Cascade.final](../KSVacuum/EllipticCascade.lean).

* A [coupling of the two offset draws](../KSVacuum/EllipticCascade.lean) and an [integer line primitive](../KSVacuum/EllipticCascadeAxis.lean) prove composition of the nodal and longitudinal stencils. The [tensor identities](../KSVacuum/EllipticCascadePlane.lean) include all three channels. The [time packing map](../KSVacuum/EllipticBlockPacking.lean) takes spatial values at retained planes and the temporal mean before the outer map supplies its pitch factor.
* [Blocking.Compatible](../KSVacuum/EllipticBlockRule.lean) includes the plain stencils and arbitrary outgoing linear connector routes. It transports minima by exact fields. [Blocking.two_minima](../KSVacuum/EllipticBlockEffective.lean) characterizes minimization with the product constraint by successive minimization of the intermediate effective action and the original action. [Upper.circulations](../KSVacuum/EllipticBlockIntermediate.lean) identifies the actual intermediate plaquette curls. [product_readings](../KSVacuum/EllipticBlockIterated.lean) compares all finer readbacks inside a child interval.
* The child roots form an [exact half-open partition](../KSVacuum/EllipticNestedCells.lean). [Upper.cells](../KSVacuum/EllipticBlockProduct.lean) proves that the parent quadratic value equals p times the sum of child quadratic values for any intermediate minimum. [Upper.value](../KSVacuum/EllipticBlockProduct.lean) gives the same normalization for the total action.

### Exhaustion by square tori

The padding lemma of [the updated proof](../paper/archive/2026-12-30/prop3/linear.tex) starts from independent, possibly unequal, words. [Padding](../KSVacuum/EllipticCoverPadding.lean) complements the lengths on the unused segment of each period. [Square](../KSVacuum/EllipticCoverSquare.lean) fixes the common counts 4d and 4bdn + 2bd for d starting at 1. [Windows](../KSVacuum/EllipticCoverWindows.lean) proves eventual agreement on any fixed set, including the inverse cell map inside the actual random stencil.

* [Exhaustion.centered_limit](../KSVacuum/EllipticCoverCompactness.lean) extracts a field and multiplier on integer space and time. They satisfy the pulse constraint and absolute summability. [Weighted square sums](../KSVacuum/EllipticCoverWeighted.lean) retain the uniform constants by first bounding arbitrary finite windows at each time. This avoids summing pointwise bounds that deteriorate at small spacing.
* [Walk.weight_sum](../KSVacuum/EllipticCoverWalkWeights.lean) gives mass 1/a². The [bounded solution is unique](../KSVacuum/EllipticCoverWalkUnique.lean), so the walk on [periodic inputs](../KSVacuum/EllipticCoverWalkPeriodic.lean) agrees with the massive inverse. [Spectrum.periodic](../KSVacuum/EllipticCoverSpectrumRadial.lean) and [the stiffness series](../KSVacuum/EllipticCoverSpectrumSlab.lean) pass the nonlocal spatial factors to bounded pointwise limits.
* [Exhaustion.finite_equation](../KSVacuum/EllipticCoverBalance.lean) combines the two spatial components and the negative temporal divergence with the forward-time convention t = −d. [Exhaustion.elastic_limit](../KSVacuum/EllipticCoverContinuity.lean) takes this expression to the limit at fixed pitch. The [sampling entries](../KSVacuum/EllipticCoverMatrix.lean) are real. [Exhaustion.dual_limit](../KSVacuum/EllipticCoverDual.lean) sums against the multiplier using centered representatives and a common summable majorant.
* [Exhaustion.boundary](../KSVacuum/EllipticCoverBoundary.lean) gives **both equations** LY = B and K_el Y = −L*λ and the two estimates at a common positive rate. In Lean the fine potential is in link units, so the h² in the physical field square is included by squaring that potential. The pointwise force inequality displays the conversion factor K = 1/h explicitly.

### Uniqueness and rectangular descent

The action on a group G with two spatial shifts and a forward time shift is [one half of the real boundary pairing](../KSVacuum/EllipticCoverEnergyWork.lean). This formulation works on both G = ℤ³ and finite products of cycles. The two electric differences and the spatial magnetic curl are the quantities in [EqualFaces](../KSVacuum/EllipticCoverEnergyMinimum.lean).

* [Energy.positive](../KSVacuum/EllipticCoverEnergyPositive.lean) proves strict positivity of each massive inverse by the walk equation. Pairing [two successive stiffness modes](../KSVacuum/EllipticCoverEnergyStrict.lean) shows that a null magnetic contribution forces both the sum and the difference of neighboring time slices to vanish.
* [Exhaustion.transpose](../KSVacuum/EllipticCoverSchur.lean) controls the absolute double series for square-summable data. The constrained linear term is therefore zero. [Energy.pulse_minimum](../KSVacuum/EllipticCoverEnergyUniqueness.lean) gives a minimum over square-summable boundary fields on the cover. The same file proves uniqueness of the two electric differences and the magnetic curl, including for stationary solutions with square-summable multipliers.
* [Energy.fold](../KSVacuum/EllipticCoverEnergyFold.lean) sums an absolutely summable field along a homomorphism. [Commutation with the operator](../KSVacuum/EllipticCoverEnergyDescendField.lean) and [testing against a lifted variation](../KSVacuum/EllipticCoverEnergyQuotient.lean) yield [rectangular minima](../KSVacuum/EllipticCoverEnergyRectangle.lean). Time and both spatial periods are independent. [Energy.Source.images](../KSVacuum/EllipticCoverEnergySource.lean) bounds the weighted field and the force, including at unit pitch.

### Rectangular circulation bounds

[PeriodicGrid.finite_rectangles](../KSVacuum/EllipticPeriodicUniform.lean) proves (29) for the plain linear constraint and **all** minimizing rectangular paths in [RectPath](../KSVacuum/EllipticPeriodicPaths.lean). It supplies one positive rate and one finite cost on each compact interval of positive aspects. The time period, the two output counts, the two fine counts, the words, the intermediate levels and the choice of a common square multiple are all quantified. The theorem includes simultaneous attainment for the full family of oriented sources.

1. Lift a rectangular boundary field to any square whose side is divisible by both periods. [Multiplicity](../KSVacuum/EllipticPeriodicMultiplicity.lean) counts copies and identifies the forces. [track_energy](../KSVacuum/EllipticPeriodicAction.lean) proves the exact normalization. The action on the square is the rectangular action times the number of copies. Absolute continuity and integrable temporal profiles are imposed on the lifted paths. At a minimum the [actual path readings](../KSVacuum/EllipticPeriodicFaces.lean) are the readings of the stationary interpolant.
2. [Interior estimates](../KSVacuum/EllipticPeriodicInterior.lean) follow by summing the translated square responses with a [uniform exponential bound](../KSVacuum/EllipticPeriodicWeight.lean). [Repeated output cycles](../KSVacuum/EllipticPeriodicRepeated.lean) handle different output counts even on the square lift. [productRead](../KSVacuum/EllipticPeriodicReadback.lean) constructs a readback for two independent words. At unit pitch use [Readback.micro](../KSVacuum/EllipticReadback.lean).
3. [Rebasing the stencil](../KSVacuum/EllipticPeriodicRebase.lean) accounts for the actual knot of a translated source. [Family.entry](../KSVacuum/EllipticPeriodicEntry.lean) bounds both circulations at the observation site. The [half-open cell comparison](../KSVacuum/EllipticPeriodicMetric.lean) costs at most two output spacings. [Family.rows](../KSVacuum/EllipticPeriodicRows.lean) sums all source times and oriented sites with the cyclic max spatial distance plus the time distance. The observation slab is indexed by zero. For an intermediate pitch R in output units, the respective costs are C R²(1 + log(1/R)) and C R².

### Rectangular cell forms

[Forms.exists_columns](../KSVacuum/EllipticPeriodicFormColumns.lean) assembles a field and a multiplier for every output link. [Forms.Columns.solves](../KSVacuum/EllipticPeriodicFormMinimum.lean) lifts arbitrary complex output data by superposition, with a minimizing path for each allowed periodic temporal profile. The choice of individual minimizing columns does not affect the resulting local values. [Energy.dual_work](../KSVacuum/EllipticCoverEnergyTest.lean) tests against variations with a prescribed coarse readout, keeping track of the two different quotient maps.

* [Forms.tile](../KSVacuum/EllipticPeriodicFormCells.lean) picks each fine site of an actual half-open cell once, using a representative near the cell's knot. The [partition of the density](../KSVacuum/EllipticPeriodicFormPartition.lean) and [sum of the integrals](../KSVacuum/EllipticPeriodicFormSum.lean) account for exactly the number of copies on the square.
* The [cell matrices](../KSVacuum/EllipticPeriodicFormMatrix.lean) are positive semidefinite. [Forms.Columns.local_action and total_action](../KSVacuum/EllipticPeriodicFormNormalization.lean) identify each value and their sum for every minimizing path. The polarized total is −½ times the pairing of the first datum against the second multiplier. The sign and the one-half factor apply before taking real parts.
* [Forms.Columns.cell_bound](../KSVacuum/EllipticPeriodicFormBound.lean) sums the absolute entries with exp(γ max(d₁,d₂)), using the same γ as the circulation bound. It uses [local curvature decay](../KSVacuum/EllipticPeriodicFormDecay.lean) for each column and works at every time and cell.

[Forms.finite_cells](../KSVacuum/EllipticPeriodicFormUniform.lean) collects the rectangular estimates with a common exponent for (19) and (29). [Bounds and Positive](../KSVacuum/EllipticPeriodicFormPositive.lean) specify all quantifiers.

* [Coarse gradients](../KSVacuum/EllipticPeriodicFormGradient.lean) are in the kernel of each matrix. The proof first solves the scalar interpolation problem, then reads the fine gradient by telescoping in both spatial directions and taking the temporal difference.
* [Trace](../KSVacuum/EllipticPeriodicFormEstimate.lean) controls the square of any one coarse plaquette by 8192 B times the sum of the nearby assigned energies, within radius seven. The [local probe](../KSVacuum/EllipticPeriodicFormLocal.lean) counts fine sites even when the stencil wraps. [Integration by parts](../KSVacuum/EllipticPeriodicFormTrace.lean) treats the spatial plaquette at the start of the slab. The other two orientations use integrated electric readings.
* [Routes](../KSVacuum/EllipticPeriodicFormRoute.lean) are spatial paths on the common square lift. Their end terms transform the connected readout by a [coarse gradient](../KSVacuum/EllipticPeriodicFormConnector.lean). [Feasible classes](../KSVacuum/EllipticPeriodicFormClasses.lean) correspond up to a fine gradient. Consequently [the same two rows](../KSVacuum/EllipticPeriodicFormRows.lean) and the same cell values apply to every minimizing connected lift.

### Absolutely continuous paths on the full cover

[Flow.infinite_paths](../KSVacuum/EllipticCoverEnergyFlowPaths.lean) gives attainment and both estimates (29) on the full space-time cover. The output lattice may be the unit lattice or use two independent, possibly nonperiodic, first words and any positive subsequent integer factor. The constants are uniform on compact positive aspect intervals. Each row sums all source times, orientations and spatial sites. Its center is the root of the half-open output cell containing the lower corner of the observed intermediate face.

1. [Time evolution](../KSVacuum/EllipticCoverEnergyFlowEquation.lean) in the three curvature components descends under the [quotient sum](../KSVacuum/EllipticCoverEnergyFlowQuotient.lean). [Matching](../KSVacuum/EllipticCoverEnergyFlowMatch.lean) with the finite Fourier interpolation holds at each time. [Growing periods](../KSVacuum/EllipticCoverEnergyFlowGrowing.lean) recover the original summable fields pointwise. Every required intermediate stencil, even for nonperiodic words, [agrees locally with periodic ones](../KSVacuum/EllipticCoverEnergyFlowStencils.lean). This transfers the [two local decay estimates](../KSVacuum/EllipticCoverEnergyFlowEstimates.lean).
2. [Pulse minimizers](../KSVacuum/EllipticCoverEnergyFlowAttainment.lean) have square-summable boundary data. Their magnetic and electric quantities agree at every time with those of the constructed summable solution. [Weighted rows](../KSVacuum/EllipticCoverEnergyFlowRows.lean) and [actual signed angles](../KSVacuum/EllipticCoverEnergyFlowCirculations.lean) follow. The weights use the sum of the time distance and the max spatial distance in output units.
3. A [path](../KSVacuum/EllipticCoverEnergyFlowPath.lean) is absolutely continuous in the square-summable spatial fields on the unit interval, with an almost-everywhere derivative and finite action. The lattice index contains the slab number. In temporal gauge the right endpoint subtracts the gradient of the temporal link. [The mixed integral](../KSVacuum/EllipticCoverEnergyFlowBoundary.lean) is a boundary pairing. [The excess](../KSVacuum/EllipticCoverEnergyFlowExcess.lean) is half the integral of a nonnegative sum of three squared norms. [Equality](../KSVacuum/EllipticCoverEnergyFlowEquality.lean) forces the two spatial components of the interpolant at every time. [Minimizing jointly](../KSVacuum/EllipticCoverEnergyFlowMinimal.lean) is therefore equivalent to minimizing the boundary form and attaining equality. [Restoring constant temporal density](../KSVacuum/EllipticCoverEnergyFlowRestored.lean) gives the four-link formulas in the final theorem.

### Positive cell matrices on the cover

[Flow.infinite_matrices](../KSVacuum/EllipticCoverEnergyFlowMatrices.lean) constructs a simultaneous family of minimizing link responses and proves positivity and the first exponential estimate of Corollary 2.4 for **every** such family. The matrix is indexed by pairs of links anywhere in space-time. The bound is on the sum of absolute values after multiplication by exp(γ max(d₁,d₂)), including all three orientations at each link root.

* The [finite-window comparison](../KSVacuum/EllipticCoverEnergyFlowProjected.lean) uses injectivity on each fixed window at sufficiently large periods. [Actual offsets](../KSVacuum/EllipticCoverEnergyFlowTiles.lean) range from zero up to the next knot in each direction, excluding that knot. The [local norm](../KSVacuum/EllipticCoverEnergyFlowSection.lean) sums the squared curvature over those offsets before taking any time integral.
* [Integrated Gram matrices](../KSVacuum/EllipticCoverEnergyFlowGram.lean) are positive on every finite principal submatrix. The [bound on ordered pairs](../KSVacuum/EllipticCoverEnergyFlowKernel.lean) follows from separate exponential decay in the two source links. [Responses.matrix](../KSVacuum/EllipticCoverEnergyFlowResponses.lean) uses electric weights 1/c, magnetic weight c and prefactor ½.
* [Stationarity](../KSVacuum/EllipticCoverEnergyFlowStationary.lean) against every square-summable invisible variation is preserved by [finite superposition](../KSVacuum/EllipticCoverEnergyFlowSuperpose.lean). [Responses.contract_eq](../KSVacuum/EllipticCoverEnergyFlowPairing.lean) identifies arbitrary finite matrix contractions with polarized integrals at boundary minima. [Responses.solves and Responses.actual](../KSVacuum/EllipticCoverEnergyFlowActual.lean) give attainment and equality with the actual local physical action for every minimizing absolutely continuous path with finitely supported coarse data.

### Full-cover gradient and trace

[Flow.infinite_cells](../KSVacuum/EllipticCoverEnergyFlowUniform.lean) combines the cover path and matrix results with [Assignment](../KSVacuum/EllipticCoverEnergyFlowAllCells.lean). It uses one exponential rate and three finite cost bounds for every allowed pair of first words, any positive later factor and unit pitch. The aspect can vary over a compact positive interval.

* The temporal component of an impulse lift gives a [scalar interpolant](../KSVacuum/EllipticCoverEnergyFlowPotential.lean). This constructs a fine gradient of zero action for each finitely supported coarse gradient. [Finite vanishing](../KSVacuum/EllipticCoverEnergyFlowVanishing.lean), a [dominated cutoff argument](../KSVacuum/EllipticCoverEnergyFlowCutoff.lean) and [factorial bounds](../KSVacuum/EllipticCoverEnergyFlowGrowth.lean) give the gradient kernel on potentials of arbitrary polynomial growth, with a convergent sum in each row.
* [The local stencil bound](../KSVacuum/EllipticCoverEnergyFlowControl.lean) unfolds each observation around its own knot. [The cover neighborhood](../KSVacuum/EllipticCoverEnergyFlowHood.lean) contains the full stencil of each of the four sides. [The magnetic trace and electric integrals](../KSVacuum/EllipticCoverEnergyFlowPlaquettes.lean) equal the three plaquettes. Differentiating the flux and applying [the local estimate](../KSVacuum/EllipticCoverEnergyFlowLocalTrace.lean) gives the constant 8192 B and radius seven on the infinite lattice.
* The [bounded-input extension](../KSVacuum/EllipticCoverEnergyFlowBounded.lean) sums the complex polarization absolutely. Finite contractions converge to this sum. The diagonal values are [real and nonnegative](../KSVacuum/EllipticCoverEnergyFlowBoundaryValues.lean). All three trace inequalities pass to this limit. No global finite action is required of bounded inputs.

### Successive rectangular periods

[ChannelLeast.both](../KSVacuum/EllipticPeriodicFormTwoLevels.lean) proves the rescaled minimum and equality of faces for two rectangular periods under the two axis couplings. [Readings at every intermediate time](../KSVacuum/EllipticPeriodicFormCoincidence.lean) agree with those from the direct minimizer. [The differential of the nonlinear word](FiberMargin.md#why-the-differential-has-the-required-size) realizes this constraint modulo an explicit periodic potential. The cover path theorem uses the direct linear constraint and constant restored temporal density.
