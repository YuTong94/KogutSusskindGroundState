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

The [revised regular-history argument](../paper/prop3/linear.tex) works directly with the forcing in the stationarity equation. For a fine source bounded by (H/K) exp(α dist(z,x)/K), [green_physical](../KSVacuum/EllipticLocal.lean) gives

```text
‖1_{dist(z,·) ≤ KR} d G₀(P) v‖₂ ≤ C(B) R (1 + log(1/R)) H,   1/K ≤ R ≤ 1.
```

Here G₀(p) = tanh(cp)/(2p), with G₀(0) = c/2. The proof splits the source on the square of twice the radius. On the outside, a weighted maximum principle and the gradient bound on a source-free square yield the logarithm after summation over odd masses. The inside uses the global square estimate and counts distinct residues, so the square may wrap around either period.

For a multiplier T the [row bound](../KSVacuum/EllipticRow.lean) means the sum over x of |T(z,x)| exp(α dist(z,x)/K) is bounded uniformly in z. Positivity and the exponential barrier bound every finite product of mixtures of the identity and the normalized resolvents a²/(a²+P²). The cost depends on the sum of inverse squared masses. The [limit argument](../KSVacuum/EllipticLimit.lean) applies to each matrix entry. It gives a bound for Sₜ(p) = sinh(tcp)/sinh(cp) with Sₜ(0) = t, uniform for 0 ≤ t ≤ 1.

[EllipticQuotients](../KSVacuum/EllipticQuotients.lean) proves row estimates after a spatial derivative on (1−A)/p² and (t−Sₜ)/p², where A(p) = cp/sinh(cp). The finite telescoping sum is grouped according to the first resolvent retained in each term. This controls the derivative even as t approaches 1. The definitions include the zero mode.

### Scope

Applying these bounds to the time-interpolated electric and magnetic curls, the intermediate circulation inequality and the decomposition of energy among positive cells remain open. The infinite-cover construction and analytic continuation are also separate claims.
