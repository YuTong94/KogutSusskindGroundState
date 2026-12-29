# One constrained integration on a finite cube

[Hessian.Comparison.integrate](../KSVacuum/CubeQuadratic.lean) treats the finite-dimensional analytic step in Appendix A, “A single integration over a fiber”. It uses real coordinates with the supremum norm. The output radius and force thresholds depend on common geometric and analytic constants. There is no separate dependence on the total number of coordinates.

## What has to be supplied

Write E for the energy, F for its gradient and Q for its Hessian. The theorem requires the two Fréchet derivative identities at every point of the closed cube of radius R, with R positive. The [comparison data](../KSVacuum/WindowFamily.lean) include

* a finite grid of coordinate locations with polynomial shell growth and a doubling estimate at one window scale,
* symmetric Hessians with absolute row and column sums bounded by M after multiplication by exp(αd), α positive,
* a Lipschitz estimate in unweighted absolute row and column sums with constant L,
* a comparison for vectors supported on each window at zero. After a norm-preserving change of frame the quadratic form is a reference form with gap c plus a perturbation with row and column sums bounded by the prescribed error.

The error plus LR must be at most c/4. The window must be at least [Hessian.radius](../KSVacuum/HessianCoercivity.lean). The radius R of the coordinate cube and the norm of F(0) must be below the explicit positive thresholds [cubeSize and force](../KSVacuum/UniformCube.lean), evaluated at the reduced gap c/2. These are sufficient conditions.

## From local forms to a stationary point

[Grid.spacetime](../KSVacuum/HessianSites.lean) treats the max of the three cyclic distances, including periods of length one. Given between one and k coordinates per site it gives shell growth 8k(1+n)³ and a doubling factor 64k at even integral radii. [enough_torus](../KSVacuum/WindowFamily.lean) selects an admissible scale. Coordinates may have zero mutual distance.

Normalize the tent functions max(W−d,0) to have sum of squares one at each site. [Doubling.smooth](../KSVacuum/HessianWindows.lean) bounds the sum of squared differences by 8C d²/W², where C is the doubling constant. [Localization](../KSVacuum/HessianLocalization.lean) and [frame comparison](../KSVacuum/HessianCoercivity.lean) spend at most c/4 on the window error and c/4 on the local perturbation and variation. The gap is at least c/2 throughout the cube.

For a matrix with gap g, [exponential conjugation](../KSVacuum/HessianWeights.lean) uses η = αg/(2(2M+g)). The [resolvent](../KSVacuum/HessianResolvent.lean) has weighted row and column bounds at exponent η/2 proportional to 1/(g+t) for all t ≥ 0. [Freezing the Hessian](../KSVacuum/HessianFrozen.lean) gives a contraction in the supremum norm. It yields a unique critical point u in the cube with ‖u‖ ≤ R/2 and a bound proportional to ‖F(0)‖. The [minimum estimate](../KSVacuum/CubeMinimum.lean) is E(y) ≥ E(u) + (c/4)∑ᵢ(yᵢ−uᵢ)² on the entire original cube.

## Matrix functions and the exact change of variables

The proofs use the finite spectral theorem and integrals on a compact interval. For positive definite H they establish

    log H = (H−I) ∫₀¹ (tH+(1−t)I)⁻¹ dt
    H⁻¹ᐟ² = (2/π) ∫₀¹ [(H+t²I)⁻¹+(t²H+I)⁻¹] dt.

[HessianLog](../KSVacuum/HessianLog.lean) also proves tr(log H) = log(det H). [HessianFunctions](../KSVacuum/HessianFunctions.lean) and [HessianStability](../KSVacuum/HessianStability.lean) bound the matrix functions and their differences by the weighted sums. The perturbation estimates allow exponent zero.

Use the [radial average](../KSVacuum/RadialControl.lean) H(x) = ∫₀¹ 2(1−t)Q(u+tx) dt. For ‖x‖ ≤ R/2 the [quadratic coordinates](../KSVacuum/SegmentQuadratic.lean) w = H(x)¹ᐟ²x satisfy E(u+x) = E(u)+∑ᵢwᵢ²/2. The coordinate map is injective, its inverse on the image is Lipschitz and the image D contains an explicit smaller product cube.

[Inverse substitution](../KSVacuum/CubeInverseVolume.lean) uses almost-everywhere differentiability and the change-of-variables formula. [QuadraticLogJacobian](../KSVacuum/QuadraticLogJacobian.lean) shows that J, the absolute determinant of the inverse derivative, is positive almost everywhere on D. For any continuous correction A on the original cube and r > 0 the [resulting identity](../KSVacuum/QuadraticPartition.lean) is

    −log ∫_{‖x‖≤R/2} exp(−E(u+x)/r − A(u+x)) dx
      = E(u)/r − log ∫_D exp(−∑ᵢwᵢ²/(2r) − A(u+x(w)) + log J(w)) dw.

Both masses are finite and strictly positive. The identity uses the image of the centered cube. The [regular-domain estimate](RegularIntegral.md) applies to measurable subsets with an interior margin.

## Application to the rectangular fiber

[The reconstructed chart](FiberHessian.md) supplies the local frames, small gradient and uniform derivatives of the stationary point under the stated hypotheses. [The interior margin](FiberMargin.md) locates the regular domain inside the chart. On the smaller image used in [the variance argument](VarianceExpansion.md), the inverse is smooth and the log determinant has a pointwise formula. This application still requires spatial estimates on the differentiated chart and a comparison with the cover to identify the generated tensors.
