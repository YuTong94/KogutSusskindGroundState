# Covariance and concentration on a box

The two main estimates in the first part of [§4.1](../paper/archive/2026-12-30/KS_vacuum.pdf) now have proofs for real rectangular Gibbs laws in arbitrary finite dimension.

| Result | Lean statement |
| --- | --- |
| Weighted covariance with constant 2r/c | [Neumann.weighted_covariance](../KSVacuum/NeumannTemperature.lean) |
| Variance with constant r/c, including all linear tilts | [Neumann.tilted_variance](../KSVacuum/NeumannTilt.lean) |
| Mean displacement about a stationary point | [Neumann.Regular.mean](../KSVacuum/NeumannGrid.lean) |
| Probability of the entire window, uniform in dimension | [Neumann.lemma_four](../KSVacuum/NeumannSmall.lean) |
| The same statement after pinning any coordinates | [Neumann.lemma_four_pins](../KSVacuum/NeumannPinned.lean) |

## Assumptions and conventions

A [box](../KSVacuum/NeumannCalculus.lean) is a product of nondegenerate closed real intervals. The index type may be empty. A [potential](../KSVacuum/NeumannOperator.lean) supplies continuous real fields on the whole coordinate space for the energy, its gradient and its second derivatives. The derivative fields must be proved correct along every coordinate line. Curvature and locality inequalities are needed only on the box. Applying these statements to the microscopic chart requires such representatives and estimates.

For energy E and r > 0, use `B.law (r⁻¹ • P.U)`. This is the probability measure obtained by tilting restricted Lebesgue measure by −E/r. [NeumannLaw](../KSVacuum/NeumannLaw.lean) identifies the normalized integral with expectation, including for variances and covariances. The derivative convention is Hᵢⱼ = ∂ᵢ∂ⱼE and the Jacobian of the gradient is indexed with the component first. The proofs keep these orders explicit.

## Covariance

The basic inequality for U = E/r and positive diagonal weights w is

$$
|\mathrm{Cov}(f,g)| \le
\frac{1}{b}
\left\langle\sum_i w_i^2 (\partial_i f)^2\right\rangle^{1/2}
\left\langle\sum_i w_i^{-2} (\partial_i g)^2\right\rangle^{1/2}.
$$

Here b is a positive lower bound for the conjugated Hessian of U as a real quadratic form. The unweighted Hessian has its own positive lower bound. [NeumannCovariance](../KSVacuum/NeumannCovariance.lean) proves the inequality directly with both bounds. [InverseDecay](../KSVacuum/InverseDecay.lean) obtains the required conjugated bound by the row and column test. Setting the lower bounds to c/r and c/(2r) gives the paper's weighted constant. Using c/r twice gives the variance estimate.

### A dense-range proof

1. [NeumannSplit](../KSVacuum/NeumannSplit.lean) proves the coordinate Fubini formula and vanishing flux by one-dimensional integration. On tests with the stated boundary conditions put Rᵢv = −∂ᵢ²v + ∂ᵢU ∂ᵢv and Dv = ∑ᵢ Rᵢv. [NeumannBochner](../KSVacuum/NeumannBochner.lean) integrates twice to obtain
   $$\langle R_i v R_j v\rangle =
   \langle (\partial_i\partial_j v)^2 + \partial_i v H_{ij}\partial_j v\rangle.$$
   The two face cases are handled separately. [NeumannCurvature](../KSVacuum/NeumannCurvature.lean) sums the identity with weights wᵢ² and retains the second derivatives.
2. At U = 0, [NeumannCosine](../KSVacuum/NeumannCosine.lean) and [NeumannEigen](../KSVacuum/NeumannEigen.lean) construct exact eigenmodes satisfying all derivative and boundary conditions. Multiplication by a coordinate cosine shifts a frequency both ways. The resulting [algebra](../KSVacuum/NeumannAlgebra.lean) separates points on the box, so [Stone–Weierstrass](../KSVacuum/NeumannStone.lean) gives uniform approximation. The constant mode is carried separately.
3. Turn on the potential through tU for 0 ≤ t ≤ 1. On this fixed box the weighted and ordinary square integrals are uniformly comparable. Integrating the derivative of xᵢ(∂ᵢv)² [bounds the gradient](../KSVacuum/NeumannDrift.lean) by the second derivatives. Together with the Bochner identity this controls the change of D by the step size times the old output norm, even after a constant is added. A [residual improvement argument](../KSVacuum/NeumannApprox.lean) and [finite induction](../KSVacuum/NeumannGraph.lean) prove density at full strength.
4. Approximate f by Dv plus a constant. [NeumannResidual](../KSVacuum/NeumannResidual.lean) bounds the weighted operator ∑ᵢ wᵢ²Rᵢv uniformly over sufficiently accurate approximations. [NeumannLimit](../KSVacuum/NeumannLimit.lean) controls both errors by Cauchy–Schwarz and passes to zero error. All box-dependent approximation constants disappear. This argument requires no solvability or regularity theorem for the Neumann equation.

## Lemma 4

For the mean estimate we use a direct weighted second-moment argument. At a stationary point m in the box, let wᵢ be positive weights for which the conjugated gradient Jacobian has lower bound b. Apply the mean value theorem on the segment from m to x. [NeumannSegment](../KSVacuum/NeumannSegment.lean) bounds the weighted force from below by b∑ᵢwᵢ²(xᵢ−mᵢ)². The flux of (xᵢ−mᵢ)exp(−E/r) across the two faces is nonnegative, so [NeumannFaces](../KSVacuum/NeumannFaces.lean) proves ⟨(xᵢ−mᵢ)∂ᵢE⟩ ≤ r. Consequently

$$b\left\langle\sum_i w_i^2(x_i-m_i)^2\right\rangle
\le r \sum_i w_i^2.$$

With exponentially decreasing weights about any coordinate, [NeumannGrid](../KSVacuum/NeumannGrid.lean) takes b = c/2 and bounds the right hand side by polynomial shell growth. The same proof applies on all smaller boxes retaining m. It needs no third derivatives. The mean error is O(√r), enough for the window a r^(49/100).

[NeumannTruncate](../KSVacuum/NeumannTruncate.lean) identifies the law conditioned on earlier tests with the Gibbs law on the smaller rectangle. [NeumannMass](../KSVacuum/NeumannMass.lean) supplies the hypotheses of the existing [product estimate](../KSVacuum/CubeMass.lean) and constructs the window certificate used in the two-band argument. For n free coordinates the lower bound is

$$\exp\!\left(-4n\exp\!\left[-(ca^2/8)r^{-1/50}\right]\right).$$

The small-temperature threshold depends only on a, c, the exponential row and column bounds, and the shell growth constants. [NeumannPrincipal](../KSVacuum/NeumannPrincipal.lean) preserves these parameters under all coordinate restrictions.

### Conditioning on exact values

[NeumannDensity](../KSVacuum/NeumannDensity.lean) constructs a positive normalized pin density with respect to Lebesgue measure on the pin box and proves the pushforward formula. [NeumannKernel](../KSVacuum/NeumannKernel.lean) proves that the Gibbs law on the free box at each fixed pin value defines a Markov kernel. Its composition product with the marginal is the original law in split coordinates. This specifies a version of the conditional law at every pin value, including values of marginal probability zero.

The reconstructed-field conclusion of Lemma 4 requires the chart to send the window into the regular set. The concentration theorem does not assert regularity of any particular microscopic chart.

## Lemma 5

Let P and Q obey the same lower Hessian bound c, weighted row and column bound M with exponent α, and polynomial growth bound on a common finite coordinate grid. At every common point of the box assume

$$|\partial_j Q-\partial_j P|\le C\exp(-\alpha\max(D-d(i,j),0))$$

for each observed coordinate i. This is the [agreement condition](../KSVacuum/NeumannLocality.lean). It is a locality estimate on the two energies and must come from the parent fields for an application to Proposition 3.

1. [NeumannParametric](../KSVacuum/NeumannParametric.lean) differentiates the normalized integral. [NeumannScore](../KSVacuum/NeumannScore.lean) identifies the partial derivatives of a log pin density with the corresponding conditional mean forces times −1/r.
2. Let s be the exponential conjugation rate from the lower bound and the row and column estimates. For interpolation between the two conditional energies, [NeumannResponse](../KSVacuum/NeumannResponse.lean) applies the covariance theorem to the original force and the change in energy. The factor r cancels. [NeumannAnchor](../KSVacuum/NeumannAnchor.lean) and [NeumannForcing](../KSVacuum/NeumannForcing.lean) bound the two weighted norms by M and $C B\exp(-sD/2)$, respectively. Here $B$ is the square root of a shell sum bound, independent of the number of variables. Replacing the force itself costs at most $C\exp(-sD/2)$.
3. Integrate the resulting score bound along a segment and use normalization. For n observed coordinates and box widths at most R, [Neumann.lemma_five_marginal](../KSVacuum/NeumannRatio.lean) bounds the absolute log ratio by
   $$R C(1+2MB/c)n r^{-1} \exp(-sD/2).$$
   [Neumann.lemma_five](../KSVacuum/NeumannPins.lean) allows arbitrary differing exterior pins at distance at least D. Their cost is to replace C by C + RM, by [integration of the Hessian rows](../KSVacuum/NeumannExterior.lean).
4. [Neumann.lemma_five_minimum](../KSVacuum/NeumannMinima.lean) bounds the coordinate difference of two stationary points by $(2CB/c)\exp(-sD/2)$. The proof uses a weighted monotonicity estimate on the segment between the stationary points.

## Two bands

In [Neumann.Comparison](../KSVacuum/NeumannCompare.lean) the right band is a subset p and the left band is a subset q of the remaining coordinates. There are three potentials P, Q and W. The target P agrees with Q near the left band and with W near the right band. Distances between the bands must be at least D.

[Neumann.Comparison.unrestricted](../KSVacuum/NeumannProduct.lean) gives domination of the product of the left marginal of Q and the right marginal of W by the joint marginal of P, after multiplying the product by the exponential of minus the sum of the two costs above. Only the left comparison pays for the exterior pins. [NeumannSections](../KSVacuum/NeumannSections.lean) and [NeumannConditional](../KSVacuum/NeumannConditional.lean) use disintegration twice, on arbitrary measurable events of the pair. The comparison applies to the normalized finite Gibbs laws themselves.

### Child restrictions

At a box minimizer x the one-sided derivative along a coordinate towards any feasible value u gives $(x_i-u)\partial_iP(x)\le 0$. [NeumannBoundary](../KSVacuum/NeumannBoundary.lean) uses these signs to bound the displacement from any reference point with small residual gradient. Thus [NeumannInterior](../KSVacuum/NeumannInterior.lean) can prove interiority before using the stationary equations.

Fix a target stationary point with a coordinate margin of at least $b r^{49/100}$. Suppose the window of that radius about it passes the target test. For the two source tests, only the respective observed coordinates must lie within $a r^{49/100}$ of the corresponding stationary points. The choice $a=b/(3+4MB/c)$ suffices. For a logarithmic collar $D=A\log(1/r)$ with $sA/2\ge 5$, [Neumann.ready](../KSVacuum/NeumannUniform.lean) chooses a temperature cutoff before choosing the dimension. The two sets of pins are then within $2a r^{49/100}$ of the target coordinates. [NeumannTwoCenters](../KSVacuum/NeumannTwoCenters.lean) controls the conditional minimum and applies the window estimate.

For N total coordinates, [Neumann.two_bands](../KSVacuum/NeumannTwoBands.lean) proves the comparison with all three restrictions and total cost at most

$$K N\big(r^4+\exp(-(ca^2/8)r^{-1/50})\big),$$

where [Neumann.charge](../KSVacuum/NeumannPrice.lean) gives K. Source restrictions retain their masses. There is no division by a probability of regularity.

### Reconstruction

[Neumann.with_gauges](../KSVacuum/NeumannGauges.lean) proves preservation of the comparison by independent auxiliary sampling and measurable readouts. [NeumannHaar](../KSVacuum/NeumannHaar.lean) verifies the product law of the two visible bands of quaternion Haar gauges, including a change of frame. [NeumannDecode](../KSVacuum/NeumannDecode.lean) permits hidden gauges and field-dependent visible gauges of fixed conditional distribution. [Neumann.Chart.comparison](../KSVacuum/NeumannChart.lean) and [NeumannStep](../KSVacuum/NeumannStep.lean) provide the descending step in [Microscopic.Reference](../KSVacuum/ReferenceHistory.lean). The alternative using supplied score bounds is still available.

The geometric hypotheses remain substantive. One needs the actual chart changes of variables, local readout identities, gradient locality, Hessian estimates, stationarity, and the window implications for the plaquette tests. These are not consequences of the abstract three-potential comparison.
