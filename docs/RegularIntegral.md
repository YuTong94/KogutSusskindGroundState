# The regular integral in Appendix A

[Hessian.Comparison.regular_integral](../KSVacuum/ConstrainedIntegration.lean) combines the [Hessian comparison](Hessians.md) with a product-ball estimate and an exact interpolation identity. [Hessian.ExpansionOn.estimate](../KSVacuum/RegularRemainder.lean) then gives a conditional fourth-order estimate. The threshold for the variance z depends on the coordinate variation and the product-ball constant. It is independent of the number of coordinates.

## Inputs at one level

Take the energy E, correction A, stationary point u and coordinate map w from the [quadratic change of variables](Hessians.md). Write d for the number of real coordinates and R for the initial cube radius. Coordinates x in the next formulas are centered at u. Let S be any measurable set satisfying

    {‖x‖∞ ≤ b z^(49/100)} ⊆ S ⊆ {‖x‖∞ ≤ R/2}.

The [subset substitution](../KSVacuum/RegularSubstitution.lean) uses the inverse Jacobian of the same full chart for every S. On the image of the centered cube, supply a representative W of A(u+x(w)) − log J(w) agreeing almost everywhere and obeying

    W(w) − W(w′) ≤ L ∑ᵢ |wᵢ−w′ᵢ|.

[Variation.extension](../KSVacuum/BoundedExtension.lean) constructs a bounded continuous extension Y to the whole space. It takes the infimum of W(y) + L ∑ᵢ |wᵢ−yᵢ| over the compact image and caps the result at the maximum absolute value on that image. The coordinate Lipschitz constant stays L. The bound on |Y| can depend on d. This construction supplies regularity for the mass estimates and interpolation. Differentiated identities below need additional smoothness.

## The product-ball estimate

For each v in [0,1], write f(x) = exp(−∑ᵢxᵢ²/(2z) − vY(x)). If T is any measurable event invariant under translations of coordinate i, [Free.exponential](../KSVacuum/FreeCoordinate.lean) proves, for every t ≥ 0,

    ∫_T f(x) exp(t |xᵢ|/z) dx ≤ 2 exp(t²/(2z) + Lt) ∫_T f(x) dx.

The proof shifts by +t on the negative half-line and by −t on the positive half-line, bounding each integral by a full translate. Choosing t = √z gives [all fixed moments](../KSVacuum/CoordinateMoment.lean). For 0 < z ≤ 1 the normalized p-th absolute moment is bounded by 2 p! exp(1/2+L) (√z)^p whenever the event has positive mass.

Taking t = r ≥ 4Lz instead gives a relative loss of at most δ = 2 exp(−r²/(4z)) for imposing |xᵢ| ≤ r. [ProductRestriction](../KSVacuum/ProductRestriction.lean) proves retention of at least (1−δ)^d by imposing constraints successively. Once δ ≤ 1/2 the negative logarithm increases by at most 2dδ. This allows an arbitrarily large total number of coordinates.

[Family.contains](../KSVacuum/RegularDensity.lean) takes r = a z^(49/100), with a > 0 chosen so that a times the inverse Lipschitz bound is at most b. The image of S contains this product ball. [ProductMargin](../KSVacuum/ProductMargin.lean) proves the resulting bound 4d exp(−(a²/4) z^(−1/50)) uniformly for sufficiently small z.

## Normalization and expansion

Let U be the integral of exp(−E(u+x)/z − A(u+x)) over S. Write ⟨·⟩ᵥ for the expectation on the full space with density proportional to f. [Perturbed.interpolate](../KSVacuum/PerturbedInterpolation.lean) differentiates the log integral with respect to v. Combined with the preceding results, it gives

    −log U = E(u)/z − log((√(2πz))^d) + ∫₀¹ ⟨Y⟩ᵥ dv + error,
    0 ≤ error ≤ 4d exp(−(a²/4) z^(−1/50)).

The same Y works for all admissible S. There is no replacement of an extensive normalization by a probability close to one.

For a continuously differentiable correction in coordinate i, [Potential.step](../KSVacuum/PairingRemainder.lean) proves

    ⟨xᵢ P⟩ᵥ = z ∑_{l : iₗ=i} ⟨P with factor l removed⟩ᵥ − zv ⟨P ∂ᵢY⟩ᵥ,

where P is a product of labeled coordinates. Repeated labels of the same coordinate contribute once per occurrence. [IntegratedShift](../KSVacuum/IntegratedShift.lean) proves the vanishing integral of a directional derivative using translation invariance and Fubini. [MixedMonomials](../KSVacuum/MixedMonomials.lean) and [MonomialIntegral](../KSVacuum/MonomialIntegral.lean) discharge the moment and integrability requirements, including bounded continuous insertions.

[Remainder](../KSVacuum/EighthDegree.lean) records finite sums of signed multiples of zʲ times expectations of a product of n coordinates and a bounded continuous factor, with 2j+n ≥ 8. It tracks the absolute coefficient bound C. Every such remainder is at most C z⁴ in absolute value. [Potential.seventh](../KSVacuum/SeventhDegree.lean) proves the same conclusion for total degree seven under continuous coordinate derivatives, by pairing repeatedly and charging the insertion at degree eight.

If the difference between ⟨Y⟩ᵥ and ∑_{j=0}³ zʲ Pⱼ(v) has this representation uniformly in v, with continuous coefficients Pⱼ, the [integrated estimate](../KSVacuum/InterpolatedError.lean) replaces the interpolation term by ∑_{j=0}³ zʲ ∫₀¹ Pⱼ(v) dv with additional error at most C z⁴. The bound counts all insertions through their coefficient sum. For a volume-linear result one must bound C by a constant times the volume.

## Remaining work

For the manuscript one must still prove the interior margin, variation and higher derivative bounds for the reconstructed chart and its Jacobian. The bounded extension above need not be differentiable. A smooth extension or another argument for those derivatives is needed to apply the differentiated recursion to the selected representative. Constructing the Taylor and insertion expansions, showing the volume-linear coefficient bound and identifying the resulting terms with the [local tensor recursion](LocalExpansion.md) remain open. For an asymptotic polynomial the coefficients must also be chosen consistently as z varies.
