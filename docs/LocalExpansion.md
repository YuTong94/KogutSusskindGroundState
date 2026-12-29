# What the local expansion proof covers

The main interface is [Local.Ladder.from_sources](../KSVacuum/LocalSources.lean). It gives one exponential norm bound for **all** coefficients on **all** levels of a finite ladder. The bound is independent of the finite index sets, number of levels, and placement of the unequal intervals. This is a conditional result about the recursion in Appendices A and B. The construction of the effective actions for the physical integral remains open.

## The induction

A [level](../KSVacuum/TensorLevel.lean) has finite root and link sets, with a natural-number distance from each root to each link. Link labels can include orientation and color. For a list of k legs u the radius is the largest of the k distances from the given root. The bound on a tensor F at x is the sum over u of

    exp(α radius(x,u)) |F(x,u)|.

The theorem allows an arbitrary level sequence and an arbitrary finite horizon N. The estimate is uniform over finite truncations. This alone does not prove convergence of an infinite-volume expansion.

The [connected count](../KSVacuum/InteractionOrder.lean) uses m input orders at least one, m−1 differentiated tree attachments and a nonnegative number s of further Gaussian pairs. It proves j = ∑ jᵢ + s. A term with an input of order j must have one vertex and zero pairs. The derivative orders stay within 2j+k ≤ 10, including the two extra classical derivatives for a Jacobian term. [Homogeneous substitution](../KSVacuum/InteractionSubstitution.lean) shows which degrees of the stationary field can enter. [Taylor remainders](../KSVacuum/InteractionRemainder.lean) absorb logarithmic growth with a power margin of at least 39/100.

The [recurrence](../KSVacuum/TensorSources.lean) uses source zero for the initial tensor and source i+1 for the new term in the step from i to i+1. The rank 11j+k orders the finite list. The [bound](../KSVacuum/TensorClosure.lean) takes 55 elementary induction steps, including unused ranks. Its parameters are a common C, an exponent α, a bound Q for the assigned quadratic terms, and a function R of the rank and the bound on earlier entries.

## The diagonal

Each step supplies a parent map on roots, a real pitch and a linear substitution on the legs. The factor multiplying the sum over children is p/pʲ. The [composition identity](../KSVacuum/TensorComposition.lean) contracts the intermediate indices exactly. A [span](../KSVacuum/TensorLadder.lean) of steps uses the product of their pitches and the composition of their substitutions.

The input `Ladder.Uniform` asks for the following properties of every nonempty span, measured directly from child to ancestor.

* Its nominal pitch p is at least 2 and there are at most Cp³ descendants of each root.
* With D the child link distance, a row has absolute sum at most C(1+log p)(1+D)²/p². Weighting the row by the ancestor exponential increases this upper bound by a factor exp(αD/p).

[TensorLegs](../KSVacuum/TensorLegs.lean) places the largest weight on just one leg. [TensorRows](../KSVacuum/TensorRows.lean) absorbs the polynomial growth by the unused exponential. [TensorDecay](../KSVacuum/TensorDecay.lean) then proves the factor

    p⁴ / p^(j+2k) (1+log p)^k

up to a level-independent constant. [InteractionGeometric](../KSVacuum/InteractionGeometric.lean) bounds it by a constant times (3/4)ᵛ for v steps, except at (0,2). That entry is the separate input Q. The proof never multiplies a row-estimate constant once per step.

## The sources

[MarkedKernel](../KSVacuum/MarkedKernel.lean) retains an assignment of positions to labels, a diameter majorant, and a signed mass. A bound fixes any label and its location and sums the weighted absolute masses over the other choices. [Attaching](../KSVacuum/ConnectedBound.lean) two blocks at a shared position multiplies their bounds. Further identifications or cutoffs can be represented by a multiplier of modulus at most one. [Collecting external labels](../KSVacuum/ConnectedOutput.lean) sums over all internal assignments.

A differentiated earlier tensor is allowed polynomial multiplicities for the paths per coefficient and the possible roots per shell at fixed location. [CompressedBound](../KSVacuum/CompressedBound.lean) proves the diameter estimate at 2α under the bound 2D/p+C for the new diameter and pitch p ≥ 5. [LocalContractions](../KSVacuum/LocalContractions.lean) combines these inputs with chart kernels bounded at α. [LocalSources](../KSVacuum/LocalSources.lean) takes finite sums of the resulting connected expressions. A common bound on expression size gives the function R used in the induction.

## The single integration

[Hessian comparison](Hessians.md) supplies the quadratic chart, determinant correction and change of measure. The [regular integral](RegularIntegral.md) gives the product-ball loss, interpolation and labeled integration-by-parts identity. The [variance expansion](VarianceExpansion.md) derives a cubic polynomial by a separate argument with gradients and Laplacians. Its scalar error is linear in volume given the stated bounds on the transformed inputs.

## Physical inputs for iteration

[Composed minimizing circulations and the assigned quadratic bounds](UnequalGrids.md) enter the [stationary margin](FiberMargin.md). [The rooted expansion](RootedExpansion.md) now supplies the finite-grid derivatives and the Taylor estimates. [The countable tensor recursion](CoverRecursion.md) identifies each finite source by setting the current and all later entries to zero. [The physical uniform iteration](../KSVacuum/RootedJetGridUniform.lean) uses [comparisons of repeated grids](CoverKernels.md) and estimates at the identity. It assumes the initial list, compatible grids and the indicated period bounds. [Regular histories](RegularHistories.md) describes the passage to the restricted density.
