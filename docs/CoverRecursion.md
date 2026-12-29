# The tensor recursion in Proposition 3

Sections 5 and 10.2 of [the revised proof](../paper/prop3/README.md) use a triangular system. [The finite grid estimate](RootedExpansion.md) produces a new action at one scale. Its exponent can decrease. A uniform argument needs to track how each tensor travels across many scales.

## The diagonal term in the actual action

At variance order $j$ the retained degrees are $2\le r\le 10-2j$, with the classical quadratic term handled separately. The order of computation is $11j+r$. Write $G_{<}$ for the input list with the current and all later entries set to zero. Let $A_L$ denote the finite extraction with window depth $L$. For admissible inputs satisfying the classical and slot symmetries and the indicated periodicity, [Mesh.transfer_recursion](../KSVacuum/RootedJetPhysical.lean) proves

$$
 A_L(G)_{j,r}(v,q) =
 \frac{k}{k^j}\sum_{x\in C(v)}
 \sum_I G_{j,r}(x,I)\prod_{a=1}^{r}R_L(x,I_a,q_a)
 + A_L(G_{<})_{j,r}(v,q).
$$

Here $C(v)$ is the [integer cell of child roots](../KSVacuum/RootedJetFibres.lean) over the lifted parent $v$. Its projection to the finite mesh is bijective, including for a cell crossing a period boundary. The slots $I_a$ range over all lattice edge and colour labels. [The row](../KSVacuum/RootedJetLift.lean) reads the linear minimizing field in the tree chart at $x$ for a boxed input direction at the parent.

* [Stationary jet comparison](../KSVacuum/RootedJetStationary.lean) follows by differentiating the stationarity equation and cancelling the invertible derivative. [The application to the minimizing graph](../KSVacuum/RootedJetSaddle.lean) keeps the nuisance terms at strictly lower rank.
* [The classical comparison](../KSVacuum/RootedJetAverage.lean) integrates the rooted homotopy. It uses stationarity of the total energy. [The positive-order comparison](../KSVacuum/VarianceRootJetDifference.lean) isolates the unique term with the same order.
* [Termwise differentiation](../KSVacuum/RootedJetExchange.lean), [the circulation formula](../KSVacuum/RootedJetCirculation.lean) and [slot symmetry](../KSVacuum/RootedJetPermutation.lean) turn the mixed Taylor jet divided by $r!$ into the displayed product. [The finite step](../KSVacuum/RootedJetStep.lean) precedes the reindexing by lifted cells.

## Composing without a cutoff on intermediate slots

[CoverTransfer](../KSVacuum/RootedJetTransfer.lean) records the pitch, parent map, finite child fibres and real circulation rows. [SlotRows](../KSVacuum/RootedJetSlotRows.lean) tests absolute sums on arbitrary finite subsets of target slots. At pitch $p$ the bound for a slot at distance $d$ from its child root is $C(1+\log p)(1+d)^2/p^2$. The bound for sums weighted by the exponential of the target distance has the extra factor $\exp(\alpha d/p)$.

[Absolute summability](../KSVacuum/RootedJetFubini.lean) justifies the exchange of sums in [composition](../KSVacuum/RootedJetCompose.lean). [Passage to a limit](../KSVacuum/RootedJetPassage.lean) takes a pointwise limit of rows with uniform quadratic growth and eventually fixed cells. The physical finite rows have [the required growth bound](../KSVacuum/RootedJetPhysical.lean).

Given the two row estimates for every composed span, [the source formula](../KSVacuum/RootedJetSources.lean) sums the transported contributions using a geometric majorant with ratio $3/4$. [RankStep.admissible](../KSVacuum/RootedJetRank.lean) then gives a bound independent of the number of scales. To estimate the source at each rank it assumes only a bound for the earlier inputs.

## Physical rows on every span

The argument uses finite replicas with the same nested periods at each level. [The response tower](../KSVacuum/RootedJetResponseTower.lean) records a minimizing linear lift on each replica. The [curl bound](../KSVacuum/CoverKernelSpanBound.lean) applies to a chain of these lifts at the product pitch $p$. To bound an absolute row sum on a finite set of parent slots, [probe with the signs](../KSVacuum/RootedJetProbe.lean) of those entries. The second probe also inserts the exponential weight. [The plaquette filling](../KSVacuum/RootedJetPlaquette.lean) and [the curl estimate for the reading](../KSVacuum/RootedJetCurlRow.lean) give [both bounds on the row](../KSVacuum/RootedJetSharpRows.lean).

At an intermediate root, taking tree coordinates changes the field by a gradient. [The differential on pure gauges](../KSVacuum/RootedJetGradient.lean) lets the next reading ignore this change. Truncating the tree directions additionally leaves [an exponentially small error](../KSVacuum/RootedJetJoined.lean). A [uniform tail estimate](../KSVacuum/RootedJetRowTail.lean) justifies taking the limit when both matrices vary. [LiftTower.combine_limit](../KSVacuum/RootedJetCombineLimit.lean) therefore identifies the composed row with the limit for the actual composite lift.

[GridStep.extendSpan](../KSVacuum/RootedJetSpanNext.lean) adds a compatible step, allowing a change of pitch. [The descendant count](../KSVacuum/CoverKernelSpanStrips.lean) is at most $9p^3$. Together these give [GridRun.uniform](../KSVacuum/RootedJetGridSpan.lean) for every nonempty interval of steps, with a single constant.

## Sources at one exponent

[The flat Hessian comparison](../KSVacuum/VarianceRootLabelledGreen.lean) supplies an inverse estimate whose rate is independent of the bound on the higher tensors. [The labelled derivatives of the chart](../KSVacuum/VarianceRootLabelledInputs.lean) and [the rooted contractions](../KSVacuum/VarianceRootLabelledPhysicalLayers.lean) lead to [Mesh.rescaledJets_fixed](../KSVacuum/VarianceRootLabelledFixed.lean) for all listed pairs. This estimate concerns derivatives at the identity. The estimates at general backgrounds still use their own smaller rates.

There are two bounds in the induction. The full chart uses a fixed budget $A$. The earlier entries may be bounded by $H$ at the current rank. [Eventual equality on replicas](../KSVacuum/CoverKernelCutoffCover.lean) proves that the extracted coefficients are unchanged when the chart is rebuilt with $H$, provided the same input satisfies both bounds. The replicas eventually have room for both constructions. [GridMove.fixed_output](../KSVacuum/RootedJetGridFixed.lean) uses this equality to price the source in terms of $H$ alone. Thus the cap can be chosen before any estimate for the full list at the next level.

The [averaged output](CoverKernels.md#time-translation) satisfies [the triangular equation](../KSVacuum/RootedJetGridEquation.lean) because the diagonal term already has period one in time. [GridRun.valid](../KSVacuum/RootedJetGridBudget.lean) applies rank induction to each prefix. [Mesh.uniform_iteration](../KSVacuum/RootedJetGridUniform.lean) chooses one rate and cap for a finite family of allowed windows. The [regular history proof](RegularHistories.md) explains the initial conditions and the resulting error bound.
