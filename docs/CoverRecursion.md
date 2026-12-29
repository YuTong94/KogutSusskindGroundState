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

## Remaining estimates

This last deduction is conditional. It requires identifying the limiting rows for the physical grids, proving the stated estimates for every span, and controlling the sources at a common exponent. [The comparisons of repeated meshes](CoverKernels.md) also enter the passage from finite integrals to the cover action.
