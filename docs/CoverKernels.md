# From cover kernels to finite traces

These estimates support the [coefficient construction in §5](../paper/prop3/expansion.tex). The distinction between summing over all images of a site and taking only the diagonal on the cover affects the scalar term at each step.

## Determinants

[Weighted absolute rows](../KSVacuum/CoverKernelRows.lean) bound a kernel on the cover after multiplication by an exponential of distance. [Compatible products](../KSVacuum/CoverKernelPeriod.lean) descend to ordinary finite matrix products. The [coercivity hypothesis](../KSVacuum/CoverKernelCoercive.lean) includes a lower bound on finite-support vectors. [Positive inverse roots](../KSVacuum/CoverKernelRoot.lean) and [logarithms](../KSVacuum/CoverKernelLog.lean) are constructed with estimates independent of the compatible quotient.

For a cover Hessian $A$ and correction $B$, write $H$ for the finite image of $A$ and $N=\sqrt H+B_{\rm per}$. [Coercive.chart](../KSVacuum/CoverKernelChart.lean) assumes the weighted bound for $B$, smallness of its product with the inverse-root bound, compatibility of both kernels and symmetry of $H$. It constructs **one** kernel $J$ before quantifying over the finite quotients. Its periodized diagonal is exactly the assigned logarithmic term. For a quotient with $d$ labels and separation $P$, the fundamental diagonal sum satisfies

\[
  \left|\log|\det N|-\sum_{i=1}^d J(\tilde i,\tilde i)\right|
     \le d C e^{-\mu P}.
\]

The proof combines [the additive perturbation series](../KSVacuum/CoverKernelCorrection.lean) with [the finite diagonal identity](../KSVacuum/CoverKernelDiagonalLog.lean). The constants in the statement record the row estimates and the loss of decay.

## Repeated grids and connected contributions

[The mesh construction](../KSVacuum/CoverKernelMesh.lean) specializes the geometry to lifted scalar labels over a rectangular torus. [Tiled coercivity](../KSVacuum/CoverKernelTower.lean) transfers uniform lower bounds on growing repeats to finite-support vectors. [The local action theorem](../KSVacuum/CoverKernelLocalGap.lean) treats Hessians obtained from finite sets of occurrences. [Periodization of series](../KSVacuum/CoverKernelSeriesAction.lean) applies to actions with summable bounds through the required derivative orders. [Stationary and inverse derivatives](../KSVacuum/CoverKernelRepeatedJets.lean) commute with repetition under the corresponding family hypotheses.

For a connected contribution, the tree constraints fix lifts after one root is chosen. [Additional identifications](../KSVacuum/CoverKernelSurplus.lean) can change the value only along a path reaching a different sheet. [The resulting scalar comparison](../KSVacuum/CoverKernelScalar.lean) costs at most the number of labels times an exponentially decreasing bound in the shortest period. [The spacing estimates](../KSVacuum/CoverKernelRate.lean) allow the extra factor $1/z$ when the exponential is at most $z^5$.

## Repeated physical meshes

[Repetition of the stationary equations](../KSVacuum/VarianceSymmetryStationary.lean) and [transport of Hessian rows](../KSVacuum/VarianceRootDeckRows.lean) connect the comparison to the physical integrands. For periodic inputs, [the classical value](../KSVacuum/VarianceSymmetryReplicatedValue.lean) repeats exactly. [MeshTiling.first_order](../KSVacuum/CoverKernelOrderPhysical.lean) bounds the first-order difference at each lifted root by a uniform constant times an exponential in the negative window radius.

[Mesh.uniform_replica](../KSVacuum/VarianceSymmetryPhysicalCover.lean) gives the action comparison using limits of extracted entries and scalars on larger periods, assuming [ReplicaValues](../KSVacuum/VarianceSymmetryComparison.lean). This hypothesis compares the original period to larger ones and also compares nested repetitions. The higher positive orders still require corresponding physical estimates. The [tensor recursion](CoverRecursion.md) explains the remaining uniformity requirements.
