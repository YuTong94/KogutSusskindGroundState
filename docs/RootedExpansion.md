# The rooted one-step expansion

This is the Lean proof map for the end of §4 and the start of §5 of the [revised Proposition 3 argument](../paper/archive/2026-12-30/prop3/expansion.tex). Let $N,M,T$ be child periods, $n,m,l$ be parent periods, $k$ the blocking ratio and $z>0$ the child spacing. A root specifies the site to which a local contribution is assigned.

## Uniform error for three integrals

[Mesh.uniform_rooted_expansion](../KSVacuum/VarianceRootUniform.lean) chooses one sufficiently small spacing range given a window, positive decay, cover and curvature parameters, the amplitude bound and the ratio condition. The quantifiers over the two meshes occur **inside** this spacing range. At each step one needs the grid and cover hypotheses in §3, enough room for the spacing-dependent margin, admissible tensors with classical colour symmetry, a response and a parent satisfying the roundness test at spacing $kz$.

For each parent $v$ define

\[
 H_v(z)=A_v/z-\frac{d_v}{2}\log(2\pi z)+P_v(z).
\]

Here $A_v$ is the assigned classical value, $d_v$ counts free real variables located at $v$, and $P_v$ is cubic in $z$. [The exact sum](../KSVacuum/VarianceRootParent.lean) includes the full Gaussian normalization with $\sum_v d_v=6(NMT-nml)$. Write $F$ for the regular mass and $Z$ for the box integral in the [rectangular estimate](VarianceExpansion.md#the-two-physical-integrals). The mass is finite and both quantities are positive. The two absolute errors for $-\log F$ and $-\log Z$ against $\sum_v H_v(z)$ are at most $C NMT z^4$. The logarithmic Gaussian correction against $\sum_v P_v(z)$ has the same bound. The estimate is on the **total** error. Assigning a contribution to each parent does not imply a pointwise bound for a density of the error.

## Classical value along the stationary path

[Continuity of the minimum point](../KSVacuum/MinimumPathCompact.lean) follows from compactness and uniqueness. [The envelope formula](../KSVacuum/MinimumPathFormula.lean) bounds a difference quotient between evaluations at the two minimizers. [Mesh.stationary_value](../KSVacuum/RectHomotopyPath.lean) consequently writes the minimum as the quadratic action at the first stationary point plus the integral of the higher action at the stationary point for parameter $\sigma$ from zero to one. [Splitting by child](../KSVacuum/RectHomotopyRoots.lean) and [gathering by parent](../KSVacuum/RectHomotopyCells.lean) gives $A_v$. This ordering retains the quadratic minimizer in the first term.

[The higher terms vanish at quadratic scale](../KSVacuum/RectHomotopyQuadratic.lean). The limiting variation is the compatible linear minimum. [The nested cell identity](../KSVacuum/EllipticPeriodicFormIndividual.lean) and [the indexing of the pieces](../KSVacuum/RectHomotopyIndex.lean) handle the unequal spatial words and the sign of the time coordinate. For the [first and later grids](../KSVacuum/RectHomotopyTransition.lean), [GridStep.quadratic](../KSVacuum/RectHomotopyScale.lean) proves, separately at each parent,

\[
 \lim_{h\to 0,\ h\ne 0} k h^{-2} A_v(\exp(h Z))
   = Q'_v(\operatorname{Im} Z).
\]

Here $Q'_v$ uses the response for the next grid, summed over the three colours. The response exists and obeys the assigned cell estimates.

[Joint smoothness](../KSVacuum/RectHomotopyGraph.lean) is used on the open interpolation interval. [Differentiation of the integral](../KSVacuum/MinimumPathIntegral.lean) and [the grouped bound](../KSVacuum/RectHomotopyCost.lean) give uniform derivative costs for the classical row. [Mesh.classical_taylor](../KSVacuum/RectHomotopyTaylor.lean) bounds the degree-ten Taylor error at a window vector $X$ in the chart by $C_{11}\|X\|^{11}/11!$.

## Remaining rows and the finite list

[The physical split](../KSVacuum/VarianceRootChart.lean) assigns the lower interactions and the measure and chart terms to roots. [The contraction formula](../KSVacuum/VarianceRootExpansion.lean) tracks derivative slots. At output order $n+1$, the sum of input orders plus the number of Laplacians equals $n+1$. A parent derivative of order $b\le 10-2(n+1)$ leaves enough slots at every input of order $j$ to stay within $10-2j$. An input of order $n+1$ can occur only as a single direct term. [The jet recursion](../KSVacuum/VarianceRootJetRecursion.lean) and [identity for a fixed row](../KSVacuum/VarianceRootTransfer.lean) express the resulting dependence on lower rows.

[The finite tensors](../KSVacuum/VarianceSymmetryJets.lean) use derivatives divided by factorials and the scale factor $k/k^j$. [Colour symmetry](../KSVacuum/VarianceSymmetryIsotropy.lean) controls the linear term. [Mesh.finite_parent_logBox](../KSVacuum/VarianceSymmetryLogBox.lean) compares the logarithm to the rescaled action at spacing $kz$, with the scalar separated.

## One step on a finite grid

[The weighted estimate for the stationary point](../KSVacuum/RectHomotopyDisplacement.lean) controls changes far from the root. This gives [the exterior bound on the classical value](../KSVacuum/RectHomotopyExterior.lean). [The bound on the positive orders](../KSVacuum/VarianceRootExterior.lean) uses a comparison of the two charts and the contracted coefficient formula. [Profile costs](../KSVacuum/VarianceRootProfileCost.lean) bound the derivatives for Taylor's formula. [The quadratic window estimate](../KSVacuum/RectHomotopyGap.lean) controls the discrepancy with the next response.

[Mesh.uniform_grid](../KSVacuum/VarianceSymmetryGridActual.lean) puts these estimates together for small spacing, admissible input tensors with the two stated symmetries, consecutive grids satisfying the ratio condition, a sufficiently large torus and a parent field within the curvature threshold. It gives [GridExtraction](../KSVacuum/VarianceSymmetryGrid.lean) with explicit rates and costs. Both the restricted mass and the integral over the full box are positive. Their logarithms agree with the extracted scalar minus the new action up to a constant times $NMTz^4$. The new tensors have a decay estimate at a reduced exponent. Keeping one exponent independent of the number of steps is a separate part of [the cover recursion](CoverRecursion.md).
