# Regular rectangular histories

This proof map follows [the local expansion](../paper/archive/2026-12-30/prop3/expansion.tex), [the density estimates](../paper/archive/2026-12-30/prop3/tails.tex) and [the assembly of Proposition 3](../paper/archive/2026-12-30/prop3/assembly.tex). The same iteration and restricted density appear in §§7–8 of [the finite-volume gap paper](../paper/UniformGap.pdf).

## Uniform iteration

[Mesh.uniform_iteration](../KSVacuum/RootedJetGridUniform.lean) has the following order of choices.

1. Fix positive grid constants $B,\beta$, a finite set of windows satisfying the ratio test, and an input coefficient bound $D$ at some rate $\tau>0$. [The standard choice](../KSVacuum/RootedJetGridWindows.lean) includes every pitch from $m$ through $m^2$. [The ratio test](../KSVacuum/RootedJetGridSpacing.lean) holds for these windows for sufficiently large $m$ under the elliptic rate hypothesis.
2. Choose $0<\alpha\le\tau$ and a cap $A\ge0$. Neither depends on the grid counts, the number of steps, the fields or the regularity multiplier. The [cover recursion](CoverRecursion.md) supplies the common bound on all retained entries other than the assigned quadratic form.
3. Fix $\rho>0$. Take the final spacing sufficiently small. For each step at spacing $z_i$, require all three parent counts to exceed $L\log(1/z_i)$ with [one $L$ determined by the windows and the preceding choices](../KSVacuum/RootedJetGridRoom.lean).
4. Start with a list satisfying the input bound and [the colour, permutation and one-layer periodicity hypotheses](../KSVacuum/RootedJetGridInvariant.lean). The theorem applies to any [compatible run](../KSVacuum/RootedJetGridRun.lean) using those windows and positive spacings $z_{i+1}=k_i z_i$.

The conclusion [GridRun.Iterates](../KSVacuum/RootedJetGridIteration.lean) gives the window sizes, symmetry and coefficient estimates at every level, and the one-step comparisons for both the restricted mass and the full integration cube. The [actual updates](../KSVacuum/RootedJetGridRun.lean) use parity-averaged cover tensors, a separate scalar and the next assigned quadratic form.

## Counts and time periods

[RunPlan.run](../KSVacuum/CoverKernelRunActual.lean) constructs the unequal first mesh and subsequent uniform meshes. For first pitch $n$, later pitch $m$ and $j$ later steps, the microscopic temporal count is $l n m^j$. The spatial counts after the first step are $q m^j$ in each direction. [The prefix construction](../KSVacuum/CoverKernelRunPrefix.lean) permits an earlier stopping level. The rectangular setup only needs the indicated parity and positivity conditions on the terminal counts.

[RunPlan.same_lists](../KSVacuum/CoverKernelRunLists.lean) compares runs with the same spatial grids, list and spacings and different temporal counts. It assumes a valid list on one run and enough space for the windows on both. If the initial scalar is $R$ times the initial temporal count, [RunPlan.total_linear](../KSVacuum/CoverKernelRunLinear.lean) gives an accumulated scalar proportional to the retained temporal count with the same proportionality constant on both runs.

## Restricted density

Let $\phi$ be a measurable initial density with respect to product Haar probability. Suppose it is finite and positive on the regular initial set, with
$$
 \left|\log\phi-(R-S_0)\right|\le H v_0 z_0^4,\qquad H\ge0,
$$
where $v_i$ is the site count and $S_i$ is the action from the list at level $i$. [The event of passing through level $i$](../KSVacuum/VarianceSymmetryHistoryRun.lean) tests every field obtained by exact blocking, including both endpoints. [Iterates.pushforward](../KSVacuum/RootedJetGridIteration.lean) identifies the pushforward of the restricted initial measure with the recursively constructed density $p_i$ against terminal Haar probability. Its total mass is retained.

[Iterates.restricted](../KSVacuum/RootedJetGridIteration.lean) gives a Borel version of $p_i$ that vanishes off the regular set and is finite and positive on it. On that set [the logarithm](../KSVacuum/VarianceSymmetryHistoryLog.lean) satisfies
$$
 \left|\log p_i-\left(R+\sum_{a<i}s_a-S_i\right)\right|
 \le 4(H+W)v_i z_i^4,
$$
where $s_a$ are the extracted scalars and $W$ is [a common bound on the error constants](../KSVacuum/RootedJetGridCharges.lean). The proof uses [the comparison $v_j z_j^3\le4v_i z_i^3$](../KSVacuum/RootedJetGridVolume.lean) and [the sum $\sum_{j<i}z_j\le z_i$](../KSVacuum/RootedJetGridGeometric.lean). At spacing $z_i\le1$ [the action estimate](../KSVacuum/VarianceSymmetryTerminal.lean) permits keeping only the assigned quadratic term divided by $z_i$, with additional error bounded by a uniform constant times $v_i z_i^{47/100}$.

## Scope

The result assumes the initial action and its pointwise approximation. [The one-link character calculation](../KSVacuum/MicroHeatCharacter.lean) gives [a continuous spectral kernel](../KSVacuum/MicroHeatSpectral.lean) for positive times, including agreement with the free link at time 20. The [short-time estimates](ShortTime.md) and [reflection estimates](Reflection.md) supply the microscopic comparisons. The guides to the [unmodified gap](UniformGap.md) and [preparation path](PinnedGap.md) explain how the proof reaches the two uniform spectral theorems. Sections 3–9 of [the paper](../paper/UniformGap.pdf) give the regular-history argument.
