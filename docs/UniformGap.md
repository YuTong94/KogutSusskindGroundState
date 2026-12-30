# Uniform finite-volume gap

[Theorem 1](../paper/UniformGap.pdf) concerns the unmodified Hamiltonian in units of $g^2$. The [separate proof guide for Theorem 2](PinnedGap.md) follows the preparation path in inverse side-length units.

[Theorem 1 of UniformGap](../paper/UniformGap.tex) is formalized in [PhysicalUniformGap.lean](../KSVacuum/PhysicalUniformGap.lean). In the namespace `KSVacuum.Physical.UniformGap` the statement is

```lean
theorem theorem_one {x₀ X : ℝ} (hx₀ : 0 < x₀) (_hX : x₀ ≤ X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X, γ ≤ E₁ N x - E₀ N x
```

The quantifier over $\gamma$ precedes both $N$ and $x$. The instance `NeZero N` supplies the nonzero periods used in the definitions. It follows from $4\le N$. Taking $X=x_0$ gives `fixed_volume`. The bound can depend on both endpoints. It does not assert convergence as $N$ grows, an infinite-volume mass gap, or a positive infimum as $x_0$ tends to zero.

## The energies

[Configurations](../KSVacuum/Configurations.lean) uses unit quaternions for SU(2), one variable per positively oriented link and product Haar probability. The [form domain](../KSVacuum/FormDomain.lean) requires invariance under every site gauge transformation and strong $L^2$ derivatives along each of the three translation generators on each link. In the paper's units $a=x/N$, [quadratic](../KSVacuum/PhysicalUniformForm.lean) evaluates

$$
Q(v)=\tfrac12\sum_i\|\partial_i v\|_2^2+
  \frac{2}{a^2}\int\sum_{p}(2-\operatorname{tr}U_p)\,|v(U)|^2\,d\Pi(U).
$$

The [translation curves](../KSVacuum/Derivative.lean) use $\exp(t e_i/2)$ for a unit imaginary quaternion $e_i$. The [plaquette and trace definitions](../KSVacuum/Potential.lean) use conjugation on reversed links and $\operatorname{tr}q=2\operatorname{Re}q$. There is one plaquette per site. The proof of `quadratic_eq` sets the pin strength to zero and divides the [path Hamiltonian form](../KSVacuum/Hamiltonian.lean) by $x$. This removes the auxiliary blocking ratio.

[Variational.first and second](../KSVacuum/VariationalGap.lean) take the optimal lower bounds on the whole form domain and after excluding one direction. [The spectral expansion](../KSVacuum/PhysicalUniformSpectrum.lean) identifies them with levels zero and one of the ordered spectrum, including multiplicities. [resolution](../KSVacuum/PhysicalUniformEigen.lean) gives the weak eigenvalue equation against every vector in the form domain. [Resolution.basis](../KSVacuum/PhysicalUniformComplete.lean) gives a Hilbert basis of the entire invariant space. Its completeness uses approximation by invariant polynomials.

For the same interval, [uniform_vacuum](../KSVacuum/PhysicalUniformVacuum.lean) gives a normalized ground vector $v$ at each $N,x$. Every form-domain vector $w$ satisfies

$$
\gamma \,\|w-\langle v,w\rangle v\|^2
\le Q(w)-E_0(N,x)\|w\|^2.
$$

In particular every minimizer belongs to the line spanned by $v$.

## Matrix conventions

[PhysicalUniformMatrix.lean](../KSVacuum/PhysicalUniformMatrix.lean) gives a topological group isomorphism from the unit quaternions to Mathlib's `Matrix.specialUnitaryGroup (Fin 2) ℂ`. It sends $q=a+bi+cj+dk$ to

$$
\begin{pmatrix}
a+bi & c+di \\
-c+di & a-bi
\end{pmatrix}.
$$

The proof of `onto` recovers the quaternion from the first row by equating the adjugate and the conjugate transpose. Theorems `haar_probability` and `product_law` transport the measure on a link and on a configuration. The theorem `gauge_action` checks multiplication at the two ends of each link. The equality `loop_trace` uses both reversed links in the spatial plaquette. Finally, `matrix_quadratic` identifies the two forms on the same domain, and `matrix_gap` proves the lower bound for the form with the ordinary matrix trace. The states and kinetic derivatives in this corollary use unit quaternion coordinates. The [matrix formulation of the preparation path](PinnedGap.md#matrix-coordinates) also transports the Hilbert space, the kinetic derivatives and the gauge condition. Its [zero-strength identity](../KSVacuum/WeakMaxwellMatrixSpectrum.lean) relates the two energy units.

## How the uniform bound is obtained

1. [Short time](ShortTime.md) controls the logarithmic error per link by a constant times $a^4$ over a common small-spacing range. [physical_roots](../KSVacuum/MicroLocalRootBounds.lean) bounds the classical action and four transport terms. [physical_parameters](../KSVacuum/MicroLocalRanges.lean) chooses constants for every sufficiently small positive time ratio and then every sufficiently large blocking ratio.
2. [Reflection on unequal grids](Reflection.md) controls discarded histories. [Clock.paired](../KSVacuum/RegularUpperCompactPair.lean) estimates the two unpinned traces at $2t/x$ and $4t/x$ with the same linear rate. [The two stopping scales](../KSVacuum/CompactSliceSample.lean) use a common microscopic sampling time.
3. [The band chart](../KSVacuum/CoarseFrameBandChart.lean) records the free coordinates and gauge variables needed to reconstruct the two bands. [The exterior derivative estimate](../KSVacuum/RectNeumannRemote.lean) controls changes in the forces. [The physical chart data](../KSVacuum/RectNeumannChart.lean) supply a common cube and the interior margins for the three parent laws. [The retained Gibbs comparison](../KSVacuum/RegularUpperGibbsComparison.lean) includes the regular-child restriction.
4. [window_bands](../KSVacuum/RectNeumannWindow.lean) proves the one-window estimate. [The finite family of windows](../KSVacuum/CoverKernelCompactFromWindows.lean) gives a uniform comparison across levels. [The compact reduction](../KSVacuum/CompactSliceReduction.lean) combines the trace bounds and the joint law of the two slices into a `BareCompact` witness. [The finite-count bound](../KSVacuum/BoxRange.lean) handles the remaining lattice sizes.
5. [uniform_pinned](../KSVacuum/MicroLocalCompact.lean) bounds the gap divided by $x$ for all $0\le u\le 1$ on the specified interval. In the same file, `dyadic_boxes` permits fixing a sufficiently large dyadic ratio before choosing the compact interval. [translated](../KSVacuum/PhysicalUniformBound.lean) takes $u=0$ and applies the spectral identification.

This route constructs the comparison it uses. The additional inputs of the earlier [spacetime reduction](../KSVacuum/SpacetimeReduction.lean) do not occur as hypotheses of `theorem_one`.

## Checking the statement

The [reader’s check](../paper/CheckUniformGap.lean) expands the domain, both variational levels, and the form directly in the statement of an example. This checks the order of the quantifiers, the gauge condition, the factors $1/2$ and $2/a^2$, the trace and the product measure by definitional equality. A separate example exhibits a complete spectral resolution with the same lower bound. See the [commands](../paper/README.md#the-unmodified-hamiltonian) and the [independent checks of the library](KernelChecks.md#uniform-finite-volume-gap).

After the [project verification](../README.md#build-and-verify), the following Lean commands inspect the statement and its logical dependencies.

```lean
import KSVacuum.PhysicalUniformGap

#check KSVacuum.Physical.UniformGap.theorem_one
#print axioms KSVacuum.Physical.UniformGap.theorem_one
#print axioms KSVacuum.Physical.UniformGap.fixed_volume
```

Both dependency reports list `propext`, `Classical.choice` and `Quot.sound`. A kernel check establishes the stated result for the Lean definitions. Comparing those definitions with the mathematical conventions of the manuscript is a separate review.
