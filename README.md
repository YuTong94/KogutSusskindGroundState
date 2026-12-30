# A Uniform Finite-Volume Spectral Gap for SU(2) Yang–Mills Theory in 2+1 Dimensions

[Read the paper (PDF)](paper/UniformGap.pdf) · [LaTeX source](paper/UniformGap.tex) · [How to cite](#how-to-cite) · [Lean proof inventory](docs/Progress.md) · [Paper and verification guide](paper/README.md) · [Pinned and unpinning gaps](docs/PinnedGap.md)

[Theorem 1, formalized in Lean](KSVacuum/PhysicalUniformGap.lean), states that **the spectral gap stays bounded away from zero as the lattice spacing tends to zero at fixed physical volume**. The result applies to the unmodified Kogut–Susskind Hamiltonian on a periodic square with continuous time and no cutoff on the link representations.

**Theorem 1.** Let $E_0$ and $E_1$ be the two lowest energies in the gauge-invariant Hilbert space, in units of $g^2$. Write $L$ for the side length, $N$ for the number of lattice intervals per side and $x=g^2L$. For each $0<x_0\le X<\infty$ there is a constant $\gamma(x_0,X)>0$ such that

$$
E_1(N,x)-E_0(N,x)\ge \gamma(x_0,X)
\qquad (N\ge 4\text{ even},\quad x_0\le x\le X).
$$

At fixed $g^2$ and $L$, the same lower bound $g^2\gamma(x,x)$ in physical energy units applies to every even lattice from $4\times4$ onward. The bound may deteriorate as $L$ grows. The theorem leaves open both convergence to a continuum theory and a mass gap in infinite volume.

The proof compares the gauge fields on two opposite slices of a Euclidean time circle. It first joins two independently drawn fields on a coarse lattice, then controls the cost of restoring the finer links. Sections 2–4 explain how this comparison gives a spectral gap. Sections 5–9 prove the short-distance estimates used in the comparison.

**Theorem 2** gives a [uniform gap along the preparation path](#the-pinned-gap-and-vacuum-preparation), including arbitrarily small positive boxes with the pin on. **Theorem 3** uses this gap to prepare the vacuum with gate complexity polynomial in $N$ and $\log(1/\varepsilon)$ at fixed polynomial-time computable $X=g^2L>0$. Lean checks the spectral results. Sections 14–16 give the circuit proof in prose.

## How to cite

Yu Tong. [*A Uniform Finite-Volume Spectral Gap for SU(2) Yang–Mills Theory in 2+1 Dimensions*](paper/UniformGap.pdf). Manuscript, 2026.

```bibtex
@misc{Tong2026UniformGap,
  author = {Tong, Yu},
  title  = {{A Uniform Finite-Volume Spectral Gap for SU(2) Yang--Mills Theory in 2+1 Dimensions}},
  year   = {2026},
  note   = {Manuscript},
  url    = {https://github.com/YuTong94/KogutSusskindGroundState/blob/main/paper/UniformGap.pdf}
}
```

If you cite the Lean formalization, include the commit you used. Run `git rev-parse HEAD` in your checkout to get its full identifier. The paper cites [proof revision `6d35c5e`](https://github.com/YuTong94/KogutSusskindGroundState/tree/6d35c5eaeecb4fc881ac6a1551f310dc5f74f6b8).

## Lean formalization

[**Physical.UniformGap.theorem_one**](KSVacuum/PhysicalUniformGap.lean) proves the displayed bound for the [gauge-invariant quadratic form](KSVacuum/PhysicalUniformForm.lean). Its only real hypotheses are $0<x_0$ and $x_0\le X$. [**fixed_volume**](KSVacuum/PhysicalUniformGap.lean) specializes it to a single $x>0$. The [proof guide](docs/UniformGap.md) gives the Lean statement, conventions and chain of estimates. The [reader’s check](paper/README.md#check-the-spectral-theorems-in-lean) expands the formula in Lean. The [kernel check record](docs/KernelChecks.md#uniform-finite-volume-gap) gives the exact revision, archive checksum and replay results.

The [matrix representation](KSVacuum/PhysicalUniformMatrix.lean) identifies the unit quaternions with the determinant-one unitary $2\times2$ matrices. It takes Haar probability to Haar probability and preserves the gauge action. The corollary `MatrixModel.matrix_gap` writes each plaquette energy using the matrix trace.

The [ordered eigenvalues](KSVacuum/PhysicalUniformSpectrum.lean) are counted with multiplicity. The [weak eigenvalue equations](KSVacuum/PhysicalUniformEigen.lean) and [complete Hilbert basis](KSVacuum/PhysicalUniformComplete.lean) use the invariant subspace for product Haar probability. The auxiliary pinning term vanishes at $u=0$. Dividing $\mathcal L_{x,0}$ by $x$ gives the Hamiltonian in equation (1.1). The [vacuum estimate](KSVacuum/PhysicalUniformVacuum.lean) bounds the squared distance to the ground-state line by the excess energy divided by the uniform gap.

The proof combines [short-time kernel estimates uniform in the spatial periods](docs/ShortTime.md#kernel-comparison), [reflection on unequal grids](docs/Reflection.md) and [two-band comparison](KSVacuum/RectNeumannWindow.lean). Sections 3 and 5–9 of the [paper](paper/UniformGap.pdf) give the regularity estimates. Some section numbers and module names in the inventory follow the [archived manuscripts](paper/archive/2026-12-30/README.md).

### From time slices to the spectral gap

* [`Balanced`](KSVacuum/Balanced.lean) and [`CompactTransfer`](KSVacuum/CompactTransfer.lean) turn a trace bound and a lower bound on the joint density of two slices into a gap estimate.
* [`PhysicalReference`](KSVacuum/PhysicalReference.lean) and [`CompactRange`](KSVacuum/CompactRange.lean) combine the two stopping scales and the comparison of the two time bands under the history hypotheses.
* [Neumann.weighted_covariance](KSVacuum/NeumannTemperature.lean) and [Neumann.lemma_four_pins](KSVacuum/NeumannPinned.lean) prove the [§4.1 box estimates](docs/Neumann.md) from Hessian and geometric hypotheses, including a uniform small-temperature threshold for every subset of pins.
* [Neumann.lemma_five](KSVacuum/NeumannPins.lean) bounds normalized marginal log ratios with arbitrary exterior pins. [Neumann.two_bands](KSVacuum/NeumannTwoBands.lean) and [Neumann.Chart.comparison](KSVacuum/NeumannChart.lean) prove the two-band measure comparison, including child restrictions and independent gauge readouts, from explicit local chart hypotheses.

### Constrained Maxwell fields

* [Flow.infinite_cells](KSVacuum/EllipticCoverEnergyFlowUniform.lean) proves the [positive cell, gradient and local trace estimates](docs/UnequalGrids.md#full-cover-gradient-and-trace) on the full cover. The trace allows arbitrary bounded inputs, and the gradient kernel allows polynomial growth.
* [Flow.infinite_paths](KSVacuum/EllipticCoverEnergyFlowPaths.lean) proves attainment and both circulation bounds (29) for [absolutely continuous paths on the full cover](docs/UnequalGrids.md#absolutely-continuous-paths-on-the-full-cover), with square-summable boundary data, direct readout and constant restored temporal density. The two words need no periods.
* [PeriodicGrid.Forms.finite_cells](KSVacuum/EllipticPeriodicFormUniform.lean) proves the [rectangular estimates](docs/UnequalGrids.md#rectangular-cell-forms) in (19) and (29), including the gradient kernel, local trace, normalization and linear connectors.
* [Uneven.Slab.Elliptic.finite_patterns](KSVacuum/EllipticPositiveCells.lean) proves the circulation bounds (29) and the [positive cell and trace estimates (19)](docs/UnequalGrids.md#positive-assignments-and-the-local-trace-bound) for [finite periodic square grids](docs/UnequalGrids.md#minimization-and-connectors) with unequal words. The proof covers absolutely continuous minimizing paths with constant temporal density on each slab and includes linear connectors.
* [Uneven.Slab.Elliptic.green_physical](KSVacuum/EllipticLocal.lean) proves the [local square estimate](docs/UnequalGrids.md#intermediate-scales) for the Green term of the magnetic trace. [The two differentiated quotients](KSVacuum/EllipticQuotients.lean) have uniform exponentially weighted row sums.
* [Uneven.Slab.patterns](KSVacuum/UnevenSaddle.lean) proves a uniform inverse and a constrained minimum for the linear slab problem on arbitrary periodic unequal grids. The [proof notes](docs/UnequalGrids.md) describe the right inverses and the use of the exact scalar average in the gauge equation.
* [Uneven.Slab.local_patterns](KSVacuum/SlabRows.lean) proves uniform exponential row and column sums for the minimum energy matrix in space and time and bounds the local square norm of the minimizing field. The proof uses a [positive resolvent expansion](docs/UnequalGrids.md#space-and-time-together) on the finite tori.

### Integration over finer lattices

* [Circle.split_law](KSVacuum/CircleSplit.lean), [Interval.internal_gradients](KSVacuum/IntervalSeam.lean), [Star.averaged_star](KSVacuum/StarOperator.lean), and [Cube.joint](KSVacuum/CubeLaw.lean) verify the time-circle volume convention, the twisted gradient kernel, the averaged star differential, and the joint Haar law of the forest.
* [Mesh.regular_pushforward](KSVacuum/RectFiberRegularIntegral.lean) gives the [rectangular fiber formula](docs/RectangularFiber.md) for all children below a positive pitch-dependent curvature bound. Lean verifies coverage, the normalized sine density and finite-range reconstruction.
* [Series.hessian_gap](KSVacuum/RectTensorHessian.lean) proves the classical Hessian lower bound at the identity for the full listed action. [Mesh.effective_decay](KSVacuum/RectHessianEffective.lean) gives [uniform marked estimates](docs/FiberHessian.md#marked-estimates) for free-coordinate derivatives of the corrected action on admitted backgrounds.
* [Mesh.minimum_classical and Mesh.minimum_effective](KSVacuum/RectVariationStationary.lean) give the [unique stationary point and local partition identity](docs/FiberHessian.md#small-curvature-parents) at small-curvature parents on sufficiently large rectangular tori. [The derivatives of both minima](docs/FiberHessian.md#dependence-on-the-parent) have uniform bounds and decay under exterior changes.
* [Mesh.Successor.interior](KSVacuum/RectMarginConclusion.lean) proves the [half-threshold plaquette margin and both ball inclusions](docs/FiberMargin.md) under the stated two-grid, tensor and scale hypotheses. The proof identifies the stationary differential with the constrained minimum and bounds its curl by a uniform multiple of (1 + log k)/k² times the parent curvature.
* [Mesh.uniform_margin](KSVacuum/RectMarginUniform.lean) chooses one spacing range for [the microscopic and subsequent steps](docs/FiberMargin.md#the-first-and-subsequent-steps). [Variance.Data.heat](KSVacuum/VarianceTheorem.lean) derives the cubic polynomial for the logarithmic integral. [Mesh.uniform_expansion](KSVacuum/RectBulkUniformSite.lean) applies the [variance expansion](docs/VarianceExpansion.md) to both rectangular integrals, including the spatial bounds for the inverse chart and the forward log determinant.
* [Mesh.uniform_rooted_expansion](KSVacuum/VarianceRootUniform.lean) gives a [sum over parent cells](docs/RootedExpansion.md) with error at most the child volume times a uniform constant times the fourth power of the spacing. [Mesh.GridStep.quadratic](KSVacuum/RectHomotopyScale.lean) identifies the leading quadratic form at each parent with the next cover response. [Mesh.uniform_grid](KSVacuum/VarianceSymmetryGridActual.lean) derives both finite one-step logarithm estimates on a sufficiently large grid.
* [Mesh.uniform_iteration](KSVacuum/RootedJetGridUniform.lean) chooses one decay exponent and coefficient bound for every compatible sequence of rectangular grids. It uses [the cover comparisons through order four](docs/CoverKernels.md) and [the triangular tensor recursion](docs/CoverRecursion.md). It assumes the initial list, a finite set of windows satisfying the ratio test, small final spacing and logarithmic lower bounds on the parent counts.
* [GridRun.Iterates.restricted](KSVacuum/RootedJetGridIteration.lean) gives the [unnormalized density on regular histories](docs/RegularHistories.md) with error at most a constant times the terminal volume times the fourth power of the spacing, given the initial density estimate. [RunPlan.total_linear](KSVacuum/CoverKernelRunLinear.lean) verifies linearity of the accumulated scalar in the temporal count under the stated comparison hypotheses.
* [Local.Ladder.from_sources](KSVacuum/LocalSources.lean) gives a bound uniform in the number of levels for the [triangular coefficient recursion](docs/LocalExpansion.md), under the stated lift and local source hypotheses.
* [Hessian.Comparison.regular_integral](KSVacuum/ConstrainedIntegration.lean) proves a normalized integral estimate on [finite cubes](docs/Hessians.md) from local convexity comparisons, a variation bound and an interior margin. [The regular-integral notes](docs/RegularIntegral.md) cover moments, integration by parts and the conditional fourth-order error.

## The pinned gap and vacuum preparation

**Lean proves both inequalities in [Theorem 2](paper/UniformGap.pdf).** Fix any sufficiently large power of two $m$ for the [specified smoothing](KSVacuum/Smoothing.lean). For each $X>0$, one $\gamma(m,X)>0$ works for every even $N\ge4$ on both legs of the path.

| Leg | Parameters | Lower bound in inverse side-length units |
| --- | --- | --- |
| Increase the box size with the pin on | $0<x\le X$, $u=1$ | $E_1-E_0\ge\gamma(m,X)$ |
| Remove the pin at the target size | $x=X$, $0\le u\le1$ | $E_1-E_0\ge\gamma(m,X)$ |

[FixedBox.theorem_one](KSVacuum/PhysicalPinnedGap.lean) gives the common bound. The [operator theorem](KSVacuum/PhysicalPinnedPath.lean) proves that the ground energy is simple and isolated in the full physical spectrum. The [spin representation](docs/PinnedGap.md#product-spins-and-the-operator-domain) gives the exact operator domain and the eigenvalue $j(j+1)$ for a single link Casimir. The [matrix theorem](KSVacuum/WeakMaxwellMatrixEndpoint.lean) uses SU(2) matrices on the links. For sufficiently small $x>0$ at full strength, the [explicit lower bound](KSVacuum/WeakGaussianAll.lean) is $\log(2)/41$. At $u=0$ the operator in these units is $xH_{N,x}$.

[Proof guide](docs/PinnedGap.md) · [Kernel checks](docs/KernelChecks.md#spin-representation-of-the-operator) · [Expanded Lean statement](paper/CheckPinnedGap.lean) · [Manuscript source](paper/UniformGap.tex) · [Archived proof notes](paper/archive/2026-12-30/Theorem1Audit.pdf)

**Theorem 3** starts with a Gaussian in tree coordinates, evolves in a finite spin space, and selects a register by estimating the energy of the unmodified endpoint. The trace distance is measured against the vacuum in the full Hilbert space after the measurement records are discarded. The uniform circuit family uses a fixed padding integer depending on $X$. The proof establishes its existence without computing a numerical value or requiring an energy or gap oracle.

### Additional results and historical notes

The conditional reductions and implementation estimates below have their own hypotheses. The [archive](paper/archive/2026-12-30/README.md) gives the source for the original numbering of the notes.

**Correction to the earlier manuscript.** The first-derivative estimate on page 20 of [the archived vacuum preparation draft](paper/archive/KS_vacuum.pdf) fails. The [schedule note](docs/Schedule.md) gives the counterexample and distinguishes operator speed from transitions out of the ground state. The SHA-256 of that draft is `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`.

* [Physical.small_count](KSVacuum/FiniteCount.lean) proves a physical gap of at least 7/10 in the weak-coupling region N < m²R(x)². The coupling threshold is uniform in N for fixed m ≥ 36.
* [Physical.thermal_path](KSVacuum/PhysicalThermalPath.lean) derives both path bounds from three terminal comparisons on [the constructed histories](KSVacuum/CoverKernelThermalPair.lean). [Physical.gaussian_layers](KSVacuum/PhysicalGaussianEndpoint.lean) provides the common Gaussian normalization used by all three.
* The earlier [Physical.spacetime_reduction](KSVacuum/SpacetimeReduction.lean) reduces the uniform gap inequalities and preparation to two sets of history and chart estimates on the [explicit microscopic spacetime measure](KSVacuum/MicroRing.lean). See [the proof inventory](docs/Progress.md) for the scope of those hypotheses.
* [TheoremOne.quantitative](KSVacuum/TheoremOneBound.lean) combines [the two endpoint densities and the explicit constants](docs/Progress.md#two-endpoint-densities-and-the-combined-gap) of §§3–4. The result is conditional on the microscopic estimates at the time-40 threshold and on the compact intervals.
* [Physical.fiber_reduction](KSVacuum/FiberReduction.lean) derives the common energy shift in the weak comparison from fixed-twist integral identities and [estimates on the time cover](docs/TimeCircle.md). It retains the compact-history input.
* [TheoremOne.forty_periods](KSVacuum/TheoremOneThreshold.lean) checks the revised time-40 rounding and connects the floor log(2)/41 to the physical weak-coupling inequalities. [Physical.eventual_floor](KSVacuum/WeakGaussianAll.lean) now gives this bound for all even side counts at sufficiently small positive coupling.

* [The link basis](docs/LinkBasis.md) uses the normalized Peter–Weyl coefficient in §14.2 of the paper. Lean verifies its completeness, Casimir eigenvalues, exact rational Haar moments and the [two-link realization of tree gauge](KSVacuum/PWDigits.lean). The [endpoint local sum](KSVacuum/EndpointLCU.lean) now uses explicit electric and plaquette blocks.
* [Physical.register_ground](KSVacuum/ScheduledGaussian.lean) proves that the digitized starting register after the one-link conversion is within 11/S⁷ of the physical ground vector up to phase. [Physical.padded_path](KSVacuum/AllInputs.lean) proves the [revised procedure](docs/Schedule.md#selection-after-discarding-the-records) for all allowed inputs with one fixed padding integer, assuming a uniform path gap for a dyadic m ≥ 36. Under the stated implementation tolerances the output succeeds with probability one and has operational trace distance ≤ 23ε/80. The implementation tolerances are explicit hypotheses of this result.
* [Physical.path_schedule](KSVacuum/ScheduleExistence.lean) gives a single [padded schedule with Taylor energy readout](docs/Schedule.md#controlled-times-and-one-schedule) under the path gap. `Physical.fiber_schedule` derives this schedule and both positive infima under the microscopic fiber and compact-history hypotheses.
* [Quadrature.Hopf.main_nodes](KSVacuum/HopfNodes.lean) proves the [explicit midpoint rule](docs/Schedule.md#explicit-midpoint-grid) with a one-link polar correction. Its tensor product meets the node tolerance for the full magnetic and winding potential.
* [Physical.Ramp.main_ramps](KSVacuum/MainCutoff.lean) verifies the revised adiabatic schedule under the physical path gap. [Simulation.scheduled_code_output](KSVacuum/CodeSchedule.lean) bounds the error for the two reflected ramps with one final validity test, given the node, input and gate error bounds. See [the schedule note](docs/Schedule.md#the-revised-main-proof).

## Build and verify

Use [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.37.1 toolchain. The Lake manifest locks mathlib and all transitive package revisions. No sibling repository is required. The commands are `lake exe cache get` followed by `bash verify.sh`. Use a process-group memory limit for each command.

On Linux hosts with a systemd user manager, the following wrapper applies a single memory budget to each command and all its children. Run one job at a time from the package root. On other hosts, use an equivalent group memory limit.

```bash
run_lean_limited() {
  systemd-run --user --scope --collect --unit=lean-build \
    -p MemoryHigh=16G -p MemoryMax=24G -p MemorySwapMax=0 "$@"
}

run_lean_limited lake exe cache get &&
  run_lean_limited bash verify.sh
```

To check one module separately, query its imports before building.

```bash
lake --no-build query +KSVacuum.PhysicalPinnedPath:transImports >/dev/null &&
  run_lean_limited lake --fail-fast build +KSVacuum.PhysicalPinnedPath
```

Use the same wrapper for each export and replay below. The verification script checks the source import graph, builds every local module with warnings as errors, checks the root imports, scans the proof sources for placeholders, checks the three [manuscript examples](paper/README.md#check-the-spectral-theorems-in-lean), audits axiom dependencies, and replays compiled project declarations in a new Lean kernel environment containing only the external imports.

## Cross-checks

These commands export proof terms together with their dependency closure. Run them in an unchanged checkout after the build. The proof archive alone takes about 1.3 GB. Use a fresh directory on disk for each run. This example uses the memory wrapper above.

```bash
(
  set -e
  mkdir -p .verify
  work=$(mktemp -d "$PWD/.verify/export.XXXXXXXX")
  run_lean_limited bash tools/cross-check/export.sh "$work/run"
  for checker in lean official nanoda con-ron con-leche paranoid; do
    run_lean_limited bash tools/cross-check/check.sh "$work/run" "$checker"
  done
)
```

Each driver includes a valid proof and an intentionally ill-typed control. The strict Lean replay compares the exported project manifest and the three permitted axiom types. The default library has no extra logical axioms. The kernel checks cover the Lean statements, including any explicit hypotheses in their types.

For a separate replay of the local compiled declarations, run `run_lean_limited bash tools/lean4lean.sh` after verification. This builds the included [Lean4Lean implementation](third_party/lean4lean/README.md) and runs it with only external declarations preloaded.

[Kernel check records](docs/KernelChecks.md) · [Source and attribution notes](docs/Sources.md)
