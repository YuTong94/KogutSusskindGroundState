# Kogut–Susskind vacuum preparation in Lean

This repository tracks the formalization of [Vacuum preparation by pinning two smoothed holonomies](paper/KS_vacuum.pdf), the December 2026 research draft. The source PDF has SHA-256 `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`.

**Theorem 1 remains open in Lean.** The [proposed mathematical proof](paper/Theorem1Audit.pdf) uses the [regular-history argument for Proposition 3](paper/Proposition3Audit.pdf). The [verification map](paper/theorem1/README.md) links the LaTeX sections to the corresponding Lean statements and identifies which inputs still need proofs.

The [finite-volume spectral theorem](KSVacuum/PhysicalSpectrum.lean) and [positivity of the gap for each fixed volume](KSVacuum/GroundGap.lean) are proved in both sectors. [PW.finite_gap](KSVacuum/PWFiniteGap.lean) gives the [explicit time-20 bound](docs/Progress.md#explicit-finite-count-gap-in-theorem-1-4) from the updated proof. The [physical gap](KSVacuum/Hamiltonian.lean) uses the product Haar space and the gauge-invariant domain of the electric derivatives.

* [Physical.small_count](KSVacuum/FiniteCount.lean) proves a physical gap of at least 7/10 in the weak-coupling region N < m²R(x)². The coupling threshold is uniform in N for fixed m ≥ 36.
* [Physical.register_ground](KSVacuum/ScheduledGaussian.lean) proves that the digitized starting register after the one-link conversion is within 11/S⁷ of the physical ground vector up to phase. [Physical.padded_path](KSVacuum/AllInputs.lean) proves the [revised procedure](docs/Schedule.md#selection-after-discarding-the-records) for all allowed inputs with one fixed padding integer, assuming a uniform path gap for a dyadic m ≥ 36. Under the stated implementation tolerances the output succeeds with probability one and has operational trace distance ≤ 23ε/80. The uniform polynomial gate construction in the proof notes still needs formal verification.
* [The link basis](docs/LinkBasis.md) uses the normalized Peter–Weyl coefficient in §5. Lean verifies its completeness, Casimir eigenvalues, exact rational Haar moments and the [two-link realization of tree gauge](KSVacuum/PWDigits.lean). The [endpoint local sum](KSVacuum/EndpointLCU.lean) now uses explicit electric and plaquette blocks.
* [Physical.path_schedule](KSVacuum/ScheduleExistence.lean) gives a single [padded schedule with Taylor energy readout](docs/Schedule.md#controlled-times-and-one-schedule) under the path gap. `Physical.fiber_schedule` derives this schedule and both positive infima under the microscopic fiber and compact-history hypotheses.
* [Physical.spacetime_reduction](KSVacuum/SpacetimeReduction.lean) reduces the uniform gap inequalities and preparation to two sets of history and chart estimates on the [explicit microscopic spacetime measure](KSVacuum/MicroRing.lean). See [the proof inventory](docs/Progress.md) for the scope of those hypotheses.
* [TheoremOne.quantitative](KSVacuum/TheoremOneBound.lean) combines [the two endpoint densities and the explicit constants](docs/Progress.md#two-endpoint-densities-and-the-combined-gap) of §§3–4. The result is conditional on the microscopic estimates at the time-40 threshold and on the compact intervals.
* [Physical.fiber_reduction](KSVacuum/FiberReduction.lean) derives the common energy shift in the weak comparison from fixed-twist integral identities and [estimates on the time cover](docs/TimeCircle.md). It retains the compact-history input.
* [Neumann.weighted_covariance](KSVacuum/NeumannTemperature.lean) and [Neumann.lemma_four_pins](KSVacuum/NeumannPinned.lean) prove the [§4.1 box estimates](docs/Neumann.md) from Hessian and geometric hypotheses, including a uniform small-temperature threshold for every subset of pins.
* [Neumann.lemma_five](KSVacuum/NeumannPins.lean) bounds normalized marginal log ratios with arbitrary exterior pins. [Neumann.two_bands](KSVacuum/NeumannTwoBands.lean) and [Neumann.Chart.comparison](KSVacuum/NeumannChart.lean) prove the two-band measure comparison, including child restrictions and independent gauge readouts, from explicit local chart hypotheses.
* [Quadrature.Hopf.main_nodes](KSVacuum/HopfNodes.lean) proves the [explicit midpoint rule](docs/Schedule.md#explicit-midpoint-grid) with a one-link polar correction. Its tensor product meets the node tolerance for the full magnetic and winding potential.
* [Physical.Ramp.main_ramps](KSVacuum/MainCutoff.lean) verifies the revised adiabatic schedule under the physical path gap. [Simulation.scheduled_code_output](KSVacuum/CodeSchedule.lean) bounds the error for the two reflected ramps with one final validity test, given the node, input and gate error bounds. See [the schedule note](docs/Schedule.md#the-revised-main-proof).
* [TheoremOne.forty_periods](KSVacuum/TheoremOneThreshold.lean) checks the revised time-40 rounding and connects the floor log(2)/41 to the physical weak-coupling inequalities. The all-count result requires the microscopic input at this threshold.
* [Mesh.regular_pushforward](KSVacuum/RectFiberRegularIntegral.lean) gives the [rectangular fiber formula](docs/RectangularFiber.md) for all children below a positive pitch-dependent curvature bound. Lean verifies coverage, the normalized sine density and finite-range reconstruction.
* [Series.hessian_gap](KSVacuum/RectTensorHessian.lean) proves the classical Hessian lower bound at the identity for the full listed action. [Mesh.effective_decay](KSVacuum/RectHessianEffective.lean) gives [uniform marked estimates](docs/FiberHessian.md#marked-estimates) for free-coordinate derivatives of the corrected action on admitted backgrounds.
* [Mesh.minimum_classical and Mesh.minimum_effective](KSVacuum/RectVariationStationary.lean) give the [unique stationary point and local partition identity](docs/FiberHessian.md#small-curvature-parents) at small-curvature parents on sufficiently large rectangular tori. [The derivatives of both minima](docs/FiberHessian.md#dependence-on-the-parent) have uniform bounds and decay under exterior changes.
* [Mesh.Successor.interior](KSVacuum/RectMarginConclusion.lean) proves the [half-threshold plaquette margin and both ball inclusions](docs/FiberMargin.md) under the stated two-grid, tensor and scale hypotheses. The proof identifies the stationary differential with the constrained minimum and bounds its curl by a uniform multiple of (1 + log k)/k² times the parent curvature.
* [Mesh.uniform_margin](KSVacuum/RectMarginUniform.lean) chooses one spacing range for [the microscopic and subsequent steps](docs/FiberMargin.md#the-first-and-subsequent-steps). [Variance.Data.heat](KSVacuum/VarianceTheorem.lean) derives the cubic polynomial for the logarithmic integral. [Mesh.uniform_expansion](KSVacuum/RectBulkUniformSite.lean) applies the [variance expansion](docs/VarianceExpansion.md) to both rectangular integrals, including the spatial bounds for the inverse chart and the forward log determinant.
* [Mesh.uniform_rooted_expansion](KSVacuum/VarianceRootUniform.lean) gives a [sum over parent cells](docs/RootedExpansion.md) with error at most the child volume times a uniform constant times the fourth power of the spacing. [Mesh.GridStep.quadratic](KSVacuum/RectHomotopyScale.lean) identifies the leading quadratic form at each parent with the next cover response. [Mesh.uniform_grid](KSVacuum/VarianceSymmetryGridActual.lean) derives both finite one-step logarithm estimates on a sufficiently large grid.
* [Mesh.uniform_iteration](KSVacuum/RootedJetGridUniform.lean) chooses one decay exponent and coefficient bound for every compatible sequence of rectangular grids. It uses [the cover comparisons through order four](docs/CoverKernels.md) and [the triangular tensor recursion](docs/CoverRecursion.md). It assumes the initial list, a finite set of windows satisfying the ratio test, small final spacing and logarithmic lower bounds on the parent counts.
* [GridRun.Iterates.restricted](KSVacuum/RootedJetGridIteration.lean) gives the [unnormalized density on regular histories](docs/RegularHistories.md) with error at most a constant times the terminal volume times the fourth power of the spacing, given the initial density estimate. [RunPlan.total_linear](KSVacuum/CoverKernelRunLinear.lean) verifies linearity of the accumulated scalar in the temporal count under the stated comparison hypotheses.
* [Flow.infinite_cells](KSVacuum/EllipticCoverEnergyFlowUniform.lean) proves the [positive cell, gradient and local trace estimates](docs/UnequalGrids.md#full-cover-gradient-and-trace) on the full cover. The trace allows arbitrary bounded inputs, and the gradient kernel allows polynomial growth.
* [Flow.infinite_paths](KSVacuum/EllipticCoverEnergyFlowPaths.lean) proves attainment and both circulation bounds (29) for [absolutely continuous paths on the full cover](docs/UnequalGrids.md#absolutely-continuous-paths-on-the-full-cover), with square-summable boundary data, direct readout and constant restored temporal density. The two words need no periods.
* [PeriodicGrid.Forms.finite_cells](KSVacuum/EllipticPeriodicFormUniform.lean) proves the [rectangular estimates](docs/UnequalGrids.md#rectangular-cell-forms) in (19) and (29), including the gradient kernel, local trace, normalization and linear connectors.
* [Uneven.Slab.Elliptic.finite_patterns](KSVacuum/EllipticPositiveCells.lean) proves the circulation bounds (29) and the [positive cell and trace estimates (19)](docs/UnequalGrids.md#positive-assignments-and-the-local-trace-bound) for [finite periodic square grids](docs/UnequalGrids.md#minimization-and-connectors) with unequal words. The proof covers absolutely continuous minimizing paths with constant temporal density on each slab and includes linear connectors.
* [Uneven.Slab.Elliptic.green_physical](KSVacuum/EllipticLocal.lean) proves the [local square estimate](docs/UnequalGrids.md#intermediate-scales) for the Green term of the magnetic trace. [The two differentiated quotients](KSVacuum/EllipticQuotients.lean) have uniform exponentially weighted row sums.
* [Uneven.Slab.patterns](KSVacuum/UnevenSaddle.lean) proves a uniform inverse and a constrained minimum for the linear slab problem on arbitrary periodic unequal grids. The [proof notes](docs/UnequalGrids.md) describe the right inverses and the use of the exact scalar average in the gauge equation.
* [Uneven.Slab.local_patterns](KSVacuum/SlabRows.lean) proves uniform exponential row and column sums for the minimum energy matrix in space and time and bounds the local square norm of the minimizing field. The proof uses a [positive resolvent expansion](docs/UnequalGrids.md#space-and-time-together) on the finite tori.
* [Circle.split_law](KSVacuum/CircleSplit.lean), [Interval.internal_gradients](KSVacuum/IntervalSeam.lean), [Star.averaged_star](KSVacuum/StarOperator.lean), and [Cube.joint](KSVacuum/CubeLaw.lean) verify the time-circle volume convention, the twisted gradient kernel, the averaged star differential, and the joint Haar law of the forest.
* [Local.Ladder.from_sources](KSVacuum/LocalSources.lean) gives a bound uniform in the number of levels for the [triangular coefficient recursion](docs/LocalExpansion.md), under the stated lift and local source hypotheses.
* [Hessian.Comparison.regular_integral](KSVacuum/ConstrainedIntegration.lean) proves a normalized integral estimate on [finite cubes](docs/Hessians.md) from local convexity comparisons, a variation bound and an interior margin. [The regular-integral notes](docs/RegularIntegral.md) cover moments, integration by parts and the conditional fourth-order error.

**A verified issue in the draft** affects the stated first-derivative estimate on page 20. See [the schedule note](docs/Schedule.md) for the counterexample and the distinction between operator speed and transitions out of the ground state.

## Build and verify

Use [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.37.1 toolchain. The Lake manifest locks mathlib and all transitive package revisions. No sibling repository is required.

```sh
lake exe cache get
bash verify.sh
```

On Linux hosts with a systemd user manager, the following wrapper applies a single memory budget to each command and all its children. Run one job at a time from the package root. For a single module, check the source imports before building.

```bash
run_lean_limited() {
  systemd-run --user --scope --collect --unit=lean-build \
    -p MemoryHigh=16G -p MemoryMax=24G -p MemorySwapMax=0 "$@"
}
lake --no-build query +KSVacuum.VarianceRootUniform:transImports >/dev/null &&
  run_lean_limited lake --fail-fast build +KSVacuum.VarianceRootUniform
run_lean_limited bash verify.sh
```

Use the same wrapper for each export and replay below. The verification script checks the source import graph, builds every local module with warnings as errors, checks the root imports, scans the proof sources for placeholders, audits axiom dependencies, and replays compiled project declarations in a new Lean kernel environment containing only the external imports.

## Cross-checks

The following commands export proof terms together with their dependency closure. Run them in an unchanged checkout after the build. Use a new destination for each export.

```sh
work=$(mktemp -d)
bash tools/cross-check/export.sh "$work/run"
bash tools/cross-check/check.sh "$work/run" lean
bash tools/cross-check/check.sh "$work/run" official
bash tools/cross-check/check.sh "$work/run" nanoda
bash tools/cross-check/check.sh "$work/run" con-ron
bash tools/cross-check/check.sh "$work/run" con-leche
bash tools/cross-check/check.sh "$work/run" paranoid
```

Each driver includes a valid proof and an intentionally ill-typed control. The strict Lean replay compares the exported project manifest and the three permitted axiom types. The default library has no extra logical axioms. The kernel checks cover the Lean statements, including any explicit hypotheses in their types.

For a separate replay of the local compiled declarations, run `bash tools/lean4lean.sh` after `bash verify.sh`. This builds the included [Lean4Lean implementation](third_party/lean4lean/README.md) and runs it with only external declarations preloaded.

[Kernel check records](docs/KernelChecks.md) · [Source and attribution notes](docs/Sources.md)
