# A correction to the first-ramp estimate

Section 15 of [the current paper](../paper/UniformGap.pdf) bounds the full first derivative by $O_X(S^{474})$ and uses time $S^{1000}$ per ramp. Section 16 proves the energy selection guarantee for the output after discarding the records. The rest of this note traces those choices and the related Lean estimates.

The relevant passages are §7.3 on page 18 and §7.4 on page 20 of the [archived draft](../paper/archive/KS_vacuum.pdf). Section 7.3 defines B₁ as a bound on the norm of the first operator derivative. On page 20, the proposed schedule uses B₁ = O_X(S^260).

## What fails

Fix X > 0, m > 1 and even N ≥ 4. Let S run through integers ≥ N+1 by choosing ε = (N+1)/S. Set a = (X/(1+X)) S^(−128), x(t) = a + (X−a)t and J = S^236. On the physical cutoff let K be the electric Casimir sum and W the compression of the potential numerator at pin strength one. Then

$$
H(t) = \frac{x(t)}2 K + \frac{W}{x(t)},\qquad
H'(t) = \frac{X-a}2 K - \frac{X-a}{x(t)^2} W .
$$

The upper bound on ‖W‖ is 8N⁴+16. The lower bound on ‖K‖ is J(J+1). To see the second bound within the physical sector, take the plaquette trace to power 2J and subtract its orthogonal projection onto the preceding cutoff. [TopSpin](../KSVacuum/TopSpin.lean) proves that this gives a nonzero gauge-invariant vector, then applies the kinetic floor. Since a ≤ X/2 and x(1/2) ≥ X/2, the reverse triangle inequality yields

$$
\|H'(1/2)\| \ge \tfrac X4 S^{472} - \tfrac4X (8N^4+16).
$$

[The Lean theorem](../KSVacuum/ScheduleObstruction.lean) `Physical.Ramp.no_speed_bound` rules out the stated O_X(S^260) estimate, even with constants that depend on the fixed N and m. The midpoint is internal to the first ramp, so no convention about differentiating across the joint affects the counterexample. This concerns one estimate in the derivation. It does not give a lower bound on the error of the proposed quantum algorithm.

## How to separate the kinetic contribution

Write r = x′/x and V = −2x′ W/x². Then H′ = rH + V. The rH term commutes with the spectral projections. In the formula for the derivative of the ground projection P, the identities RHP = PHR = 0 for the reduced resolvent R eliminate that term. One must still account for the variation of R and the change in the frozen Hamiltonian during each simulation step.

For non-adiabatic estimates involving the full speed, the weaker upper bound O_X(S^474) is sufficient for the particular term h B₁ with h ≤ S^(−1500). For the adiabatic estimate, it is the relative decomposition that offers the smaller exponent. Formal results and any remaining hypotheses are tracked in [the proof inventory](Progress.md).

## Verified relative transport estimate

[RelativeRamp](../KSVacuum/RelativeRamp.lean) and [RampBounds](../KSVacuum/RampBounds.lean) prove the relative decomposition and its uniform bounds. Here is the estimate used in [RelativeAdiabatic](../KSVacuum/RelativeAdiabatic.lean). Set A = H − E I. Assume the centered derivative A′ = rA + V − sI, with |r| ≤ b, |s| ≤ M, ‖V‖ ≤ M and ‖V′‖ ≤ K. Let ‖R‖ ≤ L and ‖P‖ ≤ 1. The projection and inverse relations imply

$$
P' = -RVP-PVR,\qquad
R' = -RA'R-RP'-P'R,\qquad
\|R'\| \le bL+6ML^2 .
$$

Set Y = PVR² − R²VP. Then [H,Y] = P′. Let U and W be the forward and backward propagators, both contractive and initially the identity. Differentiating W(P + iY/T)U and using the commutator gives the bound

$$
\|W(1)P(1)U(1)-P(0)\| \le
\frac{4ML^2+28M^2L^3+4MbL^2+2KL^2}{T}.
$$

With fixed L and b, M, K respectively bounded by constants times S^128, S^260 and S^388, [AdiabaticPowers](../KSVacuum/AdiabaticPowers.lean) proves the claimed S^(−10) decay for T = S^530 under these hypotheses. This uses the original affine parameterization.

## Application to the spin cutoff

[ScheduledRamps](../KSVacuum/ScheduledRamps.lean) proves the application to both actual compressed Hamiltonians from X > 0 and the physical path gap bound. The argument derives s = ⟨v,Vv⟩ for the normalized instantaneous ground vector v and constructs the two unitary propagators. Their existence and the spectral regularity conditions are conclusions of the supporting proofs. The [proof inventory](Progress.md) lists the modules and the remaining scope. In particular this repair concerns the exact evolution from the compressed ground state. Section 15 of the paper includes the electric contribution in the full first-derivative estimate.

## The revised main proof

The [Theorem 1 companion, §6](../paper/archive/2026-12-30/theorem1/circuits.tex) uses the full derivative and a longer time for its main result. The formalization follows that choice. The earlier obstruction concerns the original estimate on page 20.

* [FullDerivative](../KSVacuum/FullDerivative.lean) differentiates the affine first ramp twice. The full speed and acceleration bounds grow as S^474 and S^388 respectively. [FullAdiabatic](../KSVacuum/FullAdiabatic.lean) uses the transport estimate with b = 0. The largest power before division by T is S^948.
* [MainCutoff](../KSVacuum/MainCutoff.lean) proves `main_ramps` for T = S^1000 with phase-aligned error at most C(X,g) S^(−52), assuming a uniform physical path gap g. The proof transfers g/2 to the spin cutoff with energy tolerance ζ = S^(−24). The endpoint pure-state error in `main_close` is at most √(ζ/g).
* [StepPowers](../KSVacuum/StepPowers.lean) uses S^3048 steps of size S^(−2048). The compression tolerance S^(−1040) accumulates to S^(−40), and per-step synthesis error S^(−3100) accumulates to S^(−52). [ScheduledScheme](../KSVacuum/ScheduledScheme.lean) gives a total per-ramp bound C(X) S^(−40). Both the shorter relative estimate and its separate simulation budget remain available.

## One final validity test

Work in the grid basis. If J is the encoding isometry, the code projection is JJ* and the reflection R is 2JJ* − I. [CodeReflection](../KSVacuum/CodeReflection.lean) extends a kinetic unitary U by J U J* + I − JJ*. A diagonal half-pulse Q then appears in the product QRQR. [ReflectedPulse](../KSVacuum/ReflectedPulse.lean) proves cancellation of the first-order part leaving the code. [ReflectedStep](../KSVacuum/ReflectedStep.lean) proves unitarity and an error bound on code inputs of h²(A+B)² + hξ relative to the linearized target. The proof uses a first-order expansion and the exact propagator remainder.

[CodeTelescope](../KSVacuum/CodeTelescope.lean) compares each implemented step on the encoded exact path. [CodeSynthesis](../KSVacuum/CodeSynthesis.lean) allows contractions within η of the unitary steps. [CodeReadout](../KSVacuum/CodeReadout.lean) composes the full operators P and Q of the two ramps before taking J* Q P J. The single test is at the end, so the error estimate covers leakage throughout the circuit. [CodeSchedule](../KSVacuum/CodeSchedule.lean) controls the probability and conditional pure-state error of this block.

[Candidate](../KSVacuum/Candidate.lean) now accepts any finite grid satisfying the node estimates. [QuadratureSchedule](../KSVacuum/QuadratureSchedule.lean) gives a positive moment rule by existence with coordinate degree S^2360. Deriving a uniform circuit, with cost bounds for computing each local isometry and synthesizing its extension and the phases, is a separate requirement.

## Explicit midpoint grid

The main witness in [Candidate](../KSVacuum/Candidate.lean) is now `exactLists`, using [Hopf.main_nodes](../KSVacuum/HopfNodes.lean). The moment rule is retained separately in `momentLists`.

1. **Haar law.** [HopfMoments](../KSVacuum/HopfMoments.lean) averages directional derivatives along two left rotations. For t = a² + b² in quaternion coordinates, (n+2) E[t^(n+1)] = (n+1) E[t^n]. [HopfUniform](../KSVacuum/HopfUniform.lean) uses polynomial approximation on [0,1] to deduce uniformity. Left and right circle multiplication independently shift the two phases. [HopfCube](../KSVacuum/HopfCube.lean) then proves that the three coordinates in §6 push cube volume to normalized Haar. This establishes the coordinate identity by invariance, without a Gaussian change of variables.
2. **Midpoints.** [HopfBins](../KSVacuum/HopfBins.lean) chooses a bin uniformly and uses a uniform variable within the bin. [HopfGrid](../KSVacuum/HopfGrid.lean) couples the resulting Haar link to one of M³ equally weighted midpoints. Their chord distance is at most 18r for M⁻¹ ≤ r² and 0 ≤ r ≤ 1.
3. **One link.** [HopfEvaluation](../KSVacuum/HopfEvaluation.lean) bounds evaluation on the total-degree n space by (n+1)² times the Haar L² norm. The proof translates a given polynomial and integrates the diagonal of the basis projection. [HopfRestriction](../KSVacuum/HopfRestriction.lean) clears negative powers on any great circle through two quaternions. The [finite Fourier estimate](../KSVacuum/HopfInterpolation.lean) gives a Lipschitz bound of 5(n+1)⁴ times the L² norm. Thus the [sampled matrix](../KSVacuum/HopfMatrix.lean), with entries √(M⁻³) times the chosen basis function at the node, differs from exact evaluation on the common probability space by at most δ = 90(n+1)⁴r in operator norm. [HopfPolar](../KSVacuum/HopfPolar.lean) applies the singular-value construction of the polar isometry. Its error is at most 2δ.
4. **Tensor product.** [TensorError](../KSVacuum/TensorError.lean) works on general product probability spaces. [HopfLattice](../KSVacuum/HopfLattice.lean) proves the combined error bound 2δ times the number of links on arbitrary full-band input vectors of norm one. [HopfMultiplier](../KSVacuum/HopfMultiplier.lean) bounds the operator error for the two compressed multipliers by twice this quantity times the norm ceiling, plus the potential variation on the coupled points.
5. **Powers.** [HopfResolution](../KSVacuum/HopfResolution.lean) and [HopfNodes](../KSVacuum/HopfNodes.lean) take M = S^4800, r = S^(−2400) and n = 2S^236. They bound the error by 1409472 (1+X)/X S^(−1322), at most S^(−1040) for S ≥ 2 and 34816 (1+X)/X ≤ S⁴. This holds for every N ≤ S and m > 1 on the required parameter intervals.

The grid is explicit and the matrix estimate holds in any orthonormal basis of the polynomial cutoff. The Lean witness uses the [normalized occupation basis](LinkBasis.md) of the revised §5. Section 15.2 of the paper gives the synthesis of the polar factor and its bit and gate costs in prose.

## Selection after discarding the records

The revised [§7.3](../paper/archive/2026-12-30/theorem1/precision.tex) uses a common Hamiltonian, repeated measurements and no conditioning on a successful output. [Unconditional](../KSVacuum/Unconditional.lean) states the guarantee for the actual lattice endpoint. The mathematical procedure works as follows.

* **Prepare the inputs.** [DyadicCandidates](../KSVacuum/DyadicCandidates.lean) runs both reflected ramps on the digitized input for each power of two in [2,S]. The squared norm of the valid branch is its probability. On the remaining mass [SelectionMixture](../KSVacuum/SelectionMixture.lean) outputs a valid register. The endpoint uses the constant Haar vector. A perturbation of at most 1/4 in every binary effect on each warm output is allowed. The good candidate has valid-branch ground weight at least 91/100, so its replacement mixture retains more than 1/2 even after this perturbation. The other candidates need no spectral guarantee.
* **Measure energy.** Fix any rational enclosure 0 < X₋ < X < X₊. For J = S^236 the [bandwidth](../KSVacuum/RationalBandwidth.lean) is bounded by B = 1 + X₊ N² J(J+1) + 8N⁴/X₋. The [clock](../KSVacuum/SelectionWindow.lean) has the least power-of-two size M ≥ 1024 BS. [SelectionClock](../KSVacuum/SelectionClock.lean) bounds failure at resolution 1/S by 1/255, by telescoping four one-sided tails. [SelectionPowers](../KSVacuum/SelectionPowers.lean) bounds total time for the binary powers by 1024πS. [SelectionBranch](../KSVacuum/SelectionBranch.lean) identifies every outcome string of repeated Fourier readout with the corresponding product of energy amplitudes. [CommonReadout](../KSVacuum/CommonReadout.lean) proves the same law and output vectors from the endpoint local sum, independent of the trial parameter and spectral basis.
* **Keep the lowest median.** Use 4p+20 independent copies of every candidate and let A be the total number. Each register receives the least odd number r ≥ 2p+⌈log₂ A⌉+12 of estimates. [SelectionCost](../KSVacuum/SelectionCost.lean) proves A ≤ 24S², r ≤ 2p+2⌈log₂ S⌉+18 and M < C(X₋,X₊) S^475. [SelectionWinner](../KSVacuum/SelectionWinner.lean) breaks ties in a fixed finite order. [SelectionExperiment](../KSVacuum/SelectionExperiment.lean) proves the classical hidden-energy formula for the ground weight from the actual normalized branch vectors. The selected state can retain coherence between distinct energies.
* **Bound the error.** If the compressed gap exceeds 2/S, [SelectionPicker](../KSVacuum/SelectionPicker.lean) gives missing ground weight ≤ 2^(−2p)/100. [SelectionPolarization](../KSVacuum/SelectionPolarization.lean) and [SelectionDistance](../KSVacuum/SelectionDistance.lean) give the sharp square-root bound on the distance of a mixed state to a unit vector for all binary effects. For 2^(−p) ≤ ε ≤ 1, [SelectionReport](../KSVacuum/SelectionReport.lean) combines 2^(−p)/10 for ideal selection with 2^(−p)/16 allowed implementation error and ε/8 for the uncut comparison. This gives success probability one and a uniform bound 23ε/80 < ε.

[Physical.padded_path](../KSVacuum/AllInputs.lean) takes the uniform path gap for a fixed dyadic m ≥ 36. It obtains a single integer L, independent of N and p, for which S = 100(N+p+1+L) suffices on every allowed input. The proof gives no numerical value of L. [Physical.padded_fiber](../KSVacuum/AllInputs.lean) instead assumes the large-count fiber and compact-history inputs. These statements concern mathematical operators. Theorem 3 in the paper includes the separate arguments for preprocessing, gate synthesis and the total error.

## Approximate measurement branches

[ImplementJoint](../KSVacuum/ImplementJoint.lean) bounds the implementation error for the selection rule. Suppose each actual energy test, including all its repetitions, is a contraction into the direct sum of the outcome branches, within δ in operator norm of its ideal version. The independent inputs may be finite mixtures. [ImplementKeep](../KSVacuum/ImplementKeep.lean) represents the retained system on each record by the chosen vector times the product of the other norms. Changing one register costs at most the corresponding vector difference times the product of the unchanged norms, even when the changed register loses. [ImplementAggregate](../KSVacuum/ImplementAggregate.lean) sums the squares over all records and changes one factor at a time. [ImplementFallback](../KSVacuum/ImplementFallback.lean) returns a valid state on any remaining mass. The final error in each binary effect is at most 4Aδ, with no factor for the number of outcome strings.

## Controlled times and one schedule

[ImplementParseval](../KSVacuum/ImplementParseval.lean) uses the isometric Fourier transform to pass from errors at individual controlled times to an error for the entire direct sum of branches. [ImplementRepeated](../KSVacuum/ImplementRepeated.lean) adds the errors for the r repetitions on each register. [ImplementPrecision](../KSVacuum/ImplementPrecision.lean) takes b = p+⌈log₂(Ar)⌉+6. Thus 4Ar·2^(−b) ≤ 2^(−p)/16. The estimate does not grow with the number of outcome strings.

[TaylorReadout](../KSVacuum/TaylorReadout.lean) uses the [explicit local term expansion](LinkBasis.md#endpoint-blocks) at all the clock times. [ImplementTaylor](../KSVacuum/ImplementTaylor.lean) allows contractive perturbations of the amplified Taylor segment within the stated allowance, including the exact segment itself. [ImplementExecute](../KSVacuum/ImplementExecute.lean) combines contraction, the error estimate, and replacement of the remaining mass.

[FixedSchedule](../KSVacuum/FixedSchedule.lean) takes a fixed padding L, a rational enclosure of X, a scale inequality, and one conversion per S shared by every ratio. Its result uses exact Taylor segments, valid-state replacement and the repeated readout. [ScheduleExistence](../KSVacuum/ScheduleExistence.lean) proves correctness for every allowed N and precision p under the path gap. Under the fiber and compact-history hypotheses, `Physical.fiber_schedule` gives both infima and existence of this schedule. The choice of the conversion family and padding is existential. Uniform preprocessing and the finite-gate implementation are outside these Lean statements.
