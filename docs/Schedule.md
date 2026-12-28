# A correction to the first-ramp estimate

The relevant passages are §7.3 on page 18 and §7.4 on page 20 of the [draft](../paper/KS_vacuum.pdf). Section 7.3 defines B₁ as a bound on the norm of the first operator derivative. On page 20, the proposed schedule uses B₁ = O_X(S^260).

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

[ScheduledRamps](../KSVacuum/ScheduledRamps.lean) proves the application to both actual compressed Hamiltonians from X > 0 and the physical path gap bound. The argument derives s = ⟨v,Vv⟩ for the normalized instantaneous ground vector v and constructs the two unitary propagators. Their existence and the spectral regularity conditions are conclusions of the supporting proofs. The [proof inventory](Progress.md) lists the modules and the remaining scope. In particular this repair concerns the exact evolution from the compressed ground state. The full first-derivative estimate on page 20 still needs to be replaced.
