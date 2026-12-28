# Link labels and local operations in Theorem 1

The [preparation argument](../paper/theorem1/preparation.tex) uses normalized matrix coefficients of the symmetric powers of the fundamental SU(2) representation. The project uses the same labels in the sampled grid, the tree conversion, the kinetic pulses and the local sum for energy readout. The cutoff argument n is twice the maximum spin. All Haar integrals use total mass one.

## Normalization and completeness

[Tensor.Idx](../KSVacuum/LinkBasis.lean) consists of (q,r,s) with 0 ≤ q ≤ n and 0 ≤ r,s ≤ q. For a unit quaternion U = (a,b,c,d), write A = a + ib and B = c + id. The theorem `Tensor.phi_formula` gives

    ψ(q,r,s)(U) = √((q+1) choose(q,s) / choose(q,r))
                    [z^r] (A − conj(B) z)^(q−s) (B + conj(A) z)^s.

The [highest-weight integral](../KSVacuum/PWHighest.lean) uses the two torus actions on Haar measure. [PWCoherent](../KSVacuum/PWCoherent.lean) computes the inner product of two generating functions. Finite Fourier extraction in [PWColumns](../KSVacuum/PWColumns.lean) and [PWRows](../KSVacuum/PWRows.lean) recovers every matrix entry. [PWNormalized](../KSVacuum/PWNormalized.lean) proves the exact Gram matrix, including orthogonality across spins.

[PWFiltration](../KSVacuum/PWFiltration.lean) puts every coefficient of spin q/2 in the degree-q polynomial space. For the reverse dimension bound, [PWMonomial](../KSVacuum/PWMonomial.lean) eliminates d² using the sphere equation. At fixed degree q the monomials with d-exponent zero are indexed by the triangle r+s ≤ q, those with exponent one by the other triangle. This gives at most (q+1)² vectors. [PWBasis](../KSVacuum/PWBasis.lean) deduces completeness and exact dimension ∑₀ⁿ(q+1)² ≤ (n+1)³. This argument bypasses an abstract classification of irreducible representations.

## Bounds and kinetic energy

[PWRepresentation](../KSVacuum/PWRepresentation.lean) proves the multiplication and inverse laws. The matrices ψ/√(q+1) are [unitary](../KSVacuum/PWUnitary.lean). Each unit quaternion is [conjugate to a diagonal element](../KSVacuum/PWDiagonal.lean). The diagonal characters, together with Cauchy–Schwarz on the two surrounding factors, yield the following bounds.

* Each entry has magnitude at most √(q+1).
* [PWLipschitz](../KSVacuum/PWLipschitz.lean) bounds chordal variation by q√(q+1) times the Euclidean chord distance in four real coordinates. [PWDerivative](../KSVacuum/PWDerivative.lean) proves existence of the derivative along any differentiable unit-quaternion path and the bound q√(q+1) times its speed.

[PWCasimir](../KSVacuum/PWCasimir.lean) identifies the actual kinetic operator defined by the strong link derivatives. Each product-basis state has eigenvalue ∑ₑ qₑ(qₑ+2)/4. The proof combines orthogonality to lower link degrees with [triangularity on words](../KSVacuum/WordCasimir.lean) and symmetry. The electric pairing holds against arbitrary full-sector form-domain vectors. [PWPulse](../KSVacuum/PWPulse.lean) factors the simulation pulse into one diagonal phase per link, including on the image of the grid isometry.

## Exact arithmetic

[PWRotation](../KSVacuum/PWRotation.lean) rotates each real-imaginary coordinate plane by simultaneous left and right multiplication. [PWByParts](../KSVacuum/PWByParts.lean) transfers powers between these two coordinates by differentiating the integral. [PWOdd](../KSVacuum/PWOdd.lean) proves vanishing if any power is odd. For nonnegative integers r,s,t,u and D = r+s+t+u, [PWMoments](../KSVacuum/PWMoments.lean) proves

    E[a^(2r) b^(2s) c^(2t) d^(2u)] = P(r) P(s) P(t) P(u) / Q(D),
    P(j) = ∏_{0 ≤ k < j} (1+2k),   Q(j) = ∏_{0 ≤ k < j} (4+2k).

[PWRational](../KSVacuum/PWRational.lean) gives an executable rational evaluator. At total degree at most n both integer parts before cancellation are less than 2^((4+2n)n+1).

[PWExpansion](../KSVacuum/PWExpansion.lean) expands the unnormalized row coefficient into at most (q+1)⁵ terms. Every term is a natural coefficient times a power of i times a real monomial. [PWCost](../KSVacuum/PWCost.lean) bounds the coefficient by 2^(14q), the degree by 14q and the phase exponent by 42q. [PWGuard](../KSVacuum/PWGuard.lean) bounds the sum of the absolute normalized coefficients by 2^(20(q+1)). With exact coefficients, monomial values accurate to b+20(q+1) absolute bits therefore suffice for b absolute bits in ψ.

[PWDenominator](../KSVacuum/PWDenominator.lean) and [PWAccumulator](../KSVacuum/PWAccumulator.lean) allow the entire integral of a finite table to use one denominator Q(n). Under `Term.Small n`, each component of every partial integer sum over s terms has magnitude at most s·2^(n+2((4+2n)n+1)). [PWIntegrate](../KSVacuum/PWIntegrate.lean) proves the resulting radical formula for matrix entries of multiplication by any such polynomial. The [arithmetic examples](../tools/LinkExamples.lean) can be run after building the project.

```sh
lake env lean -DwarningAsError=true tools/LinkExamples.lean
```

## Tree conversion

[PWGate](../KSVacuum/PWGate.lean) gives a sparse two-link matrix for (U,V) ↦ (U,UV) and (U,V) ↦ (U,VU⁻¹). Each coefficient uses the preceding integral formula. The target spin stays fixed. A control cutoff m grows at most to m+n if the free link has cutoff n. [PWIsometry](../KSVacuum/PWIsometry.lean) proves isometry for arbitrary superpositions. [PWLift](../KSVacuum/PWLift.lean) embeds these steps with the other labels left untouched.

[PWRoute](../KSVacuum/PWRoute.lean) generates the bottom-row and vertical paths, checks the multiplication order against `Haar.fix`, and bounds the number of steps by 4N(N²+1). Even widening every tree register after each step fits the existing padding. [PWTree](../KSVacuum/PWTree.lean) proves equality with `Tensor.treeIsometry` from constant spin-zero tree inputs. [PWDigits](../KSVacuum/PWDigits.lean) proves equality with `Tensor.treeOutput` on arbitrary input vectors after the tensor product of the given one-link conversion. This includes entangled inputs.

## Endpoint blocks

[PWTrace](../KSVacuum/PWTrace.lean) gives 256 channels with weights in {−1,0,1} for the real plaquette trace. [PWChannel](../KSVacuum/PWChannel.lean) groups the four coordinate insertions by edge, allowing repeated links. [PWPlaquette](../KSVacuum/PWPlaquette.lean) proves that the actual supported magnetic block is 4N² times the difference between the identity and the weighted sum of the products of those one-link entries.

[EndpointTerms](../KSVacuum/EndpointTerms.lean) and [EndpointLCU](../KSVacuum/EndpointLCU.lean) use these formulas directly. There are 2N² electric and N² magnetic blocks. Each acts on at most four registers, with active dimension at most (n+1)¹². The proven expansion uses the existing two-unitary decomposition of each matrix entry and has at most 6N²(n+1)²⁴ labels. The proof notes use Pauli strings for the same step.

## Scope

These theorems establish exact finite sums, dimensions, error propagation and several integer size bounds. A proof of uniform classical running time and synthesis into the specified finite gate set is still required. In particular, the digit-to-spin isometry is an input to `tree_output`. Evaluating its entries, rounding the radicals and converting the polar correction to gates require additional error and cost bounds. See [Schedule](Schedule.md) for the other components and [Progress](Progress.md#open-work) for the remaining physical hypotheses.
