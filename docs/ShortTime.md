# The short-time action and the physical heat kernel

This page tracks the [initial list](../paper/archive/2026-12-30/prop3/initial.tex) in the [revised proof](../paper/UniformGap.tex). There are two time scales. The classical problem uses a path on $[0,1]$ and a parameter $s$. On the square lattice the walk of duration $s$ with coefficient $x/N$ represents Hamiltonian time $s/N$.

## The classical branch

The spatial field consists of unit quaternions, one for each oriented link in the chosen set of positive directions. Use the Euclidean quaternion norm on each link and the maximum norm across links. The radius-two metric contributes a factor of four to squared speeds. With the initial and terminal fields fixed at $A$ and $B$, put

$$
C_m(A,B)=\int_0^1 \left(2\sum_e |w_e(t)|^2+m V_0(p(t))\right)\,dt,\qquad E_s=C_{s^2}/s.
$$

Here $p$ is the selected solution and $w=p'$. The formalization uses [an ambient equation](../KSVacuum/MicroEulerPhysical.lean) and proves that its real solution [stays on the unit spheres](../KSVacuum/MicroEulerSphere.lean). This gives a common Banach space for the path and its first variations. The [complex construction](../KSVacuum/MicroEulerSolution.lean) allows a separate weight for each spatial face.

[Short-time minimality](../KSVacuum/MicroEulerClassical.lean) holds when the radius $r$ satisfies the smallness inequalities in **Short**, $0<s<r$ and $\|\mathrm{embedL}\|\|B-A\|<r/4$. The proof integrates [a comparison inequality](../KSVacuum/MicroEulerComparison.lean) against an absolutely continuous competitor of finite kinetic energy. The endpoints cancel the boundary term. Equality forces the paths to coincide. This argument proves attainment by the constructed branch directly.

## First variation

Allowing the final point to move retains a boundary term whose differential is $4\sum_e\langle w_e(1),dB_e\rangle$. The [endpoint and weight variation](../KSVacuum/MicroEulerFirst.lean) follows by differentiating the resulting lower bound at equality, using [smooth dependence](../KSVacuum/MicroEulerSmooth.lean) of the action. The weight derivative is the average potential.

The [constant of motion](../KSVacuum/MicroEulerConservation.lean) is $2\sum_e |w_e|^2-mV_0(p)$. Averaging and evaluating at the terminal point gives the [time derivative](../KSVacuum/MicroEulerPrincipal.lean). Left rotations through $t/2$ in the quaternion exponential define the link derivatives. [Parseval on the tangent space](../KSVacuum/MicroEulerAxes.lean) then gives

$$
\partial_s E_s=V_0(B)-2\sum_e |w_e(1)|^2/s^2,\qquad
|\nabla_B E_s|^2=4\sum_e |w_e(1)|^2/s^2.
$$

[hamilton_jacobi](../KSVacuum/MicroEulerHamilton.lean) combines the two formulas. At weight zero the [great-circle solution](../KSVacuum/MicroEulerFree.lean) lies inside the uniqueness ball. [Near.free_cost](../KSVacuum/MicroEulerSigma.lean) identifies $C_0$ with $\sigma=\tfrac12\sum_e d(A_e,B_e)^2$.

[Near.excess_bound](../KSVacuum/MicroEulerGradientBound.lean) controls the Euclidean length of all three angular derivatives at any one edge. For $s>0$ on the same short-time domain it gives

$$
|\nabla_{B_e}(E_s-\sigma/s)|\le 2\,\mathrm{magneticConstant}\,s.
$$

The constant is independent of the periods. The proof subtracts the two terminal velocities before applying the tangent-space identity. The [position error](../KSVacuum/MicroEulerDeviation.lean) carries the extra factor $t(1-t)$.

## Identification of the kernel

For $N\ge 2$, $m>1$ in the definition of the physical problem, $x,s>0$ and $36(x/N)s\le 1$, [physical_mode](../KSVacuum/CoverKernelSemigroupIdentification.lean) gives the multiplier $\exp(-(s/N)\lambda_k)$ on each eigenvector of the full Hamiltonian at bare coupling. Its proof uses [consistency of the finite steps](../KSVacuum/CoverKernelSemigroupConsistency.lean) and [convergence to the continuous kernel](../KSVacuum/CoverKernelSemigroupSquare.lean). The theorem **physical_kernel** identifies this representative with the spectral density almost everywhere for the product Haar law.

For a scheduled run satisfying the scale and walk hypotheses with at least two time slices, [spatial_law](../KSVacuum/CoverKernelSemigroupSchedule.lean) pushes the microscopic measure to the density formed from this continuous kernel. This step is important because an equality almost everywhere on pairs alone does not imply an equality on the diagonal.

## Short-time estimates

[heat_expansion](../KSVacuum/MicroHeatExpansion.lean) gives the first-order term $t\Delta f/2$ uniformly in the starting point and in a compact family of smooth one-link tests with jointly continuous Laplacian. The [Wilson upper bound](../KSVacuum/RegularUpperLimit.lean) controls the magnetic kernel. The pointwise comparison below uses the continuous representative of the kernel.

### Transport along the classical path

[physical_transport](../KSVacuum/MicroTransportPDE.lean) proves the [transport system](../KSVacuum/MicroBarrierTransport.lean) for the four functions $b_0,\ldots,b_3$ on the short-time domain. To follow an initial segment of the orbit, keep the starting field fixed, move the terminal field to time $t$, and multiply the face weights by $t^2$. [The composition law](../KSVacuum/MicroTransportComposition.lean) uses uniqueness of the classical solution for the rescaled boundary data.

The zeroth equation uses the difference between the geometric source and its diagonal value. The [diagonal trace](../KSVacuum/MicroTransportDimension.lean) is three times the number of links. [Averaging the derivative](../KSVacuum/MicroTransportIntegrand.lean) along the characteristic gives a continuous integrand even at $t=0$. Higher rows use the ordinary integral against $t^j$. The physical coefficient restores a factor $s^j$.

### Locality independent of the periods

[uniform_rows](../KSVacuum/MicroLocalInduction.lean) proves that for any fixed maximum order and any $0<p<1$, all sufficiently small radii give a common bound on the link contributions in every volume. This holds on each fixed [inner complex domain](../KSVacuum/MicroLocalDomain.lean). If the two inputs agree within $n$ steps of the root, the change of one contribution is at most $C p^n$. The constant can depend on the radius, order, inner domain and rate. [rootProfile_sum](../KSVacuum/MicroLocalPhysical.lean) sums the physical contributions exactly.

The proof uses finite propagation in place of enumerating the connected Taylor monomials of the microscopic solution.

1. [One Euler iteration](../KSVacuum/MicroLocalStep.lean) reads only neighboring plaquettes. [Contraction](../KSVacuum/MicroLocalPicard.lean) bounds the error after $n$ iterations by $r(2\,\mathrm{forcePrice}(\mathrm{outer})r)^n$.
2. [At most $2\cdot9^n$ links](../KSVacuum/MicroLocalWindow.lean) are within $n$ steps, even with periodic identifications. A [Cauchy estimate](../KSVacuum/MicroLocalMark.lean) makes the derivative at a marked link small for distant roots. A [geometric tail estimate](../KSVacuum/MicroLocalTail.lean) allows the derivative to be summed over every possible root.
3. To compare nearby inputs, [splice the configurations](../KSVacuum/MicroLocalSplice.lean) on a smaller neighborhood. A [Schwarz bound](../KSVacuum/MicroLocalSchwarz.lean) controls the small difference there. The [initial integral](../KSVacuum/MicroLocalInitial.lean) and the [later integrals](../KSVacuum/MicroLocalNext.lean) preserve the resulting estimate with a slower rate.

### Kernel comparison

Write $d$ for the number of positive spatial links. The [parametrix](../KSVacuum/MicroBarrierWKB.lean) uses Haar normalization and has logarithm

$$
d\log\!\left(2\,\mathrm{heatScale}(ac)\right)-E_c/a+
  \sum_{j=0}^3 a^j b_{j,c}.
$$

The [product barrier](../KSVacuum/MicroBarrierMask.lean) uses a clipped factor at every link. Its [radial variable](../KSVacuum/MicroBarrierRadius.lean) is $1-\cos(\theta/2)$ for link distance $\theta$. This is smooth on the group and has a positive inward slope on the relevant annulus. The comparison uses supporting tests before passing to the continuous kernel. [InteriorData.pointwise](../KSVacuum/MicroBarrierPointwise.lean) bounds the absolute logarithm of the ratio by $\mathrm{errorPrice}(C)\,d a^4$ when every endpoint distance is at most $R/64$.

[finite_tori](../KSVacuum/MicroBarrierThirteen.lean) gives a common geometric window with constants and a smallness threshold for $a$ chosen at each fixed volume. The theorem **uniform_estimate** in the same module takes one common bound for the first two link derivatives of the four physical coefficients. [uniform_coefficients](../KSVacuum/MicroLocalDerivatives.lean) supplies this bound for the physical transport terms. [uniform_tori](../KSVacuum/MicroLocalKernel.lean) gives a common $r,S,c,H$ and a positive spacing threshold independent of the periods. If the geodesic distance on every link is at most $S/128$, both kernels are positive and the absolute log ratio is bounded by $H\,d a^4$.

### Quadratic assignment

[energyAt_quadratic](../KSVacuum/MicroQuadraticPhysical.lean) computes the quadratic limit at each site under the short-time and elliptic hypotheses. The differentiated transported endpoint includes the temporal gradient. [Matching the linearized solution](../KSVacuum/MicroQuadraticMatched.lean) with the periodic slab gives the prescribed factor of $1/2$ before summing. The theorem **slab_quadratic** takes the finite sum over sites. [all_orders](../KSVacuum/MicroLocalAll.lean) compares the transport terms across matching windows. [physical_roots](../KSVacuum/MicroLocalRootBounds.lean) assembles these estimates with the classical term. [initialized](../KSVacuum/MicroLocalInitialized.lean) and [physical_parameters](../KSVacuum/MicroLocalRanges.lean) supply the data for the [initial estimate](../KSVacuum/CoverKernelMicroInitial.lean) and its use on both families of grids.
