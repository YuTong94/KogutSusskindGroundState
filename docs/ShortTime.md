# The short-time action and the physical heat kernel

This page tracks the [initial list](../paper/prop3/initial.tex) in the [revised proof](../paper/UniformGap.tex). There are two time scales. The classical problem uses a path on $[0,1]$ and a parameter $s$. On the square lattice the walk of duration $s$ with coefficient $x/N$ represents Hamiltonian time $s/N$.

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

[heat_expansion](../KSVacuum/MicroHeatExpansion.lean) gives the first-order term $t\Delta f/2$ uniformly in the starting point and in a compact family of smooth one-link tests with jointly continuous Laplacian. The [Wilson upper bound](../KSVacuum/RegularUpperLimit.lean) controls the magnetic kernel. The local logarithmic approximation still requires transport coefficients, bounds on their spatial dependence, and the comparison with the short-time barriers.
