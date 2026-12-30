# The two uniform gaps for vacuum preparation

Lean 4.37.1 proves both uniform gap inequalities of Theorem 2 in [the paper](../paper/UniformGap.pdf). The pin is defined in §3.2. Section 4.4 treats compact intervals and §§10–13 treat shrinking boxes. Theorem 3 and its circuit complexity proof in §§14–16 are given in prose. The name `FixedBox.theorem_one` retains the numbering of the [archived vacuum manuscript](../paper/archive/2026-12-30/KS_vacuum.pdf).

## Statement

Choose a sufficiently large power of two $m$ and the [specified smoothing](../KSVacuum/Smoothing.lean). For each $X>0$, a single $\gamma(m,X)>0$ works for all even $N\ge4$ on the periodic square.

$$
\begin{aligned}
 E_1(N,x,1)-E_0(N,x,1)&\ge\gamma(m,X) &&(0<x\le X),\\
 E_1(N,X,u)-E_0(N,X,u)&\ge\gamma(m,X) &&(0\le u\le1).
\end{aligned}
$$

The energies are the first two physical levels counted with multiplicity. The pitch is chosen before $X$. Neither the constant nor the threshold for $m$ is specified numerically. The formal lower condition $36\le m$ accompanies the sufficiently-large-pitch assertion. It does not say that $36$ is a sufficient pitch.

Within `KSVacuum.Physical`, the following are complete statements. None takes a trace comparison or a preliminary gap bound as a hypothesis.

| Result | Lean entry point |
| --- | --- |
| Common lower bound and both strictly positive infima | [FixedBox.theorem_one and theorem_one_infima](../KSVacuum/PhysicalPinnedGap.lean) |
| Self-adjoint operator, simple vacuum and isolation in the complex spectrum | [FixedBox.theorem_one_operator](../KSVacuum/PhysicalPinnedPath.lean) |
| Fully pinned gap at least $\log(2)/41$ for $0<x\le x_*(m)$ | [eventual_floor](../KSVacuum/WeakGaussianAll.lean) |
| Common bound with the fundamental matrix representation throughout | [FixedBox.Fundamental.matrix_theorem_one](../KSVacuum/WeakMaxwellMatrixEndpoint.lean) |
| Normalized minimizing state, uniqueness up to phase and control of the orthogonal component | [FixedBox.dyadic_vacuum](../KSVacuum/WeakGaussianVacua.lean) |

The [integer-pitch result](../KSVacuum/WeakGaussianAll.lean) also holds for all sufficiently large integer $m$. The explicit constant $\log(2)/41>1/60$ is for the small-$x$ part of the first leg only. Its positive threshold $x_*(m)$ is uniform in $N$.

## Hamiltonian and energy units

[FixedBox.family](../KSVacuum/WeakMaxwellFamily.lean) is the quadratic form of
$$
\mathcal L_{x,u}=\frac{x}{2}D+\frac{2N^2}{x}V+\frac{u}{x}P_N.
$$
The Hilbert space consists of gauge-invariant states in product Haar $L^2$, with Haar probability on each link. The form domain requires a strong derivative along each one-parameter link rotation. The electric form sums the squared derivative norms. The potential $V$ sums $2-\operatorname{tr}U_p$ over the $N^2$ spatial plaquettes. There is no spin cutoff.

The [grid](../KSVacuum/Grid.lean) first uses the largest $32m^j$ with $32m^{j+1}\le N$, or skips reduction if there is no such count. [The two count cases](../KSVacuum/PhysicalPinnedPlan.lean) determine the initial step. The floor rule permits unequal blocks. Each spatial reduction averages parallel transports. [Grouping the samples by offset](../KSVacuum/PhysicalPinnedTent.lean) gives the product of two tent weights. The [matrix formula](../KSVacuum/PhysicalPinnedSpatial.lean) writes this sum with the floor knots and identifies the resulting pointwise multiplier in the operator. In the pin it sends the quaternion average $q$ to $q/h(|q|)$ with the $C^4$ denominator `Smoothing.profile` on the transition interval $[9/20,11/20]$. The two final straight windings give
$$
  P_N=2\bigl(|Y_1-1|^2+|Y_2-1|^2\bigr).
$$
[CheckPinnedGap.lean](../paper/CheckPinnedGap.lean) checks this expression, the domain and both variational definitions directly against the theorem.

At $u=0$, [target_difference](../KSVacuum/WeakMaxwellFamily.lean) proves that the spacing of $\mathcal L_{X,0}$ is $X$ times the spacing of the unmodified Hamiltonian $H_{N,X}$ in units of $g^2$. The [separate unmodified theorem](UniformGap.md) is uniform on $[x_0,X]$ with $x_0>0$. The path reaches arbitrarily small positive $x$ with the pin at full strength.

## How the two bounds are proved

1. On any compact positive interval, [path_of_weak](../KSVacuum/PhysicalPathIntervals.lean) invokes [Parameters.compact](../KSVacuum/MicroLocalCompact.lean) with the pitch already fixed. In the same file, `uniform_pinned` states the bound on the gap divided by $x$ uniformly in $N$ and $0\le u\le1$. This controls the second leg and the part of the first leg away from zero.
2. At full strength and sufficiently small positive $x$, put $R=\log(1/x)$. For $N<m^2R^2$, [small_count](../KSVacuum/FiniteCount.lean) gives a gap of at least $7/10$.
3. For $N\ge m^2R^2$, including equality, use [paired histories](../KSVacuum/CoverKernelThermalPair.lean). The short period has strength one. The doubled period uses strengths one and one half. The proof must compare all three with the same normalization because an additive constant per time circle would survive the trace ratio.
4. [actual_pair](../KSVacuum/CoverKernelLayerActual.lean) provides the three integral identities. The [physical terminal charts](TimeCircle.md#the-physical-terminal-charts) use one Haar closure and include the winding contributions of the time cover. [gaussian_layers](../KSVacuum/PhysicalGaussianEndpoint.lean) supplies the uniform bounds. [GaussianLayers.thermal](../KSVacuum/PhysicalGaussianPath.lean) converts the result into the comparison required by [thermal_path](../KSVacuum/PhysicalThermalPath.lean).
5. The [dyadic proof](../KSVacuum/WeakMaxwellDyadic.lean) chooses an [oscillator threshold](../KSVacuum/ReferenceSpectrum.lean) independently of $x,N,X$. The [two-length heat trace comparison](../KSVacuum/HeatTrace.lean) supplies the small-coupling bound. Combining it with the compact-interval estimate gives [dyadic_gap](../KSVacuum/PhysicalGaussianEndpoint.lean).
6. Separately, [the time-40 estimate](../KSVacuum/TheoremOneThreshold.lean) fixes an explicit oscillator threshold. With this choice [eventual_floor](../KSVacuum/WeakGaussianAll.lean) gives the small-box bound $\log(2)/41$.

## From forms to operators

The [resolution](../KSVacuum/WeakGaussianBasis.lean) is a complete Hilbert basis $b_i$ with ordered real energies $\lambda_i$ and summable heat weights at every positive time. [Form-domain recognition](../KSVacuum/WeakGaussianDomain.lean) characterizes finite energy by summability of $\lambda_i|\langle b_i,v\rangle|^2$. [Polarization](../KSVacuum/PhysicalPinnedPair.lean) recovers the full sesquilinear form $q$.

The [operator graph](../KSVacuum/PhysicalPinnedGraph.lean) consists exactly of pairs $(v,y)$ with $v$ in the form domain and $q(a,v)=\langle a,y\rangle$ for every form test $a$. This also proves independence of the chosen resolution. The operator is [self-adjoint and closed](../KSVacuum/PhysicalPinnedAdjoint.lean). It has [compact resolvent](../KSVacuum/PhysicalPinnedCompact.lean), and the [entire spectrum](../KSVacuum/PhysicalPinnedSpectrum.lean) consists of the listed levels.

[The lowest two spectral points](../KSVacuum/PhysicalPinnedDistance.lean) are $E_0$ and $E_1$. The distance in $\mathbb C$ from $E_0$ to the spectrum with $E_0$ removed equals $E_1-E_0$.

The [ground eigenspace](../KSVacuum/PhysicalPinnedSimple.lean) is the complex line through $b_0$. For $r=|z-E_0|$ with $0<r<\gamma$, the [resolvent estimate](../KSVacuum/PhysicalPinnedIsolation.lean) gives
$$
  \|(z-\mathcal L_{x,u})^{-1}\| \le \frac{1}{\min(r,\gamma-r)}.
$$
[OperatorGap](../KSVacuum/PhysicalPinnedOperatorGap.lean) collects these conclusions. The [energy excess inequality](../KSVacuum/WeakGaussianVacuum.lean) also bounds the squared distance of a form-domain state to the ground line by its excess energy divided by $\gamma$.

## Product spins and the operator domain

The [operator identification](../KSVacuum/PhysicalPinnedRealization.lean) uses the product Peter–Weyl basis for Haar $L^2$. The *states* are gauge invariant. The [testing modes](../KSVacuum/PhysicalPinnedSpin.lean) range over the whole product basis. Write $c_i(v)$ for a coefficient, $j_e$ for the spin of mode $i$ on link $e$, and $W=(2N^2 V+uP_N)/x$ for the [bounded multiplier](../KSVacuum/PhysicalPinnedSum.lean). Then
$$
 d_i=\sum_e j_e(j_e+1),\qquad
 (v,y)\in\operatorname{graph}(\mathcal L_{x,u})
 \iff
 \forall i,\quad c_i(y)=\frac x2 d_i c_i(v)+c_i(Wv).
$$

For the [form domain](../KSVacuum/PhysicalPinnedFirstMoment.lean) the partial sums of $d_i|c_i(v)|^2$ must be bounded. For the [operator domain](../KSVacuum/PhysicalPinnedMoments.lean) the weight is $d_i^2$. Each condition is necessary and sufficient. A partial sum includes all tensor modes with $2j_e\le n$ on every link, and the test runs over every $n$. The [domain is common](../KSVacuum/PhysicalPinnedPW.lean) to the whole path.

Two limits make the absence of a spin cutoff explicit. Write $\Pi_n$ for the invariant spin projection.

* Finite-spin *inputs* form an [operator core](../KSVacuum/PhysicalPinnedCore.lean). The closure of the graph on those inputs gives the whole graph. Here $W$ acts without any projection on its output.
* The [finite compressions](../KSVacuum/PhysicalPinnedCompression.lean) project the output as well. For a physical vector $v$, $\Pi_n\mathcal L_{x,u}\Pi_n v$ converges in norm to $y$ exactly when $(v,y)$ belongs to the full graph. This is a statement about convergence on individual vectors.

## Matrix coordinates

The [change of variables](../KSVacuum/WeakMaxwellMatrixIso.lean) is an isometry of product Haar spaces. [Gauge pullbacks and derivatives](../KSVacuum/WeakMaxwellMatrixDomain.lean) transport the physical form domain. The [rotation formula](../KSVacuum/WeakMaxwellMatrixAxes.lean) gives the generators $i\sigma_k/2$ in the order $3,2,1$. The [matrix energy equality](../KSVacuum/WeakMaxwellMatrixKinetic.lean) includes the kinetic term.

A smoothed winding matrix $Y$ can be nonunitary. The [matrix pin](../KSVacuum/WeakMaxwellMatrixBlocks.lean) uses $\operatorname{tr}((Y-I)^\dagger(Y-I))$ for each winding. This is [exactly twice the squared quaternion distance](../KSVacuum/WeakMaxwellTrace.lean) even for a nonunit quaternion. [matrix_basis](../KSVacuum/WeakMaxwellMatrixBasis.lean) matches the two complete invariant bases level by level. [target_gap](../KSVacuum/WeakMaxwellMatrixSpectrum.lean) gives the factor $X$ at zero strength.

## Reproduce the checks

Run [the full verification](../README.md#build-and-verify) from the project root. This includes the [expanded statement check](../paper/README.md#the-preparation-path). To trace project dependencies of the gap theorems, use the same memory wrapper.

```bash
lake --no-build query +KSVacuum:transImports >/dev/null &&
  run_lean_limited lake env lean -DwarningAsError=true tools/GapDependencies.lean
```

[GapDependencies.lean](../tools/GapDependencies.lean) follows occurrences of constants in the types and values of project declarations. It includes opaque proof terms. This distinguishes the actual proof from modules that happen to be imported alongside it. The kernel records describe the axiom audit, local replay and checks of exported terms for both the [original proof](KernelChecks.md#pinned-and-unpinning-gaps) and the [operator extension](KernelChecks.md#spin-representation-of-the-operator).
