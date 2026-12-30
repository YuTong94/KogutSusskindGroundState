# A Uniform Finite-Volume Spectral Gap for SU(2) Yang–Mills Theory in 2+1 Dimensions

[Read the paper](UniformGap.pdf) · [Single-file LaTeX source](UniformGap.tex) · [How to cite](../README.md#how-to-cite) · [Build and verification](../README.md#build-and-verify) · [Manuscript archive](archive/2026-12-30/README.md)

The paper treats pure SU(2) Yang–Mills theory on a periodic square lattice in continuous time. It uses even $N\ge4$ intervals per side and $x=g^2 L$. The spectral statements are for the gauge-invariant subspace with all link representations allowed.

| Result | Where to find the proof | Verification |
| --- | --- | --- |
| **Theorem 1** gives a positive gap in units of $g^2$ uniform on $x\in[x_0,X]$ for $x_0>0$. | §§2–4 use the estimates of §§5–9. | [Lean theorem](../KSVacuum/PhysicalUniformGap.lean) and [proof guide](../docs/UniformGap.md) |
| **Theorem 2** gives a common positive gap in units of $1/L$ for $0<x\le X$ with the pin on and throughout removal of the pin at $X$. | §3.2 defines the pin. §4.4 handles compact intervals and §§10–13 cover small boxes. | [Lean theorem](../KSVacuum/PhysicalPinnedGap.lean), [operator formulation](../KSVacuum/PhysicalPinnedPath.lean), [matrix formulation](../KSVacuum/WeakMaxwellMatrixEndpoint.lean) and [proof guide](../docs/PinnedGap.md) |
| **Theorem 3** gives a quantum circuit polynomial in $N$ and $\log(1/\varepsilon)$ at fixed positive polynomial-time computable $X$. | §§14–16 prove the state preparation, transport and energy selection estimates. | The circuit complexity proof is in prose. |

For Theorem 2, first choose a sufficiently large dyadic ratio $m$, then choose the target $X$. At full pinning the [explicit bound](../KSVacuum/WeakGaussianAll.lean) $\log(2)/41$ applies for all sufficiently small $x>0$ with the threshold depending on $m$. At zero pinning the operator in inverse side-length units is $xH_{N,x}$.

## Check the spectral theorems in Lean

Lean 4.37.1 checks both gap statements. The [kernel records](../docs/KernelChecks.md) identify the proof revisions and their independent replays. Some file headers and theorem names use the numbering of the [archived vacuum paper](archive/2026-12-30/KS_vacuum.pdf). The two gap assertions of its first theorem appear together as Theorem 2 here.

The standard `bash verify.sh` command checks both expanded gap statements below and the [time-40 estimates](theorem1/Threshold.lean). The commands below also allow each gap statement to be checked separately.

### The preparation path

[CheckPinnedGap.lean](CheckPinnedGap.lean) expands the strong derivatives, gauge condition, plaquette sum, both winding penalties and both variational levels. It checks the order of quantifiers, the weak-box lower bound, the graph of the self-adjoint operator and the matrix expression for the gap. The [spin tests](../docs/PinnedGap.md#product-spins-and-the-operator-domain) identify the form and operator domains by their first and second electric moments. The spacing equals the distance to the rest of the complex spectrum. The theorem names are relative to `KSVacuum.Physical`. The kernel records identify the [original gap proof](../docs/KernelChecks.md#pinned-and-unpinning-gaps) and [extended operator proof](../docs/KernelChecks.md#spin-representation-of-the-operator) with their separate independent replays.

From the repository root after the [library build](../README.md#build-and-verify), use the memory wrapper defined there.

```bash
lake --no-build query +KSVacuum.PhysicalPinnedPath:transImports \
  +KSVacuum.WeakMaxwellMatrixEndpoint:transImports \
  +KSVacuum.WeakMaxwellMatrixBasis:transImports \
  +KSVacuum.WeakMaxwellMatrixAxes:transImports >/dev/null &&
  run_lean_limited lake env lean -DwarningAsError=true paper/CheckPinnedGap.lean
```

### The unmodified Hamiltonian

[CheckUniformGap.lean](CheckUniformGap.lean) spells out the domain, the factor $2/(x/N)^2$, the sum over spatial plaquettes and the two variational levels. Lean accepts the expanded statement by applying `theorem_one` directly. A third example gives the bound for the two lowest energies of a complete spectral resolution.

After the [library build](../README.md#build-and-verify), run these commands from the repository root with the memory wrapper defined there.

```bash
lake --no-build query +KSVacuum.PhysicalUniformGap:transImports \
  +KSVacuum.PhysicalUniformComplete:transImports >/dev/null &&
  run_lean_limited lake env lean -DwarningAsError=true paper/CheckUniformGap.lean
```

The [kernel check record](../docs/KernelChecks.md#uniform-finite-volume-gap) identifies the library revision and the proof archive checked by the other kernels. The examples in this directory check the correspondence with the statement separately.

The [matrix trace corollary](../KSVacuum/PhysicalUniformMatrix.lean) gives the same gap bound with the trace of a two-by-two complex matrix on each plaquette. See the [coordinate conventions](../docs/UniformGap.md#matrix-conventions) and the [checks of this extension](../docs/KernelChecks.md#matrix-trace-corollary).

## Rebuild the paper

Run the following from `paper/` with pdfLaTeX, latexmk, Latin Modern, the AMS packages, `mathtools`, `microtype`, `booktabs`, `needspace`, `hyperref` and `cleveref`. The source contains the figure and bibliography. This build uses an empty temporary directory so the only input from the repository is `UniformGap.tex`.

```bash
out=$(mktemp -d)
cp UniformGap.tex "$out/"
(
  cd "$out" || exit 1
  export SOURCE_DATE_EPOCH=1798621200 FORCE_SOURCE_DATE=1
  latexmk -norc -pdf -halt-on-error -interaction=nonstopmode -file-line-error \
    -pdflatex="pdflatex -no-shell-escape %O %S" UniformGap.tex
)
```

The two finite check suites run with the Python standard library. From `paper/` use

```bash
python3 prop3/checks.py
python3 theorem1/checks.py
```

The [regular-history checks](prop3/README.md) and [Gaussian and circuit checks](theorem1/README.md) cover identities and sample cases. The uniform estimates require the arguments in the paper.
