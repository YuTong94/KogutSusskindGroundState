# Manuscripts and Lean verification

**Both gap bounds in Theorem 1 of [KS_vacuum](KS_vacuum.pdf) are proved in Lean 4.37.1.** The [common bound and positive infima](../KSVacuum/PhysicalPinnedGap.lean) cover the fully pinned interval $0<x\le X$ and the entire removal of the pin at $X$. The [operator theorem](../KSVacuum/PhysicalPinnedPath.lean) and [matrix theorem](../KSVacuum/WeakMaxwellMatrixEndpoint.lean) give two further formulations. The [proof guide](../docs/PinnedGap.md) connects them to the manuscript.

**Theorem 1 of [UniformGap](UniformGap.pdf) is proved in Lean 4.37.1.** For each $0<x_0\le X<\infty$, a single positive constant bounds the gauge-invariant spectral gap from below for every even $N\ge4$ and every $x=g^2L\in[x_0,X]$. See [the Lean statement](../KSVacuum/PhysicalUniformGap.lean), the [proof guide](../docs/UniformGap.md) and [verification instructions](../README.md#build-and-verify).

| Document | Source | Scope |
| --- | --- | --- |
| [Uniform finite-volume spectral gap](UniformGap.pdf) | [UniformGap.tex](UniformGap.tex) | The unmodified Hamiltonian in units of $g^2$ |
| [Vacuum preparation by pinning two smoothed holonomies](KS_vacuum.pdf) | [KS_vacuum.tex](KS_vacuum.tex) | Both verified path gaps and a proposed algorithm |
| [Regular histories](Proposition3Audit.pdf) | [Proposition3Audit.tex](Proposition3Audit.tex) | Proof notes on Proposition 3 and a [guide to the estimates](prop3/README.md) |
| [The fixed-box gap and vacuum preparation](Theorem1Audit.pdf) | [Theorem1Audit.tex](Theorem1Audit.tex) | [Revised argument](theorem1/README.md) for the preparation theorem, including the corrected schedule |

The preparation paper uses inverse side-length units, so its unpinned operator is $xH_{N,x}$. It fixes a sufficiently large dyadic ratio and the $C^4$ smoothing in Section 2. At full pinning the gap is [at least $\log(2)/41$](../KSVacuum/WeakGaussianAll.lean) throughout a sufficiently small positive interval. Both the interval endpoint and the common bound for the whole path may depend on the ratio. The circuit complexity argument is given in prose.

The companions cite the [archived December draft](archive/KS_vacuum.pdf), SHA-256 `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`. The [schedule note](../docs/Schedule.md) explains the first-derivative issue in that draft.

## Check Theorem 1 in Lean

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

## Rebuild the papers

Run these commands from this directory with pdfLaTeX and latexmk. The temporary output directory keeps auxiliary files separate from the tracked PDFs. A build in another checkout can change pdfTeX’s trailer identifier even when the page contents and links are identical.

```bash
out=$(mktemp -d)
export SOURCE_DATE_EPOCH=1798575921 FORCE_SOURCE_DATE=1
for paper in UniformGap KS_vacuum Proposition3Audit Theorem1Audit; do
  latexmk -norc -pdf -halt-on-error -interaction=nonstopmode -file-line-error \
    -outdir="$out" -pdflatex="pdflatex -no-shell-escape %O %S" "$paper.tex" || exit 1
done
```
