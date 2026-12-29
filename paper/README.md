# Manuscripts and Lean verification

**Theorem 1 of [UniformGap](UniformGap.pdf) is proved in Lean 4.37.1.** For each $0<x_0\le X<\infty$, a single positive constant bounds the gauge-invariant spectral gap from below for every even $N\ge4$ and every $x=g^2L\in[x_0,X]$. See [the Lean statement](../KSVacuum/PhysicalUniformGap.lean), the [proof guide](../docs/UniformGap.md) and [verification instructions](../README.md#build-and-verify).

| Document | Source | Scope |
| --- | --- | --- |
| [Uniform finite-volume spectral gap](UniformGap.pdf) | [UniformGap.tex](UniformGap.tex) | The unmodified Hamiltonian in units of $g^2$ |
| [Vacuum preparation by pinning two smoothed holonomies](KS_vacuum.pdf) | [KS_vacuum.tex](KS_vacuum.tex) | Two gap inequalities for the path and a proposed algorithm |
| [Regular histories](Proposition3Audit.pdf) | [Proposition3Audit.tex](Proposition3Audit.tex) | Proof notes on Proposition 3 and a [guide to the estimates](prop3/README.md) |
| [The fixed-box gap and vacuum preparation](Theorem1Audit.pdf) | [Theorem1Audit.tex](Theorem1Audit.tex) | [Revised argument](theorem1/README.md) for the preparation theorem, including the corrected schedule |

The two papers use different energy units. The unpinned form in the preparation draft is $xH_{N,x}$. For sufficiently large dyadic blocking ratios, [Physical.dyadic_unpinning](../KSVacuum/PhysicalPathIntervals.lean) proves positivity of the second infimum in the preparation draft for every $X>0$. Its first infimum includes arbitrarily small $x$. The [remaining comparison](../KSVacuum/PhysicalThermalPath.lean) concerns the pinned regime $N\ge m^2\log^2(1/x)$ near zero. The algorithmic complexity argument is given in prose.

The companions cite the [archived December draft](archive/KS_vacuum.pdf), SHA-256 `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`. The [schedule note](../docs/Schedule.md) explains the first-derivative issue in that draft.

## Check Theorem 1 in Lean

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

Run these commands from this directory with pdfLaTeX and latexmk. The temporary output directory keeps auxiliary files separate from the tracked PDFs.

```bash
out=$(mktemp -d)
export SOURCE_DATE_EPOCH=1798575921 FORCE_SOURCE_DATE=1
for paper in UniformGap KS_vacuum Proposition3Audit Theorem1Audit; do
  latexmk -norc -pdf -halt-on-error -interaction=nonstopmode -file-line-error \
    -outdir="$out" -pdflatex="pdflatex -no-shell-escape %O %S" "$paper.tex" || exit 1
done
```
