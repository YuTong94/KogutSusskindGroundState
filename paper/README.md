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
