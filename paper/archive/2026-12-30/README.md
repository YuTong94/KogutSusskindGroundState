# Manuscript archive, 30 December 2026

The files below reproduce the manuscript sources and PDFs at [revision `c079cb9`](https://github.com/YuTong94/KogutSusskindGroundState/tree/c079cb9951ea73f6e3065c063f801dc77c4914d9/paper). Their contents and relative layout are preserved. The [current paper](../../UniformGap.pdf) and its [LaTeX source](../../UniformGap.tex) are in `paper/`.

| Document | LaTeX | Included sections |
| --- | --- | --- |
| [Uniform finite-volume spectral gap](UniformGap.pdf) | [UniformGap.tex](UniformGap.tex) | Single file |
| [Vacuum preparation by pinning two smoothed holonomies](KS_vacuum.pdf) | [KS_vacuum.tex](KS_vacuum.tex) | [vacuum/](vacuum/) |
| [Regular histories](Proposition3Audit.pdf) | [Proposition3Audit.tex](Proposition3Audit.tex) | [prop3/](prop3/) |
| [The fixed-box gap and vacuum preparation](Theorem1Audit.pdf) | [Theorem1Audit.tex](Theorem1Audit.tex) | [theorem1/](theorem1/) |

The notes cite an [earlier December draft](archive/KS_vacuum.pdf) with SHA-256 `755765f2ea1406c95e4c00a5d64d6c725840398178884ed37c9dd8aad8e1a604`. Its relative path here preserves the links in the PDFs. The [schedule note](../../../docs/Schedule.md) explains the correction to the first-derivative estimate.

## Rebuild these versions

Run from this directory with pdfLaTeX and latexmk. The output goes to a temporary directory.

```bash
out=$(mktemp -d)
export SOURCE_DATE_EPOCH=1798575921 FORCE_SOURCE_DATE=1
for paper in UniformGap KS_vacuum Proposition3Audit Theorem1Audit; do
  latexmk -norc -pdf -halt-on-error -interaction=nonstopmode -file-line-error \
    -outdir="$out" -pdflatex="pdflatex -no-shell-escape %O %S" "$paper.tex" || exit 1
done
```

The [regular-history guide](../../prop3/README.md) and [preparation guide](../../theorem1/README.md) describe the companion files and their finite checks. The [verification instructions](../../README.md#check-the-spectral-theorems-in-lean) apply to the current Lean statements.
