# Papers and supplements

The current draft is [On Fusible Numbers](On-Fusible-Numbers.pdf) ([LaTeX](On-Fusible-Numbers.tex)). Section 29 links directly to the Lean proofs.

The earlier [combined paper](On-several-questions-concerning-fusible-numbers.pdf) gives the main arguments. The [standalone paper](Every-fusible-number-is-meek.pdf) focuses on the first theorem. The verification paragraph in the combined paper describes the earlier state of the project. The [theorem index](../docs/theorems.md) records the subsequent formalizations.

## Inverse gaps

| Research note | Source |
| --- | --- |
| [A stronger lower bound for the inverse gap](supplements/ENX-stronger-gap-bound.pdf) | [TeX](supplements/ENX-stronger-gap-bound.tex) |
| [Dyadic grids and the inverse gap](supplements/ENX-grid-gaps.pdf) | [TeX](supplements/ENX-grid-gaps.tex) |
| [The diagonal cut for the inverse gap](supplements/ENX-diagonal-cut.pdf) | [TeX](supplements/ENX-diagonal-cut.tex) |
| [A single successor step for the inverse gap](supplements/ENX-single-successor.pdf) | [TeX](supplements/ENX-single-successor.tex) |

For the sharp integer shift, start with the diagonal cut. The last note compares the reciprocal gap to two adjacent ordinal indices and treats the small exceptional cases.

## Shared representations

| Research note | Source |
| --- | --- |
| [Small shared representations of fusible numbers](supplements/ENX-shared-representations.pdf) | [TeX](supplements/ENX-shared-representations.tex) |
| [How far can a fusion program reach?](supplements/ENX-optimal-programs.pdf) | [TeX](supplements/ENX-optimal-programs.tex) |
| [Short certificates for minimum fusion size](supplements/ENX-short-certificates.pdf) | [TeX](supplements/ENX-short-certificates.tex) |

## Rebuild the PDFs

From this directory, run the following with a full TeX Live installation. The second pass resolves internal references. Each source is self-contained.

```sh
set -e
for dir in . supplements; do
  (
    cd "$dir"
    for src in *.tex; do
      pdflatex -no-shell-escape -halt-on-error "$src"
      pdflatex -no-shell-escape -halt-on-error "$src"
    done
  )
done
```
