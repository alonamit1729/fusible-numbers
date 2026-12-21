# Fusible numbers

A fusible number is the value of a finite tree whose leaves are zero. Each fork takes two values $a,b$ with $|a-b|<1$ and returns $(a+b+1)/2$. The papers below prove that every fusible number is meek, resolving Conjecture 7.1 of Erickson, Nivasch and Xu in [*Fusible numbers and Peano Arithmetic*](https://arxiv.org/abs/2003.14342).

## Current paper

**[On Fusible Numbers](papers/On-Fusible-Numbers.pdf)** by Alon Amit and GPT-6.3 Astra · [LaTeX](papers/On-Fusible-Numbers.tex)

The December 14 draft collects the results on meekness, gaps, tree heights, ordinals, shared programs and binary algorithms. Section 29 links to the verified sources at [039676a](https://github.com/alonamit1729/fusible-numbers/tree/039676a5812ac8a3c85c63053739a80f6f3dbbba). The audit covers [1,011 named declarations](lean/final-index.tsv).

## Earlier papers

| Manuscript by Alon Amit and ChatGPT | Files |
| --- | --- |
| *On several questions of Erickson, Nivasch and Xu concerning fusible numbers* · Heights, order types, gaps and algorithms | [PDF](papers/On-several-questions-concerning-fusible-numbers.pdf) · [LaTeX](papers/On-several-questions-concerning-fusible-numbers.tex) |
| *Every fusible number is meek* · Self-contained proof of Conjecture 7.1 | [PDF](papers/Every-fusible-number-is-meek.pdf) · [LaTeX](papers/Every-fusible-number-is-meek.tex) |

These are working manuscripts. The [supplements](papers/README.md) and [Lean results](docs/theorems.md) extend the earlier combined paper. In particular, the [diagonal cut](papers/supplements/ENX-diagonal-cut.pdf) answers the integer-shift question in Section 17. The [single-successor bound](papers/supplements/ENX-single-successor.pdf) narrows the interval further.

## Reproduce the proofs

Use a POSIX shell with Git, Python 3 and [Elan](https://github.com/leanprover/elan). Elan selects **Lean 4.36.0** from the [toolchain file](lean/lean-toolchain). Allow the initial toolchain download or install it first with `elan toolchain install leanprover/lean4:v4.36.0`. The proof uses Lean's standard distribution, with no Mathlib dependency.

```sh
git clone https://github.com/alonamit1729/fusible-numbers.git
cd fusible-numbers
sh verification/check.sh
```

This builds the proofs, runs the Lean examples, audits the axiom dependencies of the declarations in [Audit.lean](lean/Audit.lean), then replays one combined export with `leanchecker` and `con-ron --verified`. It also checks the type and dependencies of `Pilot.conjecture71` in a separate export and runs both checkers on that export. The final replay checks the fixed-range theorem independently. The [audit index](lean/final-index.tsv) lists all 1,011 named declarations.

The [gap rule](docs/theorems.md#december-16-additions-the-gap-rule), a description of the fusible numbers by one rule on binary digits, is proved in [GapRule.lean](lean/Results/GapRule.lean) and checked by the same command. The structure of the set it defines is derived [directly from the rule](docs/theorems.md#december-17-additions-section-3-proved-from-the-gap-rule) in [GapRuleDirect.lean](lean/Results/GapRuleDirect.lean), and its corollaries on gaps and rounding in [GapRuleCorollaries.lean](lean/Results/GapRuleCorollaries.lean).

See [verification details](verification/README.md) for the audit counts, targeted checks and optional numerical tests. For repeatable comparisons, record the commit with `git rev-parse HEAD`.

## Reading the formalization

Start with the [finite-tree statement](lean/Pilot/TreeSpec.lean). Its [equivalence proof](lean/Pilot/TreeBridge.lean) connects it to the [successor formulation](lean/Pilot/Target.lean). The [main proof](lean/Pilot.lean) proves the conjecture and identifies the ordinary, meek, and binary-digit sets.

- [Theorem index](docs/theorems.md) maps claims in the papers to Lean declarations.
- [Technical guide](lean/README.md) explains the proof and the cost models.
- [Python examples](python/) implement the digit test, successors, and shared representations. They are tested separately from the formal proofs.
