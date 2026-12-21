# Verification

Start in the repository root with the full Lean 4.36.0 release available through Elan or on your PATH, Python 3, a POSIX shell, awk and standard Unix utilities. The Lean distribution supplies Lake, leanexport, leanchecker and con-ron. No theorem prover packages are fetched by the Lake project.

| Command | Scope |
| --- | --- |
| `sh verification/check.sh` | Standard check. Build, axiom audit, combined replay, then a structural inspection and separate replay of the main theorem and the fixed-range theorem |
| `sh lean/verify.sh` | Build and axiom audit only |
| `sh lean/verify-gap-rule.sh` | Build, axiom audit and replay of the gap-rule theorems in `Results/GapRule.lean`. Included in the standard check |
| `sh lean/verify-gap-rule-direct.sh` | Build, dependency and axiom audit, and replay of the direct proofs of Section 3 in `Results/GapRuleDirect.lean`. Included in the standard check |
| `sh lean/verify-gap-rule-corollaries.sh` | Build, dependency and axiom audit, examples and replay of the corollaries on gaps and rounding in `Results/GapRuleCorollaries.lean`. Included in the standard check |
| `sh lean/replay-one.sh ENX.diagonal_cut` | Both checkers on one named theorem and its dependencies |
| `sh lean/inspect-index.sh` | Check proof dependencies for the single-successor bounds |
| `sh lean/inspect-diagonal.sh` | Additional dependency checks on the gap estimates |
| `sh lean/replay.sh` | Longer run with the combined export and many separate single-theorem exports |
| `sh verification/examples.sh` | Optional numerical comparisons, including the Python programs and Lean drivers. Use Python 3.10 or later with assertions enabled |

## Audit index

The [index](../lean/final-index.tsv) maps each audited name to its line in [Audit.lean](../lean/Audit.lean) and the [December 13 Linux transcript](../lean/verification.txt). From `lean/`, run `python3 index-audit.py` to regenerate it. The independent December 14 replay is summarized below. Build timings and line numbers can differ across machines.

## Reference run

With Lean 4.36.0, the audit covered **1,011 named declarations**. Thirteen used no axioms. The remaining declarations depended only on subsets of `propext`, `Classical.choice` and `Quot.sound`. The script checks each name against the list in [Audit.lean](../lean/Audit.lean).

| Export | Declarations accepted by con-ron in verified mode | Lean kernel |
| --- | ---: | --- |
| All 1,011 named declarations with dependencies | 11,039 | Accepted |
| `Pilot.conjecture71` with dependencies | 4,956 | Accepted |
| `ENX.Scan.Flat.Quick.Compact.sharp` with dependencies | 7,068 | Accepted |
| `ENX.index_cut` with dependencies | 6,168 | Accepted |
| `ENX.diagonal_cut` with dependencies | 6,143 | Accepted |

The totals count declarations in each export, including shared infrastructure. They are not counts of distinct mathematical results. The last two rows are retained from earlier separate runs of `replay-one.sh`. The [replay transcript](replay.txt) records the checks. The diagonal cut was replayed before the addition of the index cut. Its proof sources are unchanged.

A successful proof check applies to the exact statements in this commit. Review [the theorem index](../docs/theorems.md) and definitions to judge the match with the manuscripts. Numerical tests play no part in the proof.

## Integrity

From the root run `shasum -a 256 -c verification/SHA256SUMS` on macOS or `sha256sum -c verification/SHA256SUMS` on Linux. The manifest covers the proof sources, build inputs, scripts, papers and PDFs. Use an unmodified checkout with LF line endings. To reproduce a specific version, check out its full Git commit before running the commands.
