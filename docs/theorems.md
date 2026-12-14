# From the papers to Lean

For the current [On Fusible Numbers](../papers/On-Fusible-Numbers.pdf), see Section 29 and the [December 13 additions](#december-13-additions) below. Numbering in the first table follows the earlier [combined manuscript](../papers/On-several-questions-concerning-fusible-numbers.pdf). The [standalone paper](../papers/Every-fusible-number-is-meek.pdf) covers the prescribed split and meekness. Read [TreeSpec.lean](../lean/Pilot/TreeSpec.lean) first to compare the formal statement to the mathematical question. It imports only Lean's initial library.

| Result | Lean declarations and sources |
| --- | --- |
| Theorem 1.1 · Conjecture 7.1 | [`Pilot.conjecture71`, `Pilot.sectionSeven`, `ENX.every_fusible_is_meek`](../lean/Pilot.lean) and the equivalence [`ENX.statement_iff`](../lean/Pilot/TreeBridge.lean) |
| Theorem 1.2 · Unique largest gap and inverse-gap estimates | [`ENX.largest_gap`, `ENX.tail_half`](../lean/Results/Gaps.lean) and [`ENX.paper_gap_bounds`](../lean/Results/Lower.lean) |
| Theorem 1.3 · Membership and weak and strict successors | [`ENX.Scan.member_iff`, `ENX.Scan.successors`](../lean/Results/Cursor.lean), [`ENX.Scan.Flat.binary_algorithms`](../lean/Results/BitCost.lean) and [`ENX.Scan.Flat.Counted.algorithms`](../lean/Results/SinglePass.lean) |
| Theorem 1.4 · All attainable tree heights | [`ENX.representation_heights`](../lean/Results/Statement.lean) |
| Theorem 1.5 · Initial segments | [`ENX.Cuts.exact_cut`](../lean/Results/Ordinal.lean) and [`ENX.Cuts.integer_cut`](../lean/Results/Tower.lean) |
| Theorem 6.1 · Closure of the digit model | [`Pilot.modelClosure`](../lean/Pilot.lean) |
| Corollary 10.1 · Equality of the three sets and internal successors | [`Pilot.model_eq_fusible`, `Pilot.model_eq_meek`, `Pilot.every_fusible_is_meek`, `Pilot.internal_meek`](../lean/Pilot.lean) |
| Theorem 16.1 · Dyadic call counts, memoization and word sizes | [`ENX.Search.dyadic_calls`, `ENX.Search.binary_calls`](../lean/Results/Weak.lean) and [`ENX.Search.memo_words`](../lean/Results/Temporaries.lean) |
| Theorem 16.2 · Uniform call bound | [`ENX.Search.paper_bound`](../lean/Results/Uniform.lean) |

## Subsequent results

| Topic | Selected declarations |
| --- | --- |
| Lower bounds and the sharp diagonal cut | [`ENX.inverse_gap_lower`](../lean/Results/Lower.lean), [`ENX.one_shift_bounds`](../lean/Results/OneShift.lean) and [`ENX.diagonal_cut`](../lean/Results/DiagonalCut.lean) |
| Adjacent ordinal levels and the small cases | [`ENX.narrow_band`, `ENX.index_cut`](../lean/Results/IndexCut.lean), [`ENX.gap_input_cut`, `ENX.diagonal_from_three`](../lean/Results/SharpInput.lean), [`ENX.second_wall`, `ENX.third_wall`](../lean/Results/SmallWalls.lean) |
| Gaps on dyadic grids | [`ENX.closed_grid_minimum`](../lean/Results/GridPeak.lean) and [`ENX.grid_additive`](../lean/Results/GridLevel.lean) |
| Shared fusion programs | [`ENX.Sharing.small_program`](../lean/Results/Circuits.lean) and [`ENX.Sharing.sharp_cap`](../lean/Results/Frontier.lean) |
| Shortest programs and eventual growth | [`ENX.Sharing.shortest_correct`](../lean/Results/Shortest.lean) and [`ENX.Sharing.Optimal.ray`](../lean/Results/Peel.lean) |
| Short certificates and their verifier | [`ENX.Sharing.certificate_iff`](../lean/Results/Certificates.lean) and [`ENX.Sharing.Grid.bounded_verifier`](../lean/Results/GridBudget.lean) |

## December 13 additions

The [full index](../lean/final-index.tsv) includes 249 additional named declarations.

| Result | Source |
| --- | --- |
| Unique missing point on the first incomplete grid | [FirstHole](../lean/Results/FirstHole.lean#L7) |
| Quadratic program size and certificates | [SmallCode](../lean/Results/SmallCode.lean#L67), [Tight](../lean/Results/Tight.lean#L93) |
| Stopping depths and counts | [MissSpectrum](../lean/Results/MissSpectrum.lean#L91), [Fibres](../lean/Results/Fibres.lean#L72) |
| Cached carries and narrow addresses | [Cached](../lean/Results/Cached.lean#L153), [Star](../lean/Results/Star.lean), [ReductionCost](../lean/Results/ReductionCost.lean#L196) |
| Binary gcd and the final scan | [Stein](../lean/Results/Stein.lean), [NearCost](../lean/Results/NearCost.lean#L109) |
| Lower bounds and sharp cost on bounded intervals | [LogFloor](../lean/Results/LogFloor.lean#L155), [Compact](../lean/Results/Compact.lean#L90) |

## What the correspondence means

The formal statements use rational values. A finite tree built from zero has a dyadic value by induction, and inclusion into the reals preserves and reflects all comparisons on those values. The passage to real numbers is a mathematical observation outside the rational formalization.

The order-type theorems give explicit order isomorphisms using finite Cantor sums. The algorithmic theorems use specified cost models. They do not measure machine instructions or certify the Python implementations. For the exact hypotheses and conventions, see the [module guide](../lean/README.md).

This index selects the main statements. The [full audit](../lean/Audit.lean) also includes intermediate lemmas. The checkers validate the formal statements and their proofs. They cannot establish that every sentence of the manuscripts matches a formal declaration.
