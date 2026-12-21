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

## December 16 additions: the gap rule

The gap rule describes the fusible numbers by one rule on binary digits, with no fusion in it. It is Theorem 1.1 and Definition 3.1 of the version of *On Fusible Numbers* organized around that rule. All declarations are in [GapRule.lean](../lean/Results/GapRule.lean), in the namespace `ENX.GapRule`. They are audited separately by [GapRuleAudit.lean](../lean/GapRuleAudit.lean) and `sh lean/verify-gap-rule.sh`, and are not among the 1,011 declarations of the full index.

| Result | Lean declarations |
| --- | --- |
| Theorem 1.1 · Gap rule for the finite-tree set `ENX.F` | `gap_rule`, with `gap_rule_exists`, `Nearest.unique` and `Leading.unique` for the data |
| Theorem 1.1 · Denominators | `gap_rule_levels` |
| Definition 3.1 · Clauses (M0), (M1), (M2) and the sets $M_k$ | `IsGapRule`, `M`, `M_isGapRule` |
| Lemma 3.2 · The definition has exactly one solution | `M_isGapRule`, `IsGapRule.unique` |
| $M_k=F\cap\Gamma_k$ and Theorem 10.1, $M=F$ | `M_iff`, `IsGapRule.fusible`, `M_eq_fusible` |
| Proposition 4.1 as a link · The gap rule and the digit test define the same set | `M_eq_model` |
| The examples $9/8$ and $17/16$ | `example_data`, `nine_eighths`, `seventeen_sixteenths` |

The Lean proof starts from the digit model `Pilot.Digit.Model`, shows that it satisfies the clauses of Definition 3.1 and shows that the clauses have only one solution. The paper argues in the other direction, deriving the structure of $M$ from the gap rule. Those direct proofs (the wall lemma, the dichotomy and the structure theorem of Section 3) are formalized separately, as described in the next section.

## December 17 additions: Section 3 proved from the gap rule

[GapRuleDirect.lean](../lean/Results/GapRuleDirect.lean), in the namespace `ENX.GapRule.Direct`, proves the results of Section 3 of *On Fusible Numbers* in the direction of the paper. Every theorem assumes only `IsGapRule A`, the clauses of Definition 3.1 for a family `A k` of subsets of the grids, and concerns the union `U A`. The proofs use neither the digit model nor the set of fusible numbers, and no theorem that identifies `A` with either of them. From the rest of the repository they use the definitions of the gap rule, arithmetic of grids and of the powers `bit k`, and the predicate `Limit`. [GapRuleDirectAudit.lean](../lean/GapRuleDirectAudit.lean) checks this against an explicit list of 87 declarations, and `sh lean/verify-gap-rule-direct.sh` runs it and replays the main theorems. The file has 71 named declarations, 63 of them theorems, which are not among the 1,011 of the full index.

Here `Nu u k` says that $\nu(u)=k$, so that $\lambda(u)$ is `bit k`. `Gap A p a` says that $p<a$ belong to the union and no point of the union lies strictly between them. `AllBelow A u k` is the first alternative of Proposition 3.4(b), and `IsolatedAt A u k` is the second alternative together with part (c): both $(u-\lambda(u),u)$ and $(u,u+\lambda(u)/2)$ are gaps.

| Result | Lean declarations |
| --- | --- |
| Lemma 3.2 · The data of (M2), nesting, $x\in M\Rightarrow x+1\in M$, and uniqueness proved without the model | `near_exists`, `partner_grid`, `partner_bounds`, `union_grid`, `union_add_one`, `unique_direct` |
| Section 3.2 · The first unit | `first_unit_direct` |
| Lemma 3.3 · Walls | `wall` |
| Proposition 3.4(a)–(c) · Dichotomy | `dichotomy`, with `all_not_isolated` for the exclusion of both alternatives |
| Proposition 3.4(d) | `gap_from_isolated` |
| Theorem 3.5 (S1) · Well-ordering | `ordered_union` |
| Theorem 3.5 (S1) · Closedness | `outside_gap` for rational points, `cut_gap` for cuts of the rationals |
| Theorem 3.5 (S1) · Every positive integer is a limit | `integer_limit` |
| Theorem 3.5 (S2), (S3) | `structure_local`, with `limit_iff_all` and `isolated_iff` |
| Theorem 3.5 (S4) | `wall_structure`, `isolated_rule` |

Two statements differ in form from the paper. Closedness is proved for rational points and for cuts: a pair of sets of rationals `L`, `R` that describes a real number outside the union has a gap of the union around it. No type of real numbers is used. Well-ordering is stated as the existence of a least element in every nonempty subset, and is proved through minima where the paper argues with a descending sequence. Corollaries 3.6 and 3.7 are proved in the file of the next section.

## December 21 additions: Corollaries 3.6 and 3.7 from the gap rule

[GapRuleCorollaries.lean](../lean/Results/GapRuleCorollaries.lean), in the namespace `ENX.GapRule.Direct.Corollaries`, continues the preceding file under the same hypothesis `IsGapRule A`. Its only import is `Results.GapRuleDirect`. [GapRuleCorollariesAudit.lean](../lean/GapRuleCorollariesAudit.lean) takes the declarations of both files as roots and checks them against the same list of 87 declarations, [GapRuleCorollariesExamples.lean](../lean/GapRuleCorollariesExamples.lean) computes a few values in the first unit for an arbitrary family, and `sh lean/verify-gap-rule-corollaries.sh` runs both and replays all 44 named declarations of the file, 38 of them theorems.

Here `successor H t` is the least point of the union above $t$, `width H t` is $m(t)$, the difference between the two, and `succIter H t j` is $s^{(j)}(t)$. A limit is a limit from below, as in the paper.

| Result | Lean declarations |
| --- | --- |
| Corollary 3.6 · Gaps: $m=L(s(t))$, $2m\le\lambda(t)$, the formula for $s^{(j)}(t)$, the points between $t$ and $t+2m$, the least limit above $t$ | `gaps_corollary`, with `gap_shape`, `successor_iteration_formula`, `chain_interval_iff` and `least_limit` for the parts |
| A limit of the union belongs to it | `limit_mem` |
| Corollary 3.7 · Rounding | `round_down_mem`, `round_up_mem`, `mesh_rounding`, from `round_near` |
| After Corollary 3.7 · A dyadic $t$ that is not an integer belongs to $M$ exactly when $t+L(t)$ is a limit | `mem_iff_round_limit` |
| After Corollary 3.7 · $M$ consists of the integers and the points $u-q$ | `member_classification` |

Corollary 3.8, the single rule for all new points, is not formalized.

## What the correspondence means

The formal statements use rational values. A finite tree built from zero has a dyadic value by induction, and inclusion into the reals preserves and reflects all comparisons on those values. The passage to real numbers is a mathematical observation outside the rational formalization.

The order-type theorems give explicit order isomorphisms using finite Cantor sums. The algorithmic theorems use specified cost models. They do not measure machine instructions or certify the Python implementations. For the exact hypotheses and conventions, see the [module guide](../lean/README.md).

This index selects the main statements. The [full audit](../lean/Audit.lean) also includes intermediate lemmas. The checkers validate the formal statements and their proofs. They cannot establish that every sentence of the manuscripts matches a formal declaration.
