# Fusible numbers in Lean 4.36.0

[`Pilot.lean`](Pilot.lean) proves Conjecture 7.1 of Erickson, Nivasch and Xu. [`Results.lean`](Results.lean) imports that proof and develops further results about gaps, heights, order types, algorithms and fusion programs.

Run all commands **from this directory** (`lean/`) with the release in [`lean-toolchain`](lean-toolchain) and its bundled Lake. Python examples require Python 3.10 or later and only the standard library. Some Python comparisons run Lean drivers, so run `lake build` first.

## Verification

```sh
sh verify.sh
sh replay.sh
```

[`verify.sh`](verify.sh) runs the Lake build, rational arithmetic checks and scanner examples. It inspects definitions and signatures in [`Audit.lean`](Audit.lean) and checks the transitive axiom dependencies of [1,011 declarations](final-index.tsv). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Inspect the statement of each theorem for its explicit hypotheses.

[`replay.sh`](replay.sh) uses `leanexport` to export the audited declarations and their dependencies to a temporary file. It checks that file with `leanchecker` and `con-ron --verified`, then checks individual exports of selected theorems. To inspect just one theorem and its dependencies, run, for example,

```sh
sh replay-one.sh ENX.diagonal_cut
```

For a structural check of the type, axioms and selected dependencies of `Pilot.conjecture71`, run `sh audit-export.sh`. It invokes [`check_export.py`](check_export.py) before running both proof checkers on the same bytes. Comparing the formal statement with the mathematical question remains a separate step.

## Reading paths

- [Conjecture 7.1](#conjecture-71) and the [closure proof](#proof-guide)
- [The gap rule](#the-gap-rule)
- [Gaps and representation heights](#further-results-in-the-unified-paper) and the [order isomorphism](#reading-the-order-isomorphism)
- [Integer scanner](#integer-scanner-with-explicit-storage) and [binary cost model](#binary-inputs-and-cost-model)
- [Shared representations](#shared-representations), [optimal programs](#optimal-programs-and-sharp-upper-limit-on-the-output) and [certificate verification](#checking-a-binary-witness-without-search)
- [Search over pairs](#searching-over-pairs-of-fusibles) and [uniform call bound](#uniform-call-bound)
- [Inverse gap and diagonal cut](#the-reciprocal-of-the-largest-gap)

## Conjecture 7.1

The main theorem in `Pilot.lean` is

```lean
theorem conjecture71 : Conjecture71 := conjecture_of_closure modelClosure
```

Its full name is `Pilot.conjecture71`. The proof has no extra hypotheses. To inspect the statement, start with the short files [`Pilot/Bridge.lean`](Pilot/Bridge.lean) and [`Pilot/Target.lean`](Pilot/Target.lean), then read `Pilot.sectionSeven` at the end of [`Pilot.lean`](Pilot.lean).

## The three sets

See [*Every fusible number is meek*](../papers/Every-fusible-number-is-meek.pdf) ([source](../papers/Every-fusible-number-is-meek.tex)). The binary model M, the ordinary fusible set F, and the recursively generated meek set X are represented by `Pilot.Digit.Model`, `Pilot.Fusible` and `Pilot.Meek`. Theorems `Pilot.model_eq_fusible`, `Pilot.model_eq_meek` and `Pilot.every_fusible_is_meek` give the three pairwise equivalences. For the version where X uses its own successors see `Pilot.internal_meek`. Its assumptions on X are stated explicitly.

For a short definition of the problem independent of Pilot, read [`Pilot/TreeSpec.lean`](Pilot/TreeSpec.lean). It imports only Init, evaluates finite legal trees, defines the successor by leastness and iterates it. The specification requires the successor to be correct at every point. [`Pilot/TreeBridge.lean`](Pilot/TreeBridge.lean) proves its equivalence to `Pilot.Conjecture71` in both directions without invoking modelClosure. The closed theorem `ENX.every_fusible_is_meek` in [`Pilot.lean`](Pilot.lean) applies that equivalence to the main proof.

## Statement review

In [Erickson, Nivasch and Xu, Section 7](https://arxiv.org/pdf/2003.14342#page=22), start with any fusible x, its immediate successor y and the gap m = y − x. For n ≥ 1, write j = n − 1 and w = m / 2^j. Every fusible r in [y+1−w, y+1−w/2) must be obtainable by fusing the n-th successor of x with a fusible z in [x+1−w, x+1). The fusion requires both strict inequalities a < z+1 and z < a+1, and gives r = (a+z+1)/2.

* `Pilot.Fusible` has only the zero and strict fusion constructors. The paper uses real numbers. Every finite legal fusion tree evaluates to a rational by induction, with each operation and comparison preserved and reflected by the inclusion into the reals. The two sets therefore have identical successor and interval questions. This last identification is a mathematical explanation, outside the Lean proof over Rat.
* HasGap quantifies over all larger fusibles. Steps at zero returns x. At the next step, the new value belongs to the set and its immediate predecessor is the previous value. `Steps.unique` proves uniqueness. `Pilot.fusible_gap_and_steps` supplies both existence assertions for every fusible x, independently of r.
* `Pilot.Prescribed` uses x+1+m = y+1. For j = 0 the lower endpoint is exactly x+1, included. Both right endpoints are excluded. `Pilot.sectionSeven` derives the y-based formula directly, allowing the reader to supply any actual (j+1)-st successor a. It states the inequalities and fusion equation without using Split. The unrestricted theorem has no limit on j, the height, the denominator or the size of x.

## Proof guide

The central task is to show that a set defined by a digit rule is closed under every legal fusion. This set already supports the required interval decompositions. Closure gives equality with the inductively generated set and transfers the decompositions to its actual successors.

* [`Pilot/Bridge.lean`](Pilot/Bridge.lean) defines ordinary fusible numbers inductively over Rat, using strict legality. [`Pilot/WellOrder.lean`](Pilot/WellOrder.lean) proves that they are well ordered.
* [`Pilot/Target.lean`](Pilot/Target.lean) defines `Pilot.Conjecture71` using actual immediate successors in that set, and proves `Pilot.conjecture_iff_closure`. Compare Erickson, Nivasch and Xu, https://arxiv.org/pdf/2003.14342#page=22, with n = j+1. This is a local Lean definition. The project has no dependency on a separate benchmark statement or Mathlib.
* [`Pilot/Digit.lean`](Pilot/Digit.lean) defines the model. Order, Floor, Live, Carry, Translate, Transition and Nesting develop the digit test. [`Pilot/Successor.lean`](Pilot/Successor.lean) derives the gap law and the sequence approaching the next limit.
* [`Pilot/Affine.lean`](Pilot/Affine.lean), Blocks, Concrete and Precision derive the half-open intervals, prescribed split, inclusion in the ordinary set and the local hypotheses needed for interval exchange. In the code bit k is 2^(-k), a Cell has gap bit (k+1) at its base, width parameter bit d, and interval length bit (d+1).
* [`Pilot/Minimum.lean`](Pilot/Minimum.lean), Exchange and Interval supply the abstract comparison argument. [`Pilot/Application.lean`](Pilot/Application.lean) applies it to the model with the cutoff stated as a premise, then proves the two-case alternative.
* [`Pilot/FullCutoff.lean`](Pilot/FullCutoff.lean) proves the cutoff. [`Pilot/Projection.lean`](Pilot/Projection.lean) and [`Pilot/Transfer.lean`](Pilot/Transfer.lean) constrain the grid points that can arise from a least missing fusion. Earlier closure is derived in [`Pilot/Minimum.lean`](Pilot/Minimum.lean) and applies only at outputs strictly below the missing value.
* [`Pilot/Descent.lean`](Pilot/Descent.lean) initializes the midpoint and spacing conditions. [`Pilot/Lifting.lean`](Pilot/Lifting.lean) and [`Pilot/Propagation.lean`](Pilot/Propagation.lean) preserve them while lowering a natural number. [`Pilot/Terminal.lean`](Pilot/Terminal.lean) eliminates the stopping case and proves `Descent.impossible`. In [`Pilot.lean`](Pilot.lean), modelClosure now follows directly by contradiction. This route uses neither the implication from Conjecture71 to closure nor an assumption that the model already equals the fusibles.

## The gap rule

[`Results/GapRule.lean`](Results/GapRule.lean) states the gap rule using only rational arithmetic. `ENX.GapRule.Grid k` is the grid of nonnegative multiples of 1/2^k, `Nearest P p x a` says that p and a are the members of P nearest to x on either side, and `Leading D d S` writes D = d + S with d the largest power of two not exceeding D, among the powers at most 1. `ENX.GapRule.gap_rule` is the rule for the finite-tree set `ENX.F`: if t−1 is not fusible, p < t−1 < a are its nearest fusible neighbours and a+1−t = d+S, then t is fusible exactly when p+1−2S is. It needs no hypothesis that t is dyadic. `gap_rule_exists` supplies the data for every t > 1 and `gap_rule_levels` compares the denominators.

`IsGapRule M` collects the clauses of the inductive definition for a family `M k` of subsets of the grids, and `ENX.GapRule.M` is the family defined by recursion from them. `M_isGapRule` and `IsGapRule.unique` show that the clauses have exactly one solution. `M_iff` identifies `M k` with the fusible numbers on the k-th grid, `M_eq_fusible` gives the union and `M_eq_model` the equality with `Pilot.Digit.Model`. The proof shows that the digit model satisfies the clauses, using `Pilot.Digit.Succ.gap` and `Pilot.Digit.block_test`.

Run `sh verify-gap-rule.sh` to build, print the statements in [`GapRuleAudit.lean`](GapRuleAudit.lean), check the axioms of its 13 declarations and replay the main theorems. These declarations are separate from the 1,011 in [`Audit.lean`](Audit.lean).

[`Results/GapRuleDirect.lean`](Results/GapRuleDirect.lean) derives the structure of the set from the rule itself, as Section 3 of the paper does. Its theorems assume `IsGapRule A` for an arbitrary family `A` and speak about the union `U A`. `wall` is the wall lemma, `dichotomy` and `gap_from_isolated` are the four parts of the dichotomy, and `ordered_union`, `outside_gap`, `cut_gap`, `integer_limit`, `structure_local`, `wall_structure` and `isolated_rule` are the parts of the structure theorem. `unique_direct` proves again that the clauses have one solution, by induction on the grid and without the digit model. Closedness is stated for rational points and for cuts of the rationals, and well-ordering as the existence of least elements. The file was written by ChatGPT (OpenAI) and is included unchanged.

Run `sh verify-gap-rule-direct.sh` to build, print the statements in [`GapRuleDirectAudit.lean`](GapRuleDirectAudit.lean) and replay the main theorems. The audit takes all 71 named declarations of the file as roots, follows every constant used in their statements and proofs, and fails unless the declarations reached elsewhere in the repository are among the 87 it lists and the axioms are the three standard ones. The list has neither `Pilot.Digit.Model` nor the fusible numbers.

[`Results/GapRuleCorollaries.lean`](Results/GapRuleCorollaries.lean) continues that file with the corollaries of Section 3 on gaps and rounding, again for an arbitrary family satisfying `IsGapRule`. `successor H t` is the least point of the union above t, chosen by well-ordering, and `succIter H t j` iterates it. `gaps_corollary` collects Corollary 3.6: the gap above a point t of the union is a power m, the successor has that power as its last bit, 2m is at most the last bit of t, the j-th successor is t + 2m − 2m/2^j, these are all the points between t and t + 2m, and t + 2m is the least limit above t. `round_down_mem`, `round_up_mem` and `mesh_rounding` are Corollary 3.7, and `mem_iff_round_limit` and `member_classification` are the two remarks that follow it. Corollary 3.8 is not included. The file was written by ChatGPT (OpenAI) and is included unchanged.

Run `sh verify-gap-rule-corollaries.sh` to build, run the audit in [`GapRuleCorollariesAudit.lean`](GapRuleCorollariesAudit.lean) and the examples in [`GapRuleCorollariesExamples.lean`](GapRuleCorollariesExamples.lean), and replay all 44 named declarations. The audit uses the same list of 87 declarations as the preceding one.

## Further results in the unified paper

The theorem numbers refer to [*On several questions of Erickson, Nivasch and Xu concerning fusible numbers*](../papers/On-several-questions-concerning-fusible-numbers.pdf) ([source](../papers/On-several-questions-concerning-fusible-numbers.tex)). The formal development also includes the [supplementary notes](../papers/supplements).

* [`Results/Gaps.lean`](Results/Gaps.lean) proves `ENX.largest_gap` and the stronger `ENX.tail_half`. They quantify over every natural n and every finite-tree value x. In particular the successor used for the comparison is the one defined on `ENX.Point`, whose leastness is proved in [`Pilot/TreeBridge.lean`](Pilot/TreeBridge.lean).
* [`Results/Heights.lean`](Results/Heights.lean) defines height by tree recursion. It bounds every tree using the first gap and proves that a tree using the prescribed right child at every fork reaches this bound.
* [`Results/Interpolation.lean`](Results/Interpolation.lean) proves height interpolation by induction on the desired height. `ENX.intermediate_heights` states the answer to ENX's question using only finite legal trees. `ENX.height_interval` gives the exact lower and upper cutoffs.
* [`Results/Statement.lean`](Results/Statement.lean) proves `ENX.representation_heights`. It expresses the minimum using the ordinary conditions that x is an integral multiple of 1/2^h and 2x ≤ h. The maximum H comes with a tree satisfying the prescription at every node, using successors of the full fusible set. The theorem also gives the successor gap 1/2^(H+1).

* [`Results/Records.lean`](Results/Records.lean) proves the correctness of persistent prefix records. The last position, shift, parent and optional current state are ordinary data. A missing state means exhaustion. `Info.test` states an equivalence for every valid continuation. `Info.status` identifies exhaustion with isolation at a positive point. append_ok shows that the number of permitted recursive calls can be set to the integer endpoint.
* [`Results/Cursor.lean`](Results/Cursor.lean) defines `ENX.Scan.member`, `ENX.Scan.weak` and `ENX.Scan.strict` on Rat. `ENX.Scan.member_iff` and `ENX.Scan.successors` give the exact specifications using `ENX.F`, including all negative and nondyadic inputs. The strict loop uses a noncomputable quantity only as an erased termination measure. Run `lake env lean Examples.lean` after building for tests of the compiled definitions. Python 3 users can run `python3 -B ../python/crosscheck.py` for additional comparisons to [`FusibleDigits.py`](../python/FusibleDigits.py) and to bounded tree generation.
* [`Results/Bounds.lean`](Results/Bounds.lean) proves exact stopping depth and cubic bounds in an explicit counting model. It counts initialization records, digit decisions, positive-fuel append calls and carry visits. Arithmetic, bit lengths, actual allocation and the cost of traversing parents to evaluate R.x are outside this count. For the stronger bit-cost model of Theorem 1.3 see [`Results/BitCost.lean`](Results/BitCost.lean) below. The Python code is separate from the proved Lean functions.
* [`Results/Ordinal.lean`](Results/Ordinal.lean) proves `ENX.Cuts.exact_cut` and `ENX.Cuts.final_segment`. See the interpretation below. [`Results/Tower.lean`](Results/Tower.lean) proves the integer tower corollary in the same hereditary CNF type used by the inverse-gap bound.

## Integer scanner with explicit storage

Use the executable functions `ENX.Scan.Flat.test`, ceiling and next in [`Results/Flat.lean`](Results/Flat.lean). The theorem flat_algorithms proves membership, weak successor and strict successor against the finite legal trees, for every rational input. [`Results/Division.lean`](Results/Division.lean) uses a remainder and a scaled numerator. It chooses a bit by comparing twice the remainder with the denominator, using strict comparison for strict successor. [`Results/Heap.lean`](Results/Heap.lean) implements all links by integer addresses. A row contains three numbers, one address and an optional address. Address zero denotes the zero record. The list of rows grows only at its end.

[`Results/FlatCost.lean`](Results/FlatCost.lean) proves resources for each prefix through depth k when the integer unit starts at n < k. The larger-unit shortcut avoids building a table when k ≤ n on a dyadic weak query. The theorem output_bounds proves that strict search halts exactly at the answer's denominator exponent k, with at most k(k+1) rows, at most cubic k charges, remainder at most the input denominator and output register below 2^(2k). Safe enforces field bounds and backward pointers at insertion. Charges include initialization rows, bit decisions, positive-fuel add calls and carry visits. A row lookup and an allocation each count as constant work in this model. The actual list implementation can take linear time per access. The next implementation accounts for that additional work. Run `python3 -B ../python/crosscheck.py` for comparisons including all four implementations.

## Shared representations

For the question in Section 17, see [*Small shared representations of fusible numbers*](../papers/supplements/ENX-shared-representations.pdf) ([source](../papers/supplements/ENX-shared-representations.tex)). Given a fusible x with n = floor x and reduced denominator 2^k, `ENX.Sharing.small_program` proves the existence of a program using at most 2n+2k(k+1)^2+2 fusion gates. Exec starts with zero, stores outputs newest first and looks up both inputs in the list before adding a gate. The output can be any available register. `Exec.bounds` applies to all such programs. In particular, the gate count is at least 2x and at least k. This distinguishes a polynomial overhead in precision from a polynomial total in binary input length, which is impossible even for integers.

[`Results/Sharing.lean`](Results/Sharing.lean) gives the local construction. `Uses.direct` replaces a single deepest leaf with a chain and copies its path, sharing the siblings. [`Results/Transport.lean`](Results/Transport.lean) saves the result once per isolated transition, across every continuation of the prefix. [`Results/SharedScan.lean`](Results/SharedScan.lean) proves the invariant along the actual scan, including carry. [`Results/Circuits.lean`](Results/Circuits.lean) compiles value references into indices and removes dependence on a large integer part from the overhead by translation. To inspect the single-root dependencies run `sh inspect-sharing.sh`. The earlier quadratic-cost preparation isolated_back is kept as a lemma. The final proof uses prepare instead.

    python3 -B ../python/SharedProgram.py 49/32 17/16
    python3 -B ../python/SharedProgram.py --test

The demonstration uses the companion [`FusibleDigits.py`](../python/FusibleDigits.py). For convenience it lists gates in forward order with absolute indices, starting at zero for the free input. A gate with output number j and input i corresponds to relative index j-1-i in the Lean program. The example 49/32 gives five gates. The test enumerates small trees independently and replays the output lists with exact arithmetic. Large integer inputs can require prohibitive space. This generator and its running time have no Lean verification. The size theorem is unconditional.

### Optimal programs and sharp upper limit on the output

See [*How far can a fusion program reach?*](../papers/supplements/ENX-optimal-programs.pdf) ([source](../papers/supplements/ENX-optimal-programs.tex)) for a separate result. Among programs of at most m gates whose output has reduced denominator at least 2^k, for 2 ≤ k ≤ m, the largest output is z(k)+(m−k)/2. Start with zero and 1/2, then repeatedly fuse the two latest values until reaching z(k). Finish with m−k self-fusions. [`Results/Frontier.lean`](Results/Frontier.lean) proves the maximum and its attainment (sharp_cap), the closed form (zig_formula), and the correctness and optimality of a specific list of instructions (peak_program). The upper bound permits unsorted programs, duplicate values, dead code and any output register. [`Results/Tradeoff.lean`](Results/Tradeoff.lean) gives a second, linear lower bound on program size and separation, an infinite family with minimum tree height 6r+2 and minimum gate count 8r+2.

The general solver in [`Results/Shortest.lean`](Results/Shortest.lean) is an executable exhaustive optimization algorithm. Given any rational x, shortest x returns none exactly for nonmembers. Otherwise the returned program is legal, produces x, and has minimum size among all programs. [`Ordered.lean`](Results/Ordered.lean) justifies the restriction to increasing values, including the pruning based on the remaining gate count. trySize x n tests a user-supplied gate budget and may also return none when n is insufficient. The search can take very long. [`SharedProgram.py`](../python/SharedProgram.py) is designed for fast construction without optimality.

    printf '49 32 -\n49 32 4\n17 16 -\n' | lake env lean --run ShortestExamples.lean
    python3 -B ../python/check_shortest.py
    sh inspect-optimal.sh

Each line gives numerator, positive denominator, and either a gate limit or a dash for unrestricted optimization. Read the returned list from right to left. Each pair gives indices relative to the latest available register, initially zero. The Python check compares these answers with independent exhaustive enumeration.

### Exact optimization for large integer parts

See [*Short certificates for minimum fusion size*](../papers/supplements/ENX-short-certificates.pdf) ([source](../papers/supplements/ENX-short-certificates.tex)) for the proof. [`Results/Peel.lean`](Results/Peel.lean) proves that s(x+d/2) = s(x)+d for all natural d once 3s(x) < 8x+3. [`Results/Rays.lean`](Results/Rays.lean) proves a single threshold C(k) = 3A(k)/2 for the entire grid of denominator 2^k, where A(k) = 2+2k(k+1)^2. [`Results/Certificates.lean`](Results/Certificates.lean) proves finite_reduction. It removes the large integer part from the exact gate-budget decision problem and caps the residual budget at 4A(k). This also applies when the input is below the threshold and is not fusible.

`ENX.Sharing.packed` returns none exactly for nonfusible rational inputs. On success it returns a pair (P,d) consisting of at most 4A(k) gates and a natural number of further self-fusions. Use the head register of P, which is zero for the empty list. The expanded program is optimal. Expansion can require exponential space in the input length. The exact search itself can be very expensive in k. `ENX.Sharing.check` x b (P,d) tests the witness against a binary budget b, with no search and no expansion. The equivalence certificate_iff and register bounds certificate_bounds support the complexity deductions in the note. Lean does not formalize the complexity classes.

    printf '15 16\n23 16\n8000000000000000000005 8\n' | lake env lean --run PackedExamples.lean
    python3 -B ../python/check_packed.py
    sh inspect-certificate.sh

The driver prints d then P, with the latest gate first as usual. The independent [`certificate.py`](../python/certificate.py) verifier uses a fixed grid with one fractional bit per gate in P and exact integer operations. Run `python3 -B ../python/certificate.py` for its endpoint and large-value examples. The Python check compares exact minima by an independent enumeration through seven gates and tests compression on numbers near 10^100. It requires no external packages.

### Checking a binary witness without search

The supplement [*Short certificates for minimum fusion size*](../papers/supplements/ENX-short-certificates.pdf) ([source](../papers/supplements/ENX-short-certificates.tex)) predates the metered binary verifier. [`Results/GridBudget.lean`](Results/GridBudget.lean) now gives `ENX.Sharing.Grid.bounded_verifier`. For a signed numerator a, positive denominator q and natural budget b, a legal program storing a/q within b gates exists exactly when a short bit list is accepted. The second part bounds the cost for **every** bit list and proves that every accepted list satisfies both the sharper length bound and soundness. The proof uses the earlier optimizer for completeness. The verifier itself uses no optimization or rational membership test. Run

    printf '0 1 0 0\n2 1 4 001\n1 2 1 0\n' | lake env lean --run CheckBits.lean
    python3 -B ../python/check_grid.py
    sh inspect-grid.sh

Each input line is a q b payload. The first example stores zero for free. The second stores two with four self-fusions after an empty core. The third rejects the empty core with zero self-fusions for the target one half. A dash represents no bits. The output gives acceptance, explicit gate count after parsing, parsing charges, sequential register probes and fraction-reduction cells. The text driver and Python test are outside the formal statement.

The low bit of each field comes first. Write bits(v) = floor(log₂ v)+1, with bits(0)=1. Set w = bits(|a|)+bits(q), A(k) = 2+2k(k+1)² and M = 4A(w). The first field holds the count of final self-fusions in bits(b) bits. Each remaining field has bits(M) bits. Read a pair of relative indices per gate with the latest gate first. Zero denotes the newest register already available when that gate executes. Start with one register containing zero. End after the last complete pair. Partial fields and excess gates fail. The exact witness length for m explicit gates is bits(b)+2m bits(M). See wire and parse in [`Results/Witness.lean`](Results/Witness.lean) and the independent Python encoder in [`check_grid.py`](../python/check_grid.py).

`Grid.run` uses integer scale 2^m. `Grid.safe` proves divisibility by 2^(m−j) and a bound j·2^m for all registers after j gates. `Grid.run_exact` and `Grid.verify_eq` compare the results with the rational definitions, including failure. `Grid.meter` uses the verified binary reduction routine, a bounded parser, two sequential reads per attempted gate and a ripple adder and shift-and-add multiplier for the final cross-product. See [`Results/GridCost.lean`](Results/GridCost.lean), [`GridFinal.lean`](Results/GridFinal.lean) and [`ProductCells.lean`](Results/ProductCells.lean). Negative targets cannot satisfy the final equality.

The tariff in [`GridBudget.lean`](Results/GridBudget.lean) counts 16 units per reduction or final arithmetic cell, 32 word passes per parsing charge, register visit and explicit gate plus one event, and 64 square-word units for setup and final operations. The last product is reserved even on rejection. For n=w+bits(b), K=4A(n) and W=2K+2n+4, the polynomial has degree nine. The witness bound maxBits has degree six, with a sharper bound limit using the actual bit widths. The theorem bounded_prefix shows that all but the first limit+1 bits can be ignored. The driver reads a complete line before calling the verifier. Its I/O, compiled implementation details and a machine-level characterization of NP are outside the tariff.

`sh inspect-grid.sh` separates the executable verifier from the proof that short certificates exist.

### Constructing short programs without enumerating possibilities

Run the following after `lake build`.

    printf '49 32\n13 8\n17 16\n0 1\n' | lake env lean --run Generate.lean
    python3 -B ../python/check_generate.py
    sh inspect-generator.sh

Enter a signed numerator and a positive denominator separated by one space. The program prints none for nonmembers. Otherwise the first integer is the output address, followed by pairs in execution order. For each new gate the two addresses count backwards from the most recent available register, initially the free zero. The first integer is always 0 in compact mode. A line containing just 0 represents zero. For 49/32 the response is

    0 0,0 1,0 2,0 1,0 2,0

It computes 1/2, 3/4, 7/8, 21/16, 49/32. Unlike the printed format, Lean's in-memory Code stores the newest instruction first. The interpreter `Emit.replay` runs the tail before the head. Pass raw after [`Generate.lean`](Generate.lean) to see the program before compaction.

`ENX.Sharing.Emit.code_ok` in [`Results/Trim.lean`](Results/Trim.lean) proves the complete specification over all rational inputs. The result is absent exactly for nonmembers. Otherwise it evaluates to the input in the last register, contains no duplicate values, satisfies Useful starting from just the answer, and has length at most 2 floor(x) + 2k(k+1)^2 + 2 for reduced denominator 2^k. Useful checks a list backwards, allowing only demanded values and adding each kept gate's two inputs to the demands. Because values are unique, the demand for a kept gate comes from the final output or an actual later operand. The demonstration driver, text parsing and Python cross-check are outside the kernel proof. On 13/8 this code uses five gates while shortest needs only four.

* [`Results/Paths.lean`](Results/Paths.lean) compiles symbolic operand pairs while recording the actual addresses and a deepest path. A copied path replaces one leaf by a chain, retaining the unmodified siblings. Strict legality follows from the mesh margin.
* [`Results/Operands.lean`](Results/Operands.lean) extracts the list of already prepared operands from a prefix and proves that executing that list transports every valid suffix, including both endpoints.
* [`Results/Emitter.lean`](Results/Emitter.lean) replays the successful digit transition. Only an isolated transition prepares a new operand and only one lower-unit plan is followed. The proof handles both carry outcomes, limit and zero.
* [`Results/Construct.lean`](Results/Construct.lean) assembles the program, translates by half steps, and checks raw execution. [`Results/Trim.lean`](Results/Trim.lean) eliminates duplicate computations and unused gates, updating every retained address. The combined result does not depend on the older existential small_program theorem or on shortest.

The cubic overhead is a gate-count bound. The Lean implementation recomputes earlier prefixes and tables, uses linear list searches and processes the complete gate list in the final backward pass. No Lean theorem so far bounds the construction time. Explicit lists for huge binary integers can exhaust memory or stack space. The cost theorems for membership and successor queries remain separate.

## Binary inputs and cost model

`ENX.Scan.Flat.binary_algorithms` in [`Results/BitCost.lean`](Results/BitCost.lean) takes an arbitrary signed numerator x and a positive denominator y, with no coprimality assumption. Evaluate accepts x y hy for membership and query .weak x y hy or query .strict x y hy for a successor. The fields top and bottom are the reduced numerator and denominator. For example, 99/96 reduces to 33/32. It fails membership, and both successors are 9/8. At 1/2, the weak answer is 1/2 and the strict answer is 3/4.

For membership and dyadic weak successor the bound uses the input length alone. For both successors on general inputs it uses the sum of input and reduced output lengths. The length of a pair counts each unsigned magnitude in binary, including one digit for zero. The sign costs one additional constant bit. In both cases degree_six expands the bound as

    P(n) = 384 n^6 + 1280 n^5 + 2816 n^4 + 3872 n^3 + 4240 n^2 + 3200 n + 896.

This is a conservative polynomial in a specified accounting model. The leading term comes from allowing a linear scan through quadratically many rows at each of cubically many events, with linear-width padding. It is not a conjecture about optimal complexity.

* [`Results/Bits.lean`](Results/Bits.lean) proves a full subtractor with borrow, long division, the two-step Euclidean size decrease and reduction. A width-w division uses w(w+1) subtractor cells. The extra column permits a shifted remainder. The Euclidean loop has fuel 2w. [`Results/BinaryInput.lean`](Results/BinaryInput.lean) restores the sign after exact division and constructs a reduced Rat directly from the two fields.
* [`Results/Register.lean`](Results/Register.lean) computes the initial deficit by subtracting the remainder from the denominator. This avoids multiplying the integer part back in. A bit is emitted when twice the residue exceeds the denominator, with equality also allowed in weak mode. A second subtraction updates the scaled output. [`Results/Queries.lean`](Results/Queries.lean) proves the driver agrees with the flat implementation. Its strict loop checks exhaustion before each step. Its weak grid path may run all the way through the input places even when the prefix value has already frozen. The extra initial division in that path is counted.
* [`Results/Traversal.lean`](Results/Traversal.lean) charges sequential reads, including carry and the halt check. Allocate in increasing address order, retain each fetched row while inspecting its fields and charge two traversals for every append. A failed append has no inner writes to discard. After L allocations the write charge is L(L+1). The number of list visits through digit k is at most listBound k. Address and field widths are at most twice the binary length of k+1, including increments. See row_bits and width_ok.
* The observer bitCost assigns 16 units per full subtractor cell, 32 whole word passes per row visit or control event, and 32 W(W+1) for overhead, where W = 2(w+k+2) for input length w and actual depth k. The last allowance covers operations such as length counts, dyadic testing, initialization of arithmetic loops and final comparison. A binary shift, comparison, copy or increment takes a bounded number of passes. A probe examines a five-field row and a decreasing index. Cells treat removal or attachment of a low bit as a local operation. The counters and observer can be erased. Neither observer nor width is needed to select the stopping digit.
* Lean proves the polynomial inequality for this observer, correctness of the arithmetic, and the structural bounds. Interpreting the fixed tariffs as sufficient on a particular bit machine is a separate implementation argument. No theorem here concerns the generated C instruction count, the cost of Lean's arbitrary-precision primitives, evaluator memory management, the Python companion or a formal Turing-machine simulation. Run `sh inspect-bit-code.sh` to inspect direct calls in the generated C. This optional erasure test is separate from proof checking.

### Obtaining the answer and the cost in one run

Use `ENX.Scan.Flat.Counted.execute` m x y hy, where hy proves 0 < y. The membership answer is the accepted field for mode .membership. In .weak and .strict read ticket.top and ticket.bottom. The events field sums control and list charges. The price field combines events with the arithmetic cell count and the word-width tariff. Run the examples with

    lake env lean --run CountedExamples.lean

For 17/16 the weak and strict answers both equal 9/8. The weak scan processes all four places and takes 127 events. The strict scan detects exhaustion after three places and takes 107. Negative queries still pay for input reduction.

In [`Results/Counted.lean`](Results/Counted.lean) the carry follows parent pointers with a single fetch per visited row. The state check and planning stage are charged separately. The append_eq proof starts with an arbitrary existing charge plus the writes through the input heap length. On rejection the output retains exactly that write component. On success the increased charge accounts for the resulting heap. The updated frame retains the exhaustion flag. The equality scan_spec covers every prefix including the initial check and terminal probe.

[`Results/SinglePass.lean`](Results/SinglePass.lean) gives the strict loop and public interface. Theorem execute_eq proves exact agreement of the returned fields with the old observer. `Counted.algorithms` gives the full specifications and polynomial bounds directly for execute. The arithmetic tariffs remain as above, with the bookkeeping counters excluded. The new code computes the counts along the actual path. It does not run the observer. The optional C check also tests that the strict driver does not call scanTo to recompute earlier states. For a separate regression check run `python3 -B ../python/crosscheck.py` after building.

## Searching over pairs of fusibles

The algorithms in [ENX, Table 1](https://arxiv.org/pdf/2003.14342#page=8) have a different cost from the digit scanner. [`Results/Search.lean`](Results/Search.lean) gives their operational rules in `ENX.Search.Run`. The flag true means strict successor, false means weak successor. Each call costs one, including the initial one. A loop continuation has no automatic charge. None represents an infinite initial minimum. [`Results/Rational.lean`](Results/Rational.lean) proves searches. Both algorithms terminate with unique counts and agree with the respective scanner for every rational input. The two counts coincide on nondyadic rationals.

For r = p/2^k with natural p and k, [`Results/Weak.lean`](Results/Weak.lean) proves dyadic_calls, including the comparison that decides membership, and binary_calls on inputs 2^j. [`Results/Memo.lean`](Results/Memo.lean) gives the explicit top-down variant memo_calls. It counts at most 1+2(p+1)^2 procedure entries including cache hits. A table is an abstract mapping from grid indices to optional answers. [`Results/Words.lean`](Results/Words.lean) bounds the numerators and denominators of the rational registers at reachable control positions. [`Results/MemoCost.lean`](Results/MemoCost.lean) gives the costed rules Priced for this same search. Every frame is annotated with a proof of ordinary reachability. `Memo.annotate` inserts these proofs even for table hits by propagating table soundness, and `Priced.erase` removes annotations. The theorem memo_arithmetic bounds the sum by 8+64(p+1)^2 arithmetic, comparison and random-access slots. All populated indices lie in 1 through p+1 and stored answers have numerator magnitude at most p+2^k and denominator at most 2^k. This is an arithmetic model with an abstract indexed table, without a bit-cost assertion about dictionaries. The strict recursion has the separate Hardy bound below.

[`Results/Temporaries.lean`](Results/Temporaries.lean) gives `ENX.Search.memo_words`. For nonnegative p/2^k set w = k + floor(log₂(p+2)) + 5. Every normalized numerator magnitude and denominator in Scratch is below 2^w. Scratch includes the individual arithmetic expressions used before comparisons, before dividing a fusion sum by two and before forming a reset. For example, reset_step obtains the decrement as the difference of two registers. A positive call has r/2^(−k) = i with 1 ≤ i ≤ p and address i+1. For two such small rational operands, product_room bounds any product of magnitudes by fewer than 2^(2w) units and raw_sum_room bounds the absolute value of either signed sum of cross products by less than 2^(2w+1). These bounds concern the arithmetic expressions. Library internals of rational reduction and implementation costs of the abstract cache are outside the theorem.

[`Results/Recursive.lean`](Results/Recursive.lean) treats the separate corrected Table 3 rule from Section 15 of the unified paper. `ENX.Recursive.recursive_iff` identifies all its evaluations with the exact strict successor in the finite-tree set. Width picks a power w by w/2 < f ≤ w. These search rules are inductive relations. The executable functions remain in [`Results/Cursor.lean`](Results/Cursor.lean). To run independent finite examples, use `python3 -B ../python/search-check.py`.

## Uniform call bound

[`Results/Uniform.lean`](Results/Uniform.lean) proves `ENX.Search.paper_bound` for strict search on all rational inputs and weak search on nondyadics. For input r the denominator q only needs to satisfy q ≤ 2^L. The stronger strict_calls includes existence, correctness and unique count c. Put h = max(1, ceiling r) and t = floor(log₂ q) + 6. Then t + c ≤ H(tower(h+3), t).

[`Results/Clock.lean`](Results/Clock.lean) bounds the returned precision by the number of calls. [`Results/Frames.lean`](Results/Frames.lean) assigns a primary exponent to a call and a smaller secondary exponent at a restart. [`Results/Payment.lean`](Results/Payment.lean) combines the bounds for a child and its continuation by visiting a two-term Cantor normal form. This proof uses no global stack construction. Run `sh inspect-searches.sh` to inspect the exported dependency sets of the integer scanner core, the operational rules and the call bound.

## The reciprocal of the largest gap

**A single successor step.** For $n\ge4$, put $A=\tau_{n-2}$ and $k=h(n-1)$. The [latest note](../papers/supplements/ENX-single-successor.pdf) and [`ENX.narrow_band`](Results/IndexCut.lean) give

$$ F_A(k-1) < h(n) < 1/g(n) < F_{A+1}(2). $$

Here $A+1$ is the ordinal successor. [`ENX.index_cut`](Results/IndexCut.lean) compares all normal indices of hereditary coefficient norm below $k-1$ at inputs from $2$ through $k-1$. The upper comparison `ENX.index_above` requires only an index greater than $A$ and input at least two. `ENX.finite_counter` explains the need for a norm restriction on the other side. [`ENX.Ord.H_strict`](Results/LocalVisit.lean) proves strict monotonicity of the Hardy functions in positive inputs.

[`ENX.gap_input_cut`](Results/SharpInput.lean) proves that the smallest positive input at the upper tower $\tau_{n-1}$ is two for $n\ge3$. The same file extends the diagonal cut to $n=3$. See [SmallWalls.lean](Results/SmallWalls.lean) for the two small cases. Run `sh inspect-index.sh` to inspect the dependencies.

**Exact diagonal cut.** For n ≥ 4 the least positive j for which F_{ε₀}(j) exceeds the reciprocal of the largest gap on the tail starting at n is n−1. The diagonal at n−2 lies strictly below even the maximum tree height h(n). The reciprocal is strictly below F_{τ(n−1)}(3). See `ENX.diagonal_cut`, `ENX.one_shift_bounds` and `ENX.strict_reciprocal`. The conventions and proof are in [*The diagonal cut for the inverse gap*](../papers/supplements/ENX-diagonal-cut.pdf) ([source](../papers/supplements/ENX-diagonal-cut.tex)). This locates the reciprocal between successive diagonal values.

**Constant differences on a grid.** For N ≥ 3, i ≥ 3 and u=N+1−2^(−i), `ENX.grid_additive` proves F_{τ(N−1)}(i−2) ≤ h(u) and 2^(h(u)+1) ≤ F_{τ(N−1)}(i+3). Here both functions are on the same level. [`Results/Pass.lean`](Results/Pass.lean) and [`Amplify.lean`](Results/Amplify.lean) compose implications for strings of consecutive binary ones. [`OneShift.lean`](Results/OneShift.lean) and [`DiagonalCut.lean`](Results/DiagonalCut.lean) specialize to the integer threshold. [`Linear.lean`](Results/Linear.lean) and [`GridLevel.lean`](Results/GridLevel.lean) use the hereditary coefficient norm to reduce the required precision from 2t+2 to t+2.

Run `sh inspect-diagonal.sh` for six dependency checks. Earlier estimates remain as independent checks.

An earlier comparison is `ENX.two_shift_bounds` in [`Results/DescentBudget.lean`](Results/DescentBudget.lean). For n ≥ 4 the diagonal at n−3 is strictly less than the maximum tree height at n, and the reciprocal of the largest gap is at most the diagonal at n−1. [*Dyadic grids and the inverse gap*](../papers/supplements/ENX-grid-gaps.pdf) ([source](../papers/supplements/ENX-grid-gaps.tex)) gives the argument, including the digit and ordinal conventions. The new induction uses the full ordinal label of Rich and reads consecutive binary digits from the translate by one. It does not require the old inverse-gap estimate.

On grid 2^(-i) below N+1, the minimum ordinary outgoing gap occurs uniquely at N+1−2^(-i). [`Results/GridPeak.lean`](Results/GridPeak.lean) proves this, identifies a runner-up and settles the closed interval switch for N ≥ 1. [`Results/PeakScan.lean`](Results/PeakScan.lean) proves the unique worst-case strict output precision and the stopping criterion, even when arbitrary grid nonmembers are admitted. This measures fractional digits and does not settle worst-case bit costs. [`Results/Shell.lean`](Results/Shell.lean) and [`Results/TipBounds.lean`](Results/TipBounds.lean) give additional two-parameter bounds. Run `sh inspect-peak.sh` and `python3 -B ../python/check_peak.py`.

For the original direction of the estimate, see `ENX.largest_gap_upper` in [`Results/Hierarchy.lean`](Results/Hierarchy.lean). For n ≥ 4 it proves the unique maximum at n and both upper inequalities of Theorem 1.2, using the threshold 4 in place of 8. The first upper inequality alone holds for n ≥ 3 by `ENX.hardy_upper` and `ENX.Ord.fast_eq`. For both directions see `ENX.paper_gap_bounds` in [`Results/Lower.lean`](Results/Lower.lean) (n ≥ 8). Its stronger version `ENX.largest_gap_bounds` gives the strict lower estimate with n−4 for n ≥ 5. The ordered domain is the original finite-tree subtype. No function from the executable digit algorithm occurs in the theorem.

The hierarchy follows [ENX, Section 3](https://arxiv.org/pdf/2003.14342#page=9). `ENX.Ord.z` is zero. A normal node a i v denotes ω^a times (i+1), followed by the smaller terms v. `ENX.Ord.OK` enforces strict decrease of the exponents recursively. The descent parameter is positive throughout the applications. Functions on malformed codes or at argument zero are totalized for Lean. No claim about a hierarchy on such inputs is intended.

1. [`Results/CNF.lean`](Results/CNF.lean) proves well-foundedness for descent to smaller normal forms and defines down on the last term. The Boolean inc recognizes successors. At a successor down removes one unit. At a limit it replaces one final power with t copies of the preceding power if the exponent is a successor, or descends in the exponent if that is a limit.
2. [`Results/Hardy.lean`](Results/Hardy.lean) defines H by well-founded recursion and proves visitation, composition on valid concatenations, and monotonicity above the coefficient norm. [`Results/Hierarchy.lean`](Results/Hierarchy.lean) separately defines fast from the iteration and limit rules. The theorem fast_eq proves agreement with H at a power of omega for every normal index and positive numerical input. diagonal uses the tower of height equal to its argument.
3. [`Results/States.lean`](Results/States.lean) derives the exact number of drops from the integer spacing. [`Results/Rank.lean`](Results/Rank.lean) constructs a strictly increasing code through each integer, controlling every hereditary coefficient by one plus the mesh exponent. At state zero the code of a singleton uses j+1 throughout, avoiding a special convention at the first unit.
4. [`Results/Reserve.lean`](Results/Reserve.lean) appends a final copy of ω² after left multiplication by ω². Exhausting it multiplies the numerical argument t by 2^t. [`Results/Inverse.lean`](Results/Inverse.lean) checks the exceptional first target at norm two, starts the comparison at 3, and concludes the reciprocal bound. The upper estimate uses neither the ordinal-cut isomorphism nor an assumed growth comparison.

5. [`Results/Stretch.lean`](Results/Stretch.lean) proves h(x+1) ≥ 2(h(x)+1) for maximum tree height h. [`Results/Rich.lean`](Results/Rich.lean) formalizes downward moves on dyadic meshes and tracks the Hardy estimate on the last exponent. [`Results/Prefix.lean`](Results/Prefix.lean) and [`Results/Power.lean`](Results/Power.lean) raise the label from α to ω^α by copying intervals. `ENX.Stretch.fast_lower` in [`Results/Lower.lean`](Results/Lower.lean) gives F_{τ_m}(t) ≤ h(m+4) whenever 1 ≤ t ≤ h(m+2)+2. Set t = m ≥ 1 to get `ENX.Stretch.height_lower`. See [*A stronger lower bound for the inverse gap*](../papers/supplements/ENX-stronger-gap-bound.pdf) ([source](../papers/supplements/ENX-stronger-gap-bound.tex)) for the proof and a comparison with ENX.

For an extra dependency audit run `sh inspect-bounds.sh`. It checks separate exports of fast, largest_gap_upper and inverse_gap_lower. The first has no dependency on the Hardy function or fusible numbers. Both inequalities use the verified closure theorem. The lower proof has no dependency on the upper estimate or its ordinal rank construction. The script complements the kernel checks.

## Reading the order isomorphism

For x fusible, use an alphabet consisting of a least symbol followed by the fusible values a strictly below x, in their usual order. Its order type is 1 + o(x), where o(x) counts the ordered set below x. The finite Cantor sums over that alphabet form a standard concrete presentation of the ordinal power with base omega and exponent 1 + o(x). `Code.fin` n stores n copies of the least symbol, so fin 0 is the empty sum. `Code.term` a j u stores j+1 copies of a followed by the sum u. Valid requires every subsequent non-bottom symbol to be strictly smaller. `Code.Less` compares first the largest symbol, then its multiplicity, then the remaining sum. Invalid codes are outside the domain of each isomorphism.

`ENX.Cuts.exact_cut` proves a bijection preserving and reflecting strict order from these valid codes onto the extra bottom point none followed by all finite-tree values strictly below x+1. Thus it directly presents the two sides of the recurrence in Theorem 1.5. `ENX.Cuts.final_segment` omits the extra bottom point and allows an arbitrary fusible lower endpoint l < x+1, included. The proofs use no ordinal axioms or external ordinal package. Translating this presentation into another library's ordinal objects would require a bridge.

The proof uses induction over the fusible order. The finite codes enumerate 1−2^(−n). For a term with leading symbol a and stored index j, use the j-th cell above a+1, starting with j=0. The affine map to its child identifies it with a final segment of the cut at a+1. A shift by left addition of a fixed code is strictly increasing and has exactly the desired final segment as image. This supplies the entire cell without a separate limit case.
