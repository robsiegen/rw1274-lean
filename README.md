# RW1274: Lean formalisation of the upper bound

This repository formalises the upper-bound argument for identical processing
times from **[Minimizing the Weighted Makespan with Restarts on a Single
Machine](https://arxiv.org/abs/2510.09589)** by Aflatoun Amouzandeh, Klaus Jansen,
Lis Pirotton, Rob van Stee, and Corinna Wambsganz.

The proof is checked with **Lean 4.36.0 and Mathlib v4.36.0**. Its original
manuscript source was `alg1274(2).tex`. The final theorem has **no unproved
structural hypotheses**. No
`sorry`, admitted theorem, or custom axiom is used.

The exact ratio is `R = 1.273985831406252…`. The positive threshold
satisfies `Delta^4 = (3 + 3/R)/4`, so `Delta = 1.07565030558…`. Both parameters
are constructed by proved intermediate-value arguments, with exact rational
enclosures. Decimal values are explanatory; the proofs use exact arithmetic.

## Reading the proof

Read [PROOF_GUIDE.md](PROOF_GUIDE.md) for the mathematical outline, notation
map, and correspondence between the case constructors and the manuscript.
For a first pass, open `Model.lean`, `Final.lean`, then `Assembly.lean`.
The module comments explain each file's purpose; declaration comments and
short comments at the longer case splits explain the main proof steps.

The namespace and archive name retain the paper's rounded label RW1274.
Every final bound uses the exact algebraic `R`; there is no separate theorem
for its rounded decimal presentation.

## Main theorems

Open **`RW1274/Final.lean`** for the final statements:

- `weighted_completion_bound`: the exact algebraic competitive ratio, for
  any parameters satisfying the certified defining equations and enclosures.
- `rw_competitive`: the same bound packaged as the proposition `UpperBound`.
  Its proof directly supplies the lightest-job reduction, the earlier-completion
  classification, and the final-chain reduction to the main assembly theorem.

Use `weighted_completion_bound parameters` to specialize to the certified
parameter pair. This does not round either parameter.

The statement quantifies over an arbitrary finite unit-job input, an RW
execution satisfying the local scheduling rules, any feasible offline
schedule, and any upper bound `V` on that schedule's weighted completion
times. It proves, for every job `j`,

```text
I.weight j * E.finish j <= R * V
```

This bounds RW's maximum weighted completion time against every feasible
offline schedule. An existence theorem for an optimal offline schedule is
therefore unnecessary.

`normalized_upper_bound_from_reductions` in `RW1274/Assembly.lean` is the
main contradiction argument. `upper_bound_from_reductions` removes weight
normalization, and `rw_competitive` in `RW1274/Final.lean` supplies the three
proved structural results. Intermediate propositions are proof obligations,
all discharged in that final assembly.

Earlier versions passed through three additional wrappers as obligations
were discharged incrementally. Those wrappers have been removed. The
substantive structural proofs and the execution specification are unchanged.

## Build and audit

The project pins Lean and mathlib to **v4.36.0**. `lake-manifest.json` pins
the dependency commits. After installing Lean through elan, open this
directory in VS Code or run:

```text
lake exe cache get
lake build
lake env lean Audit.lean
```

Extract the archive into a fresh directory, then open its `rw1274` folder
as the project in VS Code. The included `lean-toolchain` selects
Lean 4.36.0; no Lean 4.19 installation is needed. Keep `lakefile.toml` and
`lake-manifest.json` with the source files so that mathlib matches Lean.
The [Lean community project instructions](https://leanprover-community.github.io/install/project.html)
explain project setup. Fetching the cache avoids rebuilding mathlib.

`Audit.lean` prints the final theorem statements and their logical axioms.
The reported axioms are Lean's standard `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorryAx` or custom axiom. No proof calls the
earlier Python numerical checker, uses floating-point arithmetic as
evidence, or trusts an external solver.

The archive includes `verification-build.txt` and `verification-axioms.txt`
from the successful verification run. Rebuilding the source is the
authoritative check.

## Correspondence with the manuscript

| Component | Verified result | Principal source files |
| --- | --- | --- |
| Parameters | Existence, certified enclosures, threshold inequalities | `Parameters.lean` |
| Cutoff recurrence | Exact formula for `n_m`, monotonicity, interruption horizon | `Basic.lean` |
| Event-order lemma | Contribution of each completion according to subsequent interruptions; strictness | `Events.lean`, `ExecutionEvents.lean` |
| Offline bounds | Capacity of disjoint unit intervals; weighted and last-job lower bounds | `Offline.lean` |
| Critical block | Existence of a maximal block; separation and cardinality | `Block.lean`, `MaximalBlock.lean` |
| Property 1 | Last lighter job, three-heavy-job bound, exhaustive predecessor cases | `LightSuffix.lean`, `HeavyCount.lean`, `LightestSetup.lean`, `LightestReduction.lean` |
| Properties 2–5 | Early release, arrival start, preceding interruption, `2 <= k <= 9`, unfinished-heavy-job property | `BlockBounds.lean`, `Predecessor.lean` |
| Completion-free episodes | Only selected jobs start; distinct-job interruption count | `NoCompletion.lean`, `FiniteChain.lean`, `Episode.lean`, `WaitingEpisode.lean` |
| Property 8, Cases 1 and 2 | Full history and offline-order classifications | `PriorEpisode.lean`, `LightPriorCase.lean`, `MediumPriorCase.lean` |
| Property 8, Case 3 | One-completion count, full-chain ordering, possible second completion | `JoinedEpisodes.lean`, `JoinedClassification.lean`, `HeadEpisode.lean`, `PriorCount.lean`, `HeavyPriorCase.lean` |
| Numerical inequalities | All finite endpoint checks and bounds for arbitrary real times; exact `k = 6` identity | `Arithmetic.lean`, `CaseBounds.lean`, `CaseAnalysis.lean` |
| Final chain | Both offline-order alternatives derived from actual executions | `FinalReduction.lean` |
| Final theorem | Weight normalisation, direct assembly, exact bound | `Normalization.lean`, `Assembly.lean`, `PriorAssembly.lean`, `Final.lean` |

Every source filename in this table is inside `RW1274/`.

## Formalisation choices

`Model.lean` defines a mathematical trace semantics. A finite input has
nonnegative real release times, positive real weights, and unit processing
times. An execution is a finite list of positive-duration attempts obeying
release feasibility, nonoverlap, non-idling, heaviest starts, the strict
weight and cutoff tests, and completion of each job. An interrupted attempt
does not contribute processing to the job's final unit attempt.

The execution definition contains only local rules. It does not assume a
competitive bound, a lightest critical job, a block-size bound, an
interruption-count bound, or any of the proof's history classifications.

This is a proof about those mathematical executions. A computable scheduler
implementation, or a separate construction and termination proof of its
execution trace for every input, is not included. Arbitrary real data and
the exact algebraic parameters are represented noncomputably, as usual in
mathematical Lean developments.

Equal-weight choices may be resolved arbitrarily. Heaviest starts handle
simultaneous arrivals. An arrival exactly at the cutoff does not interrupt.
Completion-free intervals exclude their left endpoint; a completion at
that endpoint may start a new episode.

The proof follows the manuscript's structure with two useful refinements:

- Property 1 traces the immediate predecessors of the last lighter job,
  avoiding a separate definition of its maximal heavy-processing interval.
- Case 3 counts distinct interrupting arrivals in the episodes before and
  after a completion. Their disjointness proves the count and the `1/R`
  contribution without an implicit assumption about event order.

The argument does not require a minimal-counterexample hypothesis: it
rules out any strict counterexample satisfying the execution rules.

The lower-bound constructions are outside this project. The uploaded
manuscript has not been modified.

## License and citation

The formalization is licensed under the [Apache License 2.0](LICENSE).
Dependencies retain their own licenses. The paper is linked above and is
not included in this repository. See [CITATION.cff](CITATION.cff) for citation
metadata for this formalization and its source paper.
