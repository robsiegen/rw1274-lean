# Reading the RW proof

The proof bounds maximum weighted completion time for finite inputs of unit
jobs with restarts. It uses the exact algebraic parameters throughout:
R = 1.273985831406252… and Delta = 1.07565030558… . The decimal expansions
here are explanatory; their defining equations and certified rational
enclosures are in [Parameters.lean](RW1274/Parameters.lean).

## A short reading order

1. [Model.lean](RW1274/Model.lean): inspect `Input`, `OfflineSchedule`,
   `CostAtMost`, and the fields of `Execution`. These specify the problem,
   objective, and permitted algorithm traces.
2. [Final.lean](RW1274/Final.lean): read `weighted_completion_bound` for the
   statement and `rw_competitive` for the three results that prove it.
3. [Assembly.lean](RW1274/Assembly.lean): read
   `normalized_upper_bound_from_reductions` for the actual contradiction
   argument. Its three hypotheses are established in the files listed below.
4. [Normalization.lean](RW1274/Normalization.lean): read
   `upperBound_of_normalized` to see why it suffices to bound a critical job
   of weight 1. This is just uniform weight scaling.
5. Follow the structural branch of interest, using the next table.

| Main obligation | Where the substantive argument is |
| --- | --- |
| Property 1: the critical job is lightest in its block | `LightSuffix.impossible` in [LightestReduction.lean](RW1274/LightestReduction.lean) |
| Property 8: earlier completions rule out a counterexample | `Block.light_prior_case`, `Block.medium_prior_case`, `Block.heavy_prior_case` in the three corresponding case files |
| Final chain with no earlier completions | `final_chain_reduction` in [FinalReduction.lean](RW1274/FinalReduction.lean) |

Within Property 8, [PriorAssembly.lean](RW1274/PriorAssembly.lean) selects
the last completed job and splits its weight into the three ranges. It
receives the heavy case as an argument because that case is proved later
in the import order. The final assembly supplies the proved heavy case.

`rw_competitive` calls `upper_bound_from_reductions` with the proved arguments.
The remaining short final theorem writes out the quantifiers hidden by
`UpperBound`; it makes the result easier to inspect.

## Notation used in the code

| Mathematical object | Lean representation |
| --- | --- |
| Input and job labels | `I : Input (Fin N)`; `j : Fin N` |
| Release and weight | `I.release j`, `I.weight j` |
| Online execution and completion time | `E`, `E.finish j` |
| Feasible offline schedule and its cost bound | `O`, `O.CostAtMost V` |
| Exact R and Delta | `p.R`, `p.D`, where `p : Parameters` |
| Unit-weight critical job | `z`, hypotheses `E.Critical z` and `I.weight z = 1` |
| Consecutive final block S | `B : Block E z`, with set `B.jobs` |
| Block size k and first final start s_1 | `B.size`, `B.start` |
| Completion time of z | `B.start + B.size`, by `B.last_finish` |
| Cutoff of an attempt started at t | `q p.R t` |
| Repeated cutoff n_m(t) | `n p.R m t` |
| Last completed job p before s_1 | `C.attempt.job`, for `C : LastCompletion E B.start` |
| Its final start v and completion v+1 | `C.attempt.start`, `C.attempt.finish` |
| Job 0 in Property 1 | `L.zeroAttempt.job`, for a `LightSuffix L` |

In particular, the Lean variable `p : Parameters` is not the paper's job p.
Also, in the local proof `LightSuffix.impossible`, `k` counts only the heavy
tail after job 0, and the local set `S` includes job 0. The file comments
state that local convention explicitly.

`V` need not be OPT: every inequality is proved against any feasible
offline schedule whose cost is at most V. This gives the competitive
comparison without requiring a separate theorem that OPT is attained.

## The contradiction argument

After normalization, suppose that the critical job finishes after R*V.
Choose a maximal consecutive block ending at that job. Property 1 shows
that all block jobs have weight at least 1. The elementary block results
then give 2 <= k <= 9 and s_1 < T.

If any job completed before s_1, Property 8 constructs an
`EarlierCompletionCase`: a pair of proved online and offline bounds.
`earlier_completion_case_bound` makes their ratio strictly less than R,
contradicting the supposed counterexample. Maximality excludes a completion
exactly at s_1 as well.

With earlier completions excluded, the remaining chain has one of two
forms. Either at most k-2 cutoff steps suffice, or all k jobs occur and
the offline lower bound gains a factor Delta. If all k occur but z is
last offline, truncate the analysis at the first interruption to recover
the k-2-step form with a later initial time.

## From scheduling cases to numerical inequalities

[CaseAnalysis.lean](RW1274/CaseAnalysis.lean) lists the possible *numerical
outcomes*, not assumed execution histories. To use a constructor, a case
proof must establish both its timing bound and its offline bound.
[Arithmetic.lean](RW1274/Arithmetic.lean) checks the finite endpoint
inequalities; [CaseBounds.lean](RW1274/CaseBounds.lean) extends them to
every admissible real time by comparing slopes.

| Constructor of `EarlierCompletionCase` | Scheduling situation |
| --- | --- |
| `arrival` | The first S-release is at or after the previous completion, hence at least 1 |
| `lightSpare` | Case 1: w_p < 1/Delta, fewer than k jobs seen after p |
| `lightLast` | Case 1: all k jobs seen, z last among S offline |
| `lightFull` | Case 1: all k jobs seen, z not last offline |
| `mediumArrival` | Case 2: 1/Delta <= w_p < 1, p starts on arrival |
| `mediumCutoff` | Case 2: p arrives at or after the preceding job g's cutoff |
| `bothBefore` | Case 2: g and p both finish before the last S-job offline |
| `mediumPredecessor` | Case 2: g has weight at least 1/Delta^2 and an extra job finishes after the last S-job offline |
| `heavySpare` | Case 3: w_p >= 1, a one-completion history has fewer than k interruptors, possibly after truncation |
| `heavyFull` | Case 3: k interruptors and z not last among H = S union {p} offline |
| `twoSubstantial` | Case 3: another completed job g has weight at least 1/Delta |
| `heavyLightPredecessor` | Case 3: that earlier g has weight below 1/Delta |

`FinalCase.ordinary` and `FinalCase.weighted` are the corresponding two
outcomes for the final chain. The ordinary six-job endpoint is tight:
`six_job_identity` proves n_4(0) = 6(R-1) from R's defining polynomial.
There the exact root matters. The other numerical subcases have slack,
so convenient rational upper bounds strictly below R suffice. These
auxiliary constants never replace R or Delta in the algorithm.

## Why there are several episode files

| File | Role |
| --- | --- |
| [Events.lean](RW1274/Events.lean) | Abstract event bound: a completion with d later interruptions contributes 1/R^d |
| [ExecutionEvents.lean](RW1274/ExecutionEvents.lean) | Relates contiguous actual attempts to those event rules; identifies the next interrupting arrival |
| [FiniteChain.lean](RW1274/FiniteChain.lean) | Proves the cutoff iteration bound from a finite set of strictly earlier parents |
| [Episode.lean](RW1274/Episode.lean) | Completion-free interval whose first job starts on arrival |
| [WaitingEpisode.lean](RW1274/WaitingEpisode.lean) | Same argument when the first job was already waiting |
| [JoinedEpisodes.lean](RW1274/JoinedEpisodes.lean) | Combines episodes around a completion; counts distinct interruptors and derives the 1/R contribution |
| [PriorEpisode.lean](RW1274/PriorEpisode.lean) | Builds the common episode after the last completion before the critical block |
| [HeadEpisode.lean](RW1274/HeadEpisode.lean) | Builds the earlier episode needed in the heavy prior case |
| [JoinedClassification.lean](RW1274/JoinedClassification.lean) | Splits a one-completion history by interruptor count and offline order |

The event order is not suppressed. `Events.lean` stores events backwards
and records the number of later interruptions for each completion.
`JoinedEpisodes.stop_bound` independently composes the two episode bounds
and shows that the second episode contains at least one interruption, so
the intervening unit contributes at most 1/R.

## Scope of the formal result

[TraceConstruction.lean](RW1274/TraceConstruction.lean) builds a finite run
by counting unfinished jobs and distinct future release times. Each step
either completes a job or consumes a future release time. For an input of `N` jobs,
the run has at most `2 * N` attempts in total, including interrupted attempts.

[TraceValidity.lean](RW1274/TraceValidity.lean) proves that the run satisfies
the local rules of `Execution`. [TraceCausality.lean](RW1274/TraceCausality.lean)
compares inputs with different job counts. `arrivalsThrough` records each
released job's numeric label, release time and weight. Mapping labels from
`Fin N` and `Fin M` to natural numbers preserves the tie-breaking order.
Only the original jobs enter each run. The theorem `Run.prefix_labels`
then applies `Run.prefix` to the two sets of active labels.

A dispatch at the observation time is visible. Its finish is visible only
if it has already occurred.

[CausalFinal.lean](RW1274/CausalFinal.lean) applies `weighted_completion_bound`
to the constructed execution. Its theorem `causal_weighted_completion_bound`
takes the input and the offline comparison as arguments and constructs the
online execution internally. The construction uses classical choice.

Within that model, the structural reductions, case exhaustiveness, and
numerical bounds are all proved. No competitive or block property is a
field of `Execution`. Run `lake build` and `lake env lean Audit.lean` to
check the development and its logical dependencies.
