import RW1274.HeavyPriorCase

/-! # The exact competitive bound and its proof dependencies

Start here for the final statement, and in `Model.lean` for its hypotheses.
`rw_competitive` supplies all three structural results directly to
`upper_bound_from_reductions` in `Assembly.lean`. The actual contradiction
argument is `normalized_upper_bound_from_reductions` in that same file.
`upperBound_of_normalized` in `Normalization.lean` removes weight normalisation.

The ratio throughout is the algebraic `p.R`, with threshold `p.D` (Delta).
The project name RW1274 reflects the rounded label used in the paper; no
separate rounded competitive bound is needed. To fix one certified pair,
apply `weighted_completion_bound parameters`.

All structural obligations are proved. As explained in `Model.lean`, the
theorem assumes a trace satisfying `Execution`; constructing such a trace
for every input is outside this project. See `PROOF_GUIDE.md` for a reading order.
-/

noncomputable section

namespace RW1274

/-- Assemble the exact upper bound from the three proved reductions.
The arguments, in order, are Property 1, Property 8 (all three weight cases),
and the final completion-free chain. The `UpperBound` abbreviation is defined
in `Normalization.lean`; `weighted_completion_bound` below writes it out. -/
theorem rw_competitive (p : Parameters) : UpperBound p :=
  upper_bound_from_reductions p
    (lightest_reduction p)
    (earlier_classification_from_heavy p (heavy_prior_classification p))
    (final_chain_reduction p)

/-- Main result: every job's weighted completion time is at most `p.R * V`,
for any feasible offline schedule of cost at most `V`. Taking the maximum
over jobs gives the exact competitive ratio against every offline schedule.
This explicit statement is an application of `rw_competitive`, not another
case of the proof. Neither criticality nor unit weight is assumed here. -/
theorem weighted_completion_bound (p : Parameters) {N : ℕ}
    (I : Input (Fin N)) (E : Execution I p.R p.D) (O : OfflineSchedule I)
    {V : ℝ} (hV : O.CostAtMost V) (j : Fin N) :
    I.weight j*E.finish j ≤ p.R*V :=
  rw_competitive p N I E O V hV j

end RW1274
