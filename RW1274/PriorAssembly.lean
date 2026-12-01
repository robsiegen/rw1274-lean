import RW1274.MediumPriorCase

/-! # Assembly of the previous-completion cases

The heavy-case interface is proved in `HeavyPriorCase.lean`. The earlier
cases are supplied here by their already verified classification theorems.

`earlier_classification_from_heavy` is a genuine three-way case split
on the weight of the last completed job. Cases 1 and 2 are already proved;
Case 3 is passed as `hheavy` to avoid a circular import while developing it.
`Final.lean` supplies `heavy_prior_classification` and calls the main assembly
directly, so there is no chain of partially discharged upper-bound wrappers.
-/

noncomputable section

namespace RW1274

/-- The remaining Property 8 obligation after Cases 1 and 2: handle a
last completed job of weight at least 1. Proved by `heavy_prior_classification`. -/
def HeavyPriorClassification (p : Parameters) : Prop :=
  ∀ (N : ℕ) (I : Input (Fin N)) (E : Execution I p.R p.D)
    (O : OfflineSchedule I) (V : ℝ) (z : Fin N) (B : Block E z),
    B.Maximal → O.CostAtMost V → E.Critical z → I.weight z = 1 →
    p.R*V < E.finish z → (∀ j ∈ B.jobs, 1 ≤ I.weight j) →
    ∀ C : LastCompletion E B.start, 1 ≤ I.weight C.attempt.job →
      EarlierCompletionCase p B.start V B.size

/-- Select the last completion and split its weight at 1/Delta and 1.
Combine the proved light and medium cases with the supplied heavy case. -/
theorem earlier_classification_from_heavy (p : Parameters)
    (hheavy : HeavyPriorClassification p) : EarlierCompletionClassification p := by
  intro N I E O V z B hmax hV hz hwz hbad hlight hex
  -- All three cases use the same last completion p and differ only in its weight.
  obtain ⟨C⟩ := B.last_completion hmax hex
  by_cases hcw : I.weight C.attempt.job < 1/p.D
  · exact B.light_prior_case p hmax O hV hz hwz hbad hlight C hcw
  · by_cases hcw1 : I.weight C.attempt.job < 1
    · exact B.medium_prior_case p hmax O hV hz hwz hbad hlight C (le_of_not_gt hcw) hcw1
    · exact hheavy N I E O V z B hmax hV hz hwz hbad hlight C (le_of_not_gt hcw1)

end RW1274
