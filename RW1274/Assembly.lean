import RW1274.CaseAnalysis
import RW1274.NoCompletion
import RW1274.Normalization

/-!
# Structural interfaces and modular assembly

The three propositions below describe intermediate proof obligations.
All are proved in subsequent modules: `LightestReduction.lean`,
`LightPriorCase.lean`, `MediumPriorCase.lean`, `HeavyPriorCase.lean`, and
`FinalReduction.lean`. The final assembled theorem is in `Final.lean`.

This is the main proof outline. `normalized_upper_bound_from_reductions`
assumes a strict counterexample, chooses its maximal block, proves the
critical job lightest, excludes all earlier completions using Property 8,
and contradicts the final chain bound. `upper_bound_from_reductions` then
removes normalization. Read that contradiction proof before the individual
case files. `rw_competitive` in `Final.lean` supplies all three obligations.
-/

noncomputable section

namespace RW1274

/-- Property 1: in a strict counterexample the critical job is lightest in
its maximal block. Proved in
`LightestReduction.lean`, including the history classification. -/
def LightestReduction (p : Parameters) : Prop :=
  ∀ (N : ℕ) (I : Input (Fin N)) (E : Execution I p.R p.D)
    (O : OfflineSchedule I) (V : ℝ) (z : Fin N) (B : Block E z),
    B.Maximal → O.CostAtMost V → E.Critical z → I.weight z = 1 →
    p.R*V < E.finish z → ∀ j ∈ B.jobs, 1 ≤ I.weight j

/-- Property 8: a previous completion produces one of the listed cases.
The numerical conclusions are proved in `CaseAnalysis.lean`; exhaustiveness
is proved in `LightPriorCase.lean`, `MediumPriorCase.lean`, and `HeavyPriorCase.lean`. -/
def EarlierCompletionClassification (p : Parameters) : Prop :=
  ∀ (N : ℕ) (I : Input (Fin N)) (E : Execution I p.R p.D)
    (O : OfflineSchedule I) (V : ℝ) (z : Fin N) (B : Block E z),
    B.Maximal → O.CostAtMost V → E.Critical z → I.weight z = 1 →
    p.R*V < E.finish z → (∀ j ∈ B.jobs, 1 ≤ I.weight j) →
    (∃ j, E.finish j < B.start) → EarlierCompletionCase p B.start V B.size

/-- The last interruption-chain split, including the distinct-job count
and the offline ordering alternative. Proved in `FinalReduction.lean`. -/
def FinalChainReduction (p : Parameters) : Prop :=
  ∀ (N : ℕ) (I : Input (Fin N)) (E : Execution I p.R p.D)
    (O : OfflineSchedule I) (V : ℝ) (z : Fin N) (B : Block E z),
    B.Maximal → O.CostAtMost V → E.Critical z → I.weight z = 1 →
    p.R*V < E.finish z → (∀ j ∈ B.jobs, 1 ≤ I.weight j) →
    (∀ j, B.start < E.finish j) → FinalCase p B.start V B.size

/-- Main contradiction argument. The three supplied results first make z
lightest in S, then exclude earlier completions, then bound the remaining
chain. All branches compare C_z = s_1+k with the same exact R*V. -/
theorem normalized_upper_bound_from_reductions (p : Parameters)
    (hlightest : LightestReduction p)
    (hearlier : EarlierCompletionClassification p)
    (hfinal : FinalChainReduction p) : NormalizedUpperBound p := by
  intro N I E O V z hV hz hwz
  by_contra hn
  have hbad : p.R*V < E.finish z := lt_of_not_ge hn
  -- Choose the maximal run of final unit attempts ending at z.
  obtain ⟨B, hmax⟩ := E.exists_maximal_block z
  -- Property 1 rules out a last lighter job inside this block.
  have hlight := hlightest N I E O V z B hmax hV hz hwz hbad
  -- With all S-weights at least 1, the basic block bounds give 2 <= k <= 9.
  have hk2 := B.size_ge_two p hmax O hV hlight hbad
  have hk9 := B.size_le_nine p hmax O hV hlight hbad
  have hVpos : 0 < V := (mul_pos (I.weight_pos z) (O.finish_pos z)).trans_le (hV z)
  -- Property 8: any earlier completion produces a strictly subcritical
  -- ratio. Maximality also excludes a completion exactly at the block start.
  have hnone : ∀ j, B.start < E.finish j := by
    intro j
    by_contra hj
    have hjs : E.finish j ≤ B.start := le_of_not_gt hj
    have hlt : E.finish j < B.start := lt_of_le_of_ne hjs (hmax j)
    have hc := hearlier N I E O V z B hmax hV hz hwz hbad hlight ⟨j, hlt⟩
    have hb := earlier_completion_case_bound p hVpos hk2 hk9 hc
    linarith [B.last_finish]
  -- Only the completion-free chain remains. Its exact bound contradicts
  -- the assumed strict violation at C_z = B.start + B.size.
  have hc := hfinal N I E O V z B hmax hV hz hwz hbad hlight hnone
  have hb := final_case_bound p hVpos hk2 hk9 hc
  linarith [B.last_finish]

/-- Remove weight normalization from the preceding contradiction proof.
This theorem accepts three intermediate obligations; `rw_competitive`
in `Final.lean` supplies their proved instances directly. -/
theorem upper_bound_from_reductions (p : Parameters)
    (hlightest : LightestReduction p)
    (hearlier : EarlierCompletionClassification p)
    (hfinal : FinalChainReduction p) : UpperBound p :=
  upperBound_of_normalized p
    (normalized_upper_bound_from_reductions p hlightest hearlier hfinal)

end RW1274
