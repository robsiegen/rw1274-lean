import RW1274.Block
import RW1274.Predecessor

/-! # Block properties following from lightness (Properties 2--5)

Assume the block jobs all have weight at least the normalized weight 1
and that z violates the exact R bound. Then a block job arrived early,
the block starts with an interruption, and its size lies between 2 and 9.
The last theorem packages Property 5 with all its prerequisites derived.
These results are used after `lightest_reduction`, not in its proof.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} (p : Parameters)
variable {E : Execution I p.R p.D} {z : J} (B : Block E z)

theorem Block.job_unfinished_at_start {j : J} (hj : j ∈ B.jobs) : B.start < E.finish j := by
  obtain ⟨i, rfl⟩ := B.mem_jobs.mp hj
  rw [B.timing]
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

/-- If every S-job arrived at or after s_1, offline capacity would already
give V >= s_1+k. Thus a counterexample has an earlier arriving S-job. -/
theorem Block.early_job_of_counterexample (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) : ∃ j ∈ B.jobs, I.release j < B.start := by
  classical
  by_contra hn
  have hr : ∀ j ∈ B.jobs, B.start ≤ I.release j := by
    intro j hj
    by_contra h
    exact hn ⟨j, hj, lt_of_not_ge h⟩
  have hp := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
    (show (0 : ℝ) ≤ 1 by norm_num) hr hlight
  rw [B.card_jobs, one_mul] at hp
  have hVpos : 0 < V := (mul_pos (I.weight_pos z) (O.finish_pos z)).trans_le (hV z)
  have hm := mul_le_mul_of_nonneg_right p.R_gt_one.le hVpos.le
  rw [one_mul] at hm
  linarith [B.last_finish]

/-- A pending S-job forces a predecessor at s_1. Maximality rules out
a completion there, so that predecessor is interrupted. -/
theorem Block.start_interrupts (hmax : B.Maximal) {j : J}
    (hj : j ∈ B.jobs) (hr : I.release j < B.start) :
    ∃ a ∈ E.attempts, a.finish = B.start ∧ a.finish < a.start+1 := by
  obtain ⟨b, hb, hbj, hbc, hbs, hbf⟩ := B.attempt_for ⟨0, B.size_pos⟩
  norm_num at hbs
  obtain ⟨a, ha, hab⟩ := E.predecessor_at_start hb
    (show I.release j < b.start by linarith)
    (show b.start < E.finish j by linarith [B.job_unfinished_at_start p hj])
  have has : a.finish = B.start := by linarith
  have hnc : ¬a.Complete := by
    intro hc
    have hf := E.completed_exact a ha hc
    exact hmax a.job (by linarith)
  refine ⟨a, ha, has, ?_⟩
  exact lt_of_le_of_ne (E.duration a ha).2 hnc

/-- The block begins with an interruption, so its start precedes the horizon. -/
theorem Block.start_lt_T (hmax : B.Maximal) (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) : B.start < T p.R := by
  obtain ⟨j, hj, hr⟩ := B.early_job_of_counterexample p O hV hlight hbad
  obtain ⟨a, ha, has, hshort⟩ := B.start_interrupts p hmax hj hr
  have hh := E.interrupted_before_T p.R_gt_one ha hshort
  linarith

/-- A one-job block is impossible: its only job starts on arrival, whereas
a counterexample requires an S-job to have arrived before the block start. -/
theorem Block.size_ge_two (hmax : B.Maximal) (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) : 2 ≤ B.size := by
  obtain ⟨j, hj, hr⟩ := B.early_job_of_counterexample p O hV hlight hbad
  obtain ⟨i, hi⟩ := B.mem_jobs.mp hj
  by_contra hn
  have hsize : B.size = 1 := by have := B.size_pos; omega
  have hi0 : (i : ℕ) = 0 := by have := i.isLt; omega
  have hieq : i = ⟨0, B.size_pos⟩ := Fin.ext hi0
  rw [← hi, hieq, B.first_starts_on_arrival hmax] at hr
  exact lt_irrefl _ hr

/-- Capacity gives V >= k; a violation at C_z = s_1+k then forces
s_1 > k*(R-1). -/
theorem Block.start_lower_bound (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) : (B.size : ℝ)*(p.R-1) < B.start := by
  have hp := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
    (show (0 : ℝ) ≤ 1 by norm_num) (fun j _ => I.release_nonneg j) hlight
  rw [B.card_jobs, zero_add, one_mul] at hp
  have hm := mul_le_mul_of_nonneg_left hp p.R_pos.le
  linarith [B.last_finish]

/-- Together with s_1 < T, the previous lower bound restricts k to at most 9. -/
theorem Block.size_le_nine (hmax : B.Maximal) (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) : B.size ≤ 9 := by
  exact p.nine_jobs (B.start_lower_bound p O hV hlight hbad)
    (B.start_lt_T p hmax O hV hlight hbad)

/-- Property 5 with all numerical prerequisites supplied: every job of
weight at least 1/Delta still unfinished at s_1 belongs to S. -/
theorem Block.property_five (hmax : B.Maximal) (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) (hz : E.Critical z) (hwz : I.weight z = 1)
    {j : J} (hwj : 1/p.D ≤ I.weight j) (hu : B.start < E.finish j) : j ∈ B.jobs := by
  have hs := B.start_lt_T p hmax O hV hlight hbad
  have hk := B.size_le_nine p hmax O hV hlight hbad
  have hsmall := p.small_critical_completion (E.finish_pos z).le B.last_finish hs hk
  exact B.unfinished_heavy_mem p.D_pos hz hwz hsmall hwj hu

end RW1274
