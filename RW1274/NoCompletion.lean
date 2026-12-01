import RW1274.BlockBounds

/-! # Properties 6 and the arrival part of Property 7

Intervals here exclude their left endpoint: a completion exactly at the
initial time is allowed and has already been accounted for.

`only_block_started` keeps every intervening start inside S once an
S-job is pending. `first_arrival_starts` additionally proves that the first
release of S starts an S-job immediately. Together they allow a real trace
segment to be packaged as an `Episode`, with at most k distinct jobs.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} (p : Parameters)
variable {E : Execution I p.R p.D} {z : J} (B : Block E z)

/-- No job completes in the half-open interval (a,b]. A completion at a
is permitted, which is essential when the interval starts just after p. -/
def Execution.NoCompletions (E : Execution I p.R p.D) (a b : ℝ) : Prop :=
  ∀ j, a < E.finish j → b < E.finish j

/-- Once an S-job is pending, heaviest starts and criticality force every
start up to s_1 to use an S-job, provided no intervening job completes. -/
theorem Block.only_block_started (hz : E.Critical z) (hwz : I.weight z = 1)
    (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j) {t : ℝ}
    (hnc : E.NoCompletions p t B.start) {j : J} (hj : j ∈ B.jobs)
    (hr : I.release j ≤ t) {a : Attempt J} (ha : a ∈ E.attempts)
    (hat : t ≤ a.start) (has : a.start ≤ B.start) : a.job ∈ B.jobs := by
  have hweight := E.heaviest_start a ha j (hr.trans hat)
    (has.trans_lt (B.job_unfinished_at_start p hj))
  have hheavy : I.weight z ≤ I.weight a.job := by rw [hwz]; exact (hlight j hj).trans hweight
  have hcrit := E.heavy_finishes_by_critical hz hheavy
  have hunfinished := hnc a.job (hat.trans_lt (E.no_work_after_finish a ha))
  by_contra hout
  have hlate := B.outside_late hout hunfinished
  linarith

/-- In the completion-free interval beginning at r_S, the first S-arrival
starts an S-job immediately. Otherwise the running outsider would have
weight at least 1/Delta and Property 5 would force it into S too. -/
theorem Block.first_arrival_starts (hmax : B.Maximal) (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (hbad : p.R*V < E.finish z) (hz : E.Critical z) (hwz : I.weight z = 1)
    {t : ℝ} {j : J} (hj : j ∈ B.jobs) (hrj : I.release j = t)
    (hreleases : ∀ i ∈ B.jobs, t ≤ I.release i)
    (hts : t < B.start) (hnc : E.NoCompletions p t B.start) :
    ∃ a ∈ E.attempts, a.start = t ∧ a.job ∈ B.jobs := by
  obtain ⟨a, ha, hast, hatf⟩ := E.nonidle j t hrj.le
    (hts.trans (B.job_unfinished_at_start p hj))
  have hstart : a.start = t := by
    by_contra hne
    have hastlt : a.start < t := lt_of_le_of_ne hast hne
    obtain ⟨b, hb, hbj, hbc, hbs, hbf⟩ := B.attempt_for ⟨0, B.size_pos⟩
    norm_num at hbs
    have hafs : a.finish ≤ B.start := by
      have hh := E.earlier_end_le ha hb (show a.start < b.start by linarith)
      linarith
    have hnc_a : ¬a.Complete := by
      intro hc
      have hcj := E.completed_exact a ha hc
      have hh := hnc a.job (by linarith)
      linarith
    have hshort : a.finish < a.start+1 := lt_of_le_of_ne (E.duration a ha).2 hnc_a
    have hcut := (E.interruption a ha hshort).1
    have hw := E.no_missed_interruption a ha j (by linarith) (by linarith) (by linarith)
    have hwa : 1/p.D ≤ I.weight a.job := by
      apply (div_le_iff₀ p.D_pos).2
      linarith [hlight j hj]
    have hafinal := E.attempt_finish_le_job_finish ha
    have hu := hnc a.job (by linarith)
    have hmem := B.property_five p hmax O hV hlight hbad hz hwz hwa hu
    have hrelease := hreleases a.job hmem
    have har := E.released a ha
    linarith
  refine ⟨a, ha, hstart, ?_⟩
  exact B.only_block_started p hz hwz hlight hnc hj hrj.le ha hstart.ge (by linarith)

end RW1274
