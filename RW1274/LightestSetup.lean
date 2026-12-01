import RW1274.LightSuffix
import RW1274.HeavyCount
import RW1274.Predecessor

/-! # Exact reductions for a last lighter job

The first lemmas compare the exact parameters and cutoff expressions.
The scheduling part shows that job 0 has weight at least 1/Delta, and that
all jobs of weight at least 1/R finish early offline. `LightSuffix.impossible`
in the next file uses these facts to trace only the immediate predecessors
of job 0's final attempt.
-/

noncomputable section

namespace RW1274

namespace Parameters

theorem D_lt_R (p : Parameters) : p.D < p.R := by
  have hd := p.D_upper
  have hr := p.R_lower
  norm_num [Dhi, Rlo] at hd hr
  linarith

/-- A job of weight at least 1/Delta is also above Delta/R; it would
interrupt any job of weight below 1/R before that job's cutoff. -/
theorem threshold_one (p : Parameters) : p.D/p.R ≤ 1/p.D := by
  apply (div_le_div_iff₀ p.R_pos p.D_pos).2
  have hD := p.D_gt_one
  have hcube := p.D_cube_lt_R
  have hpos := mul_nonneg (sq_nonneg p.D) (sub_nonneg.mpr hD.le)
  nlinarith

/-- The same useful threshold implication after one further possible
weight loss by a factor Delta; it follows from Delta^3 < R. -/
theorem threshold_two (p : Parameters) : p.D/p.R ≤ 1/p.D^2 := by
  apply (div_le_div_iff₀ p.R_pos (sq_pos_of_pos p.D_pos)).2
  nlinarith [p.D_cube_lt_R]

theorem cutoff_mul (p : Parameters) (t : ℝ) : p.R*q p.R t = t+2-p.R := by
  unfold q
  field_simp [p.R_pos.ne']

theorem cutoff_before_start (p : Parameters) {t : ℝ} (ht : 1 ≤ t) :
    q p.R (t-1) ≤ t := by
  have hh := cutoff_before_completion p.R_gt_one (show 0 ≤ t-1 by linarith)
  linarith

/-- The numerical contradiction for a three-job history whose earlier
interrupted attempt starts on arrival at a. -/
theorem light_interruption_arrival (p : Parameters) {a : ℝ} (ha : 0 ≤ a) :
    q p.R a+3 < p.R*(a+3) := by
  have hr := p.R_lower
  norm_num [Rlo] at hr
  have hsq : 1 ≤ p.R^2 := by nlinarith [p.R_gt_one]
  have hm := mul_nonneg ha (sub_nonneg.mpr hsq)
  have hq := p.cutoff_mul a
  have hh : 3*p.R^2-2*p.R-2 > 0 := by
    nlinarith [sq_nonneg (p.R-12739858/10000000)]
  apply (mul_lt_mul_iff_of_pos_left p.R_pos).mp
  nlinarith

/-- The corresponding contradiction when that attempt starts after a
completion at a; the earlier cutoff gives the offline release bound. -/
theorem light_interruption_completion (p : Parameters) {a : ℝ} (ha : 1 ≤ a) :
    q p.R a+3 < p.R*(q p.R (a-1)+3) := by
  have hr := p.R_lower
  norm_num [Rlo] at hr
  have hq := p.cutoff_mul a
  have hq' := p.cutoff_mul (a-1)
  have hmul := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr p.R_gt_one.le)
  have hpoly : 2*p.R^2-3 > 0 := by
    nlinarith [sq_nonneg (p.R-12739858/10000000)]
  apply (mul_lt_mul_iff_of_pos_left p.R_pos).mp
  nlinarith

end Parameters

variable {J : Type*} {I : Input J} (p : Parameters) {E : Execution I p.R p.D}
  {z : J} (L : LightSuffix E z) (O : OfflineSchedule I) {V : ℝ}

/-- Job 0 must have weight at least 1/Delta. Otherwise all heavy tail
arrivals would have to occur after its cutoff, already forcing the R bound. -/
theorem LightSuffix.zero_weight (hV : O.CostAtMost V)
    (hbad : p.R*V < E.finish z) : 1/p.D ≤ I.weight L.zeroAttempt.job := by
  classical
  have ha0 : 0 ≤ L.zeroAttempt.start :=
    (I.release_nonneg _).trans (E.released _ L.zero_mem)
  have hearly : ∃ j ∈ L.tail.jobs, I.release j < q p.R L.zeroAttempt.start := by
    by_contra hn
    push Not at hn
    have hv := O.weighted_lower_bound hV L.tail.jobs ⟨z, L.tail.critical_mem⟩
      (show (0 : ℝ) ≤ 1 by norm_num) hn L.tail_heavy
    rw [one_mul, L.tail.card_jobs] at hv
    have hk : (1 : ℝ) ≤ L.tail.size := by exact_mod_cast L.tail.size_pos
    have hm := mul_nonneg (sub_nonneg.mpr p.R_gt_one.le) (sub_nonneg.mpr hk)
    have hmul := mul_le_mul_of_nonneg_left hv p.R_pos.le
    have hq := p.cutoff_mul L.zeroAttempt.start
    linarith [L.critical_time]
  obtain ⟨j, hj, hrq⟩ := hearly
  have hr := L.tail_released_after hj
  have he : I.release j < L.zeroAttempt.finish := by
    have hq := cutoff_before_completion p.R_gt_one ha0
    have hc := L.zero_complete
    unfold Attempt.Complete at hc
    linarith
  have hw := E.no_missed_interruption _ L.zero_mem j hr he hrq
  apply (div_le_iff₀ p.D_pos).2
  linarith [L.tail_heavy j hj]

/-- Apply the three-heavy-job lemma to the extracted tail and retain a
last offline tail job of weight at least 1 as the capacity witness. -/
theorem LightSuffix.heavy_data [Fintype J] (hV : O.CostAtMost V)
    (hbad : p.R*V < E.finish z) :
    ∃ last ∈ L.tail.jobs,
      (∀ j, 1/p.R ≤ I.weight j → O.finish j ≤ O.finish last) ∧
      O.finish last ≤ V ∧
      (Finset.univ.filter (fun j => 1/p.R ≤ I.weight j)).card ≤ 3 := by
  have hb : p.R*V < L.zeroAttempt.start+L.tail.jobs.card+1 := by
    simpa [L.tail.card_jobs, L.critical_time] using hbad
  obtain ⟨last, hl, hall, _, hcard⟩ := three_heavy_jobs p O hV L.tail.jobs
    ⟨z, L.tail.critical_mem⟩ (fun j hj => (L.tail_released_after hj).le) L.tail_heavy hb
  refine ⟨last, hl, hall, ?_, hcard⟩
  have hm := mul_le_mul_of_nonneg_right (L.tail_heavy last hl) (O.finish_pos last).le
  rw [one_mul] at hm
  exact hm.trans (hV last)

/-- Job 0 and all tail jobs count toward the three-heavy-job limit,
leaving at most two jobs in the tail. -/
theorem LightSuffix.size_le_two [Fintype J] (hV : O.CostAtMost V)
    (hbad : p.R*V < E.finish z) : L.tail.size ≤ 2 := by
  classical
  have hw := L.zero_weight p O hV hbad
  obtain ⟨_, _, _, _, hcard⟩ := L.heavy_data p O hV hbad
  have hDR : 1/p.R ≤ 1/p.D :=
    div_le_div_of_nonneg_left (by norm_num) p.D_pos p.D_lt_R.le
  have hR1 : 1/p.R ≤ 1 := (div_le_iff₀ p.R_pos).2 (by linarith [p.R_gt_one])
  have hsub : insert L.zeroAttempt.job L.tail.jobs ⊆
      Finset.univ.filter (fun j => 1/p.R ≤ I.weight j) := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hDR.trans hw
    · exact hR1.trans (L.tail_heavy j hj)
  have hh := (Finset.card_le_card hsub).trans hcard
  rw [Finset.card_insert_of_notMem L.zero_not_tail, L.tail.card_jobs] at hh
  omega

/-- A job exceeding the rejection threshold cannot be waiting strictly
before the end of an abandoned attempt. -/
theorem Execution.release_after_abandoned {a : Attempt J} (ha : a ∈ E.attempts)
    (hshort : a.finish < a.start+1) {j : J}
    (hw : p.D*I.weight a.job < I.weight j) (hu : a.finish < E.finish j) :
    a.finish ≤ I.release j := by
  have hwa := I.weight_pos a.job
  have hD := p.D_gt_one
  have hr : a.start < I.release j := E.heavier_pending_released_after_start ha
    (by nlinarith) ((E.duration a ha).1.trans hu)
  by_contra hn
  have hjf : I.release j < a.finish := lt_of_not_ge hn
  have hi := (E.interruption a ha hshort).1
  have hh := E.no_missed_interruption a ha j hr hjf (hjf.trans hi)
  linarith

/-- If all selected jobs precede a unit-weight job offline, their weights
do not weaken the capacity bound. -/
theorem OfflineSchedule.selected_capacity {last : J} (hlast : 1 ≤ I.weight last)
    (hV : O.CostAtMost V) (S : Finset J) (hS : S.Nonempty) {r : ℝ}
    (hr : ∀ j ∈ S, r ≤ I.release j)
    (hbefore : ∀ j ∈ S, O.finish j ≤ O.finish last) : r+S.card ≤ V := by
  obtain ⟨j, hj⟩ := hS
  have hrd : r ≤ O.finish last := by
    have := hr j hj
    have := O.released j
    have := hbefore j hj
    linarith
  simpa using O.before_job_lower_bound hV S last (by norm_num : (0 : ℝ) ≤ 1)
    hlast hrd hr hbefore

end RW1274
