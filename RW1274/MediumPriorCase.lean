import RW1274.LightPriorCase

/-! # Property 8, Case 2: the last completion has intermediate weight

The weight range is 1/Delta <= w_p < 1. After the common arrival case,
inspect how p's final attempt starts. If it starts on arrival, include p
with S in the offline bound. Otherwise inspect the preceding completion g:
either p arrived after g's cutoff or g has weight at least 1/Delta^2.
`two_extra_alternative` handles the two possible offline orderings of g and p.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J}

/-- Two extra jobs x,y of weight at least 1/d give an offline alternative:
either both precede the last S-job, forcing V >= |S|+2, or one follows
it, forcing d*V >= r+|S|+1. Their own release times may be earlier than r. -/
theorem OfflineSchedule.two_extra_alternative (O : OfflineSchedule I) {V r d : ℝ}
    (hV : O.CostAtMost V) (S : Finset J) (hS : S.Nonempty)
    (hr : ∀ j ∈ S, r ≤ I.release j) (hw : ∀ j ∈ S, 1 ≤ I.weight j)
    {x y : J} (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hd : 0 < d) (hwx : 1/d ≤ I.weight x) (hwy : 1/d ≤ I.weight y) :
    (S.card : ℝ)+2 ≤ V ∨ r+S.card+1 ≤ d*V := by
  classical
  obtain ⟨last, hl, hmax, hlate⟩ := O.exists_late_job S hS hr
  have hlastV : O.finish last ≤ V := by
    have hh := mul_le_mul_of_nonneg_right (hw last hl) (O.finish_pos last).le
    rw [one_mul] at hh
    exact hh.trans (hV last)
  have after {j : J} (hwj : 1/d ≤ I.weight j) (hj : O.finish last < O.finish j) :
      r+S.card+1 ≤ d*V := by
    have hn : last ≠ j := by intro he; subst j; exact lt_irrefl _ hj
    have hsep := O.separated last j hn
    have hgap : O.finish last+1 ≤ O.finish j := by
      rcases hsep with h | h
      · exact h
      · linarith
    have hwm := (div_le_iff₀ hd).mp hwj
    have hm := mul_le_mul_of_nonneg_right hwm (O.finish_pos j).le
    have hv := mul_le_mul_of_nonneg_left (hV j) hd.le
    nlinarith only [hgap, hlate, hm, hv]
  -- Split the two extra jobs by whether they finish before the last S-job.
  by_cases hxb : O.finish x ≤ O.finish last
  · by_cases hyb : O.finish y ≤ O.finish last
    · left
      let F := insert x (insert y S)
      have hxF : x ∉ insert y S := by simp only [Finset.mem_insert]; tauto
      have hcard : F.card = S.card+2 := by
        rw [Finset.card_insert_of_notMem hxF, Finset.card_insert_of_notMem hy]
      have hbound := O.capacity F (r := 0) (O.finish_pos last).le
        (fun j _ => I.release_nonneg j) (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hxb
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hyb
          · exact hmax j hj)
      rw [hcard, Nat.cast_add, Nat.cast_ofNat] at hbound
      linarith
    · exact Or.inr (after hwy (lt_of_not_ge hyb))
  · exact Or.inr (after hwx (lt_of_not_ge hxb))

variable (p : Parameters) {E : Execution I p.R p.D} {z : J}

/-- Property 8, Case 2: the last completed job has weight in [1/Delta,1).
Inspect its start reason and, if necessary, the preceding completed job g. -/
theorem Block.medium_prior_case (B : Block E z) (hmax : B.Maximal)
    (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V)
    (hz : E.Critical z) (hwz : I.weight z = 1)
    (hbad : p.R*V < E.finish z) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (C : LastCompletion E B.start)
    (hcw : 1/p.D ≤ I.weight C.attempt.job) (hcw1 : I.weight C.attempt.job < 1) :
    EarlierCompletionCase p B.start V B.size := by
  classical
  have hsT := B.start_lt_T p hmax O hV hlight hbad
  obtain ⟨j, hj, hmin⟩ := B.jobs.exists_min_image I.release ⟨z, B.critical_mem⟩
  obtain ⟨early, hearly, hrel⟩ := B.early_job_of_counterexample p O hV hlight hbad
  have hrs : I.release j < B.start := (hmin early hearly).trans_lt hrel
  -- Handle r_S >= v+1 with the common arrival bound first.
  by_cases hra : C.attempt.finish ≤ I.release j
  · have hnc : E.NoCompletions p (I.release j) B.start := fun i hi => C.later i (hra.trans_lt hi)
    apply EarlierCompletionCase.arrival (I.release j) (C.finish_ge_one.trans hra)
      (B.arrival_time_bound p hmax O hV hz hwz hbad hlight hj hmin hrs hnc)
    have hh := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
      (by norm_num : (0 : ℝ) ≤ 1) hmin hlight
    simpa [B.card_jobs] using hh
  · have hraj := lt_of_not_ge hra
    obtain ⟨P, hPa, hPs, hsub⟩ := B.after_last_episode p hz hwz hlight C hj hraj.le
    have hcard : P.seen.card ≤ B.size := by
      simpa [B.card_jobs] using Finset.card_le_card hsub
    have hPT : P.start ≤ T p.R := by rw [hPa]; exact C.before.le.trans hsT.le
    obtain ⟨b, hb, _, _, hbs, _⟩ := B.attempt_for ⟨0, B.size_pos⟩
    norm_num at hbs
    have hsbound : B.start ≤ n p.R (B.size-1) (C.attempt.start+1) := by
      have hh := (P.stop_bound p.R_gt_one hPT hb (hbs.trans hPs.symm)).trans
        (n_count_mono p.R_gt_one hPT (show P.seen.card-1 ≤ B.size-1 by omega))
      rw [hPs, hPa] at hh
      have hcf : C.attempt.finish = C.attempt.start+1 := C.complete
      simpa [hcf] using hh
    have hSrel : ∀ i ∈ B.jobs, C.attempt.start ≤ I.release i := by
      intro i hi
      exact (E.heavier_pending_released_after_start C.mem (hcw1.trans_le (hlight i hi))
        ((E.duration _ C.mem).1.trans (C.before.trans (B.job_unfinished_at_start p hi)))).le
    have hcnot : C.attempt.job ∉ B.jobs := by
      intro hi
      linarith [hlight _ hi]
    -- Include p with S: all k+1 jobs have weight at least 1/Delta.
    let H := insert C.attempt.job B.jobs
    have hHcard : H.card = B.size+1 := by
      rw [Finset.card_insert_of_notMem hcnot, B.card_jobs]
    have hH : H.Nonempty := ⟨C.attempt.job, Finset.mem_insert_self _ _⟩
    have hDinv : 1/p.D ≤ 1 := (div_le_iff₀ p.D_pos).2 (by linarith [p.D_gt_one])
    have hHw : ∀ i ∈ H, 1/p.D ≤ I.weight i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hcw
      · exact hDinv.trans (hlight i hi)
    have lowerH {r : ℝ} (hr : ∀ i ∈ H, r ≤ I.release i) : r+B.size+1 ≤ p.D*V := by
      have hh := O.weighted_lower_bound hV H hH (one_div_nonneg.mpr p.D_pos.le) hr hHw
      rw [hHcard, Nat.cast_add, Nat.cast_one] at hh
      have hm := mul_le_mul_of_nonneg_left hh p.D_pos.le
      have hcancel : p.D*((1/p.D)*(r+(B.size+1))) = r+(B.size+1) := by
        field_simp [p.D_pos.ne']
      rw [hcancel] at hm
      linarith
    -- If p starts on arrival, all of H is released at or after v.
    -- Otherwise g is the completed job immediately preceding p.
    rcases E.start_reason C.attempt C.mem with hcr | ⟨g, hg, hgc, hgf⟩
    · apply EarlierCompletionCase.mediumArrival C.attempt.start C.start_nonneg hsbound
      apply lowerH
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hcr.ge
      · exact hSrel i hi
    · have hg0 : 0 ≤ g.start := (I.release_nonneg _).trans (E.released g hg)
      have hgs : g.start+1 = C.attempt.start := by
        change g.finish = g.start+1 at hgc
        linarith
      have hv1 : 1 ≤ C.attempt.start := by linarith
      have hgs' : g.start = C.attempt.start-1 := by linarith
      have hgcfin : g.finish < E.finish C.attempt.job := by
        have hd := (E.duration _ C.mem).1
        linarith [C.finish_eq]
      -- Either p arrived after g's cutoff, or g was heavy enough to reject it.
      -- In the latter case g has weight at least 1/Delta^2.
      by_cases hrc : q p.R g.start ≤ I.release C.attempt.job
      · apply EarlierCompletionCase.mediumCutoff C.attempt.start hv1 hsbound
        apply lowerH
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa [hgs'] using hrc
        · exact (p.cutoff_before_start hv1).trans (hSrel i hi)
      · have hwgc : I.weight C.attempt.job/p.D ≤ I.weight g.job := by
          apply le_of_not_gt
          intro hlt
          have hw : p.D*I.weight g.job < I.weight C.attempt.job := by
            have hh := (lt_div_iff₀ p.D_pos).mp hlt
            nlinarith only [hh]
          have hh := E.final_attempt_release_lower p.R_gt_one p.D_gt_one.le hg hgc hw hgcfin
          exact hrc hh
        have hdinv : 1/p.D^2 ≤ 1/p.D := by
          apply div_le_div_of_nonneg_left (by norm_num) p.D_pos
          nlinarith [p.D_gt_one]
        have hwg : 1/p.D^2 ≤ I.weight g.job := by
          have hh := div_le_div_of_nonneg_right hcw p.D_pos.le
          have he : (1/p.D)/p.D = 1/p.D^2 := by field_simp
          rw [he] at hh
          exact hh.trans hwgc
        have hfg : E.finish g.job = C.attempt.start :=
          (E.completed_exact g hg hgc).symm.trans hgf
        have hgnot : g.job ∉ B.jobs := by
          intro hi
          have hh := B.job_unfinished_at_start p hi
          have hd := (E.duration _ C.mem).1
          linarith [C.before]
        have hcgne : C.attempt.job ≠ g.job := by
          intro he
          have hh := congrArg E.finish he
          rw [C.finish_eq, hfg] at hh
          have hd := (E.duration _ C.mem).1
          linarith
        -- Account for both offline orderings of g and p relative to the last S-job.
        rcases O.two_extra_alternative hV B.jobs ⟨z, B.critical_mem⟩ hSrel hlight
          hcnot hgnot hcgne (sq_pos_of_pos p.D_pos) (hdinv.trans hcw) hwg with h | h
        · apply EarlierCompletionCase.bothBefore hsT
          simpa [B.card_jobs] using h
        · apply EarlierCompletionCase.mediumPredecessor C.attempt.start hv1 hsbound
          simpa [B.card_jobs] using h

end RW1274
