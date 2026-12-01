import RW1274.PriorEpisode

/-! # Property 8, Case 1: the last completion has weight below 1/Delta

First handle r_S >= v+1 by the common arrival bound. Otherwise form the
episode from v+1 to s_1. If it uses fewer than k jobs, there are at most
k-2 interruptions. If it uses all k, z is its first job; whether z is last
offline determines which stronger lower bound applies. The constructors
of `EarlierCompletionCase` name these numerical outcomes.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} (p : Parameters)
  {E : Execution I p.R p.D} {z : J}

/-- Classify a counterexample whose last completed job has weight below
1/Delta. Return the proved timing and offline bounds for the appropriate
Property 8, Case 1 constructor. -/
theorem Block.light_prior_case (B : Block E z) (hmax : B.Maximal)
    (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V)
    (hz : E.Critical z) (hwz : I.weight z = 1)
    (hbad : p.R*V < E.finish z) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (C : LastCompletion E B.start) (hcw : I.weight C.attempt.job < 1/p.D) :
    EarlierCompletionCase p B.start V B.size := by
  classical
  have hsT := B.start_lt_T p hmax O hV hlight hbad
  obtain ⟨j, hj, hmin⟩ := B.jobs.exists_min_image I.release ⟨z, B.critical_mem⟩
  obtain ⟨early, hearly, hrel⟩ := B.early_job_of_counterexample p O hV hlight hbad
  have hrs : I.release j < B.start := (hmin early hearly).trans_lt hrel
  -- Common preliminary case: r_S >= v+1 >= 1.
  by_cases hra : C.attempt.finish ≤ I.release j
  · have hnc : E.NoCompletions p (I.release j) B.start := by
      intro i hi
      exact C.later i (hra.trans_lt hi)
    apply EarlierCompletionCase.arrival (I.release j) (C.finish_ge_one.trans hra)
      (B.arrival_time_bound p hmax O hV hz hwz hbad hlight hj hmin hrs hnc)
    have hh := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
      (by norm_num : (0 : ℝ) ≤ 1) hmin hlight
    simpa [B.card_jobs] using hh
  · have hraj : I.release j < C.attempt.finish := lt_of_not_ge hra
    obtain ⟨P, hPa, hPs, hsub⟩ := B.after_last_episode p hz hwz hlight C hj hraj.le
    have hcard : P.seen.card ≤ B.size := by
      simpa [B.card_jobs] using Finset.card_le_card hsub
    have hPT : P.start ≤ T p.R := by rw [hPa]; exact C.before.le.trans hsT.le
    obtain ⟨b, hb, _, _, hbs, _⟩ := B.attempt_for ⟨0, B.size_pos⟩
    norm_num at hbs
    have htime : B.start ≤ n p.R (P.seen.card-1) C.attempt.finish := by
      have hh := P.stop_bound p.R_gt_one hPT hb (hbs.trans hPs.symm)
      simpa [hPs, hPa] using hh
    have hcf : C.attempt.finish = C.attempt.start+1 := C.complete
    -- Since p is below 1/Delta, every S-job would interrupt it before its
    -- cutoff. Its completed final attempt forces r_S >= q(v).
    have hqrel : ∀ i ∈ B.jobs, q p.R C.attempt.start ≤ I.release i := by
      intro i hi
      have hw : p.D*I.weight C.attempt.job < I.weight i := by
        have hh := (lt_div_iff₀ p.D_pos).mp hcw
        nlinarith [hlight i hi]
      exact E.final_attempt_release_lower p.R_gt_one p.D_gt_one.le C.mem C.complete hw
        (C.before.trans (B.job_unfinished_at_start p hi))
    have hVq : q p.R C.attempt.start+B.size ≤ V := by
      have hh := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
        (by norm_num : (0 : ℝ) ≤ 1) hqrel hlight
      simpa [B.card_jobs] using hh
    -- Fewer than k seen jobs gives at most k-2 interruptions.
    by_cases hsmall : P.seen.card < B.size
    · have hk3 : 3 ≤ B.size := by
        have hk2 := B.size_ge_two p hmax O hV hlight hbad
        by_contra hn
        have hk : B.size = 2 := by omega
        have hcnt : P.seen.card-1 = 0 := by omega
        rw [hcnt, n] at htime
        linarith [C.before]
      apply EarlierCompletionCase.lightSpare C.attempt.start C.start_nonneg hk3 ?_ hVq
      have hh := htime.trans (n_count_mono p.R_gt_one
        (C.before.le.trans hsT.le) (show P.seen.card-1 ≤ B.size-2 by omega))
      simpa [hcf] using hh
    · have hceq : P.seen.card = B.size := by omega
      have hseen : P.seen = B.jobs := Finset.eq_of_subset_of_card_le hsub
        (by rw [B.card_jobs, hceq])
      have hwseen : ∀ i ∈ P.seen, 1 ≤ I.weight i := fun i hi => hlight i (hsub hi)
      have hzseen : z ∈ P.seen := by rw [hseen]; exact B.critical_mem
      -- When every S-job is seen, z is first and all other jobs arrive as
      -- interruptors of weight above Delta.
      have hroot : z = P.first.job := by
        by_contra hn
        have hh := P.nonroot_heavy p.D_pos.le hwseen hzseen hn
        rw [hwz] at hh
        linarith [p.D_gt_one]
      have hheavy : ∀ i ∈ B.jobs, i ≠ z → p.D < I.weight i := by
        intro i hi hn
        apply P.nonroot_heavy p.D_pos.le hwseen (by rw [hseen]; exact hi)
        simpa [← hroot] using hn
      have hafter : ∀ i ∈ B.jobs, i ≠ z → C.attempt.finish < I.release i := by
        intro i hi hn
        have hh := P.nonroot_release (show i ∈ P.seen by rw [hseen]; exact hi)
          (show i ≠ P.first.job by simpa [← hroot] using hn)
        simpa [hPa] using hh
      have hsbound : B.start ≤ n p.R (B.size-1) (C.attempt.start+1) := by
        simpa [hceq, hcf] using htime
      obtain ⟨last, hl, hlast, hlate⟩ := O.exists_late_job B.jobs ⟨z, B.critical_mem⟩ hqrel
      -- If z is not last offline, the last job supplies the factor Delta.
      -- If z is last, all other jobs arrive after v+1 and z needs another unit.
      by_cases hne : last ≠ z
      · apply EarlierCompletionCase.lightFull C.attempt.start C.start_nonneg hsbound
        calc
          p.D*(q p.R C.attempt.start+B.size) ≤ p.D*O.finish last :=
            mul_le_mul_of_nonneg_left (by simpa [B.card_jobs] using hlate) p.D_pos.le
          _ ≤ I.weight last*O.finish last :=
            mul_le_mul_of_nonneg_right (hheavy last hl hne).le (O.finish_pos last).le
          _ ≤ V := hV last
      · have hlz : last = z := not_ne_iff.mp hne
        have hzlast : ∀ i ∈ B.jobs, O.finish i ≤ O.finish z := by simpa [hlz] using hlast
        let H := B.jobs.erase z
        have hHcard : H.card+1 = B.size := by
          simpa [H, B.card_jobs] using Finset.card_erase_add_one B.critical_mem
        have hk2 := B.size_ge_two p hmax O hV hlight hbad
        have hH : H.Nonempty := Finset.card_pos.mp (by omega)
        have hHrel : ∀ i ∈ H, C.attempt.finish ≤ I.release i := by
          intro i hi
          exact (hafter i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1).le
        obtain ⟨l, hlH, _, hlateH⟩ := O.exists_late_job H hH hHrel
        have hsep := O.separated l z (Finset.mem_erase.mp hlH).1
        have hbefore := hzlast l (Finset.mem_of_mem_erase hlH)
        have hgap : O.finish l+1 ≤ O.finish z := by
          rcases hsep with h | h
          · exact h
          · linarith
        have hcardR : (H.card : ℝ)+1 = B.size := by exact_mod_cast hHcard
        have hzV := hV z
        rw [hwz, one_mul] at hzV
        apply EarlierCompletionCase.lightLast C.attempt.start C.start_nonneg hsbound
        linarith

end RW1274
