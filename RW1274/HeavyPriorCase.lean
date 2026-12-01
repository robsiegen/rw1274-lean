import RW1274.PriorCount

/-! # Property 8, Case 3: a heavy previous completion

Let p be the job in C and H = S union {p}. After the common arrival
case, either p is the only completion in (r_H, s_1), or there is another
completion g before p. The first branch invokes `JoinedEpisodes.classify`.
In the second, a sufficiently heavy g gives an immediate offline bound;
a lighter g instead supplies the cutoff lower bound for releases of H.
The final competitive theorem is now assembled in `Final.lean`.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace RW1274

variable {J : Type*} [Fintype J] {I : Input J} (p : Parameters)
  {E : Execution I p.R p.D} {z : J}

/-- Property 8, Case 3 for w_p >= 1. Use H = S union {p} and inspect
whether another job completed after r_H and before p. `PriorCount.lean`
ensures that no further completion case has been omitted. -/
theorem Block.heavy_prior_case (B : Block E z) (hmax : B.Maximal)
    (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V)
    (hz : E.Critical z) (hwz : I.weight z = 1)
    (hbad : p.R*V < E.finish z) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)
    (C : LastCompletion E B.start) (hcw : 1 ≤ I.weight C.attempt.job) :
    EarlierCompletionCase p B.start V B.size := by
  classical
  have hsT := B.start_lt_T p hmax O hV hlight hbad
  have hs3 : B.start < 3 := hsT.trans p.T_lt_three
  obtain ⟨j, hj, hmin⟩ := B.jobs.exists_min_image I.release ⟨z, B.critical_mem⟩
  obtain ⟨early, hearly, hrel⟩ := B.early_job_of_counterexample p O hV hlight hbad
  have hrs : I.release j < B.start := (hmin early hearly).trans_lt hrel
  -- As in Cases 1 and 2, first dispose of r_S >= v+1.
  by_cases hra : C.attempt.finish ≤ I.release j
  · have hnc : E.NoCompletions p (I.release j) B.start := fun i hi => C.later i (hra.trans_lt hi)
    apply EarlierCompletionCase.arrival (I.release j) (C.finish_ge_one.trans hra)
      (B.arrival_time_bound p hmax O hV hz hwz hbad hlight hj hmin hrs hnc)
    have hh := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
      (by norm_num : (0 : ℝ) ≤ 1) hmin hlight
    simpa [B.card_jobs] using hh
  · have hraj := lt_of_not_ge hra
    obtain ⟨P, hPa, hPs, hsub⟩ := B.after_last_episode p hz hwz hlight C hj hraj.le
    have hPT : P.start ≤ T p.R := by rw [hPa]; exact C.before.le.trans hsT.le
    obtain ⟨last, hlast, _, _, hlasts, _⟩ := B.attempt_for ⟨0, B.size_pos⟩
    norm_num at hlasts
    have hcf : C.attempt.finish = C.attempt.start+1 := C.complete
    have hcnot : C.attempt.job ∉ B.jobs := by
      intro hi
      have hh := B.job_unfinished_at_start p hi
      linarith [C.finish_eq, C.before]
    -- Add the previous completed job p to S; every job in H has weight at least 1.
    let H := insert C.attempt.job B.jobs
    have hHcard : H.card = B.size+1 := by
      rw [Finset.card_insert_of_notMem hcnot, B.card_jobs]
    have hH : H.Nonempty := ⟨C.attempt.job, Finset.mem_insert_self _ _⟩
    have hHw : ∀ i ∈ H, 1 ≤ I.weight i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hcw
      · exact hlight i hi
    have hHS : B.jobs ⊆ H := Finset.subset_insert _ _
    have hPsub : P.seen ⊆ H := hsub.trans hHS
    have hcmem : C.attempt.job ∈ H := Finset.mem_insert_self _ _
    have hcz : C.attempt.job ≠ z := by
      intro he
      apply hcnot
      rw [he]
      exact B.critical_mem
    have hHu : ∀ i ∈ H, C.attempt.start < E.finish i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · linarith [C.finish_eq]
      · have hh := B.job_unfinished_at_start p hi
        linarith [C.before]
    -- Property 5 plus the known earlier completions accounts for every
    -- sufficiently heavy job needed in an episode before the block.
    have cover {t : ℝ}
        (honly : ∀ i, t < E.finish i → E.finish i < B.start → i = C.attempt.job) :
        ∀ i, t < E.finish i → 1/p.D ≤ I.weight i → i ∈ H := by
      intro i hi hw
      by_cases hs : B.start < E.finish i
      · exact hHS (B.property_five p hmax O hV hlight hbad hz hwz hw hs)
      · have hlt : E.finish i < B.start := lt_of_le_of_ne (le_of_not_gt hs) (hmax i)
        rw [honly i hi hlt]
        exact hcmem
    obtain ⟨h, hh, hrmin⟩ := H.exists_min_image I.release hH
    let r := I.release h
    have hr0 : 0 ≤ r := I.release_nonneg h
    have hrv : r ≤ C.attempt.start := (hrmin C.attempt.job hcmem).trans (E.released _ C.mem)
    have hrv' : r < B.start := by linarith [C.before]
    -- First possibility: p is the only completion strictly between r_H and s_1.
    -- Construct the episode before p and join it to the one after p.
    by_cases honly : ∀ i, r < E.finish i → E.finish i < B.start → i = C.attempt.job
    · have hcover := cover honly
      have hnc : ∀ i, r < E.finish i → C.attempt.start < E.finish i := by
        intro i hi
        apply lt_of_not_ge
        intro hil
        have hist : E.finish i < B.start := by linarith [C.before]
        have he := honly i hi hist
        rw [he, C.finish_eq] at hil
        linarith
      obtain ⟨A, hAr, hAv, hArel, hAsub⟩ := E.heavy_head_episode p H hrv hrmin hHw hcover hnc
        hh rfl (hrv.trans_lt (hHu h hh)) C.mem rfl
      let Q : JoinedEpisodes E := {
        before := A
        after := P
        bridge := by rw [hPa, hAv, hcf]
        after_nontrivial := by rw [hPa, hPs]; exact C.before
        middle := C.attempt
        middle_mem := C.mem
        middle_start := hAv.symm
        last := last
        last_mem := hlast
        last_start := hlasts.trans hPs.symm
      }
      have hQr : ∀ i ∈ H, Q.before.start ≤ I.release i := by
        intro i hi
        change A.start ≤ I.release i
        rw [hAr]
        exact hrmin i hi
      have hrootr : I.release Q.before.first.job = Q.before.start := by
        change I.release A.first.job = A.start
        exact hArel.trans hAr.symm
      have hcase := Q.classify p H hHcard hAsub hPsub hHw hQr hrootr
        (hHS B.critical_mem) hwz hcmem hcz O hV hPT
      simpa [Q, hPs] using hcase
    -- Otherwise find another completion g before p. Since s_1 < T < 3,
    -- g and p are the only two jobs completed before the block.
    · push Not at honly
      obtain ⟨gjob, hgr, hgs, hgne⟩ := honly
      have hgprior : E.finish gjob < C.attempt.finish := by
        apply lt_of_not_ge
        intro hle
        by_cases he : E.finish gjob = C.attempt.finish
        · have hej : gjob = C.attempt.job := E.finish_injective (he.trans C.finish_eq.symm)
          exact hgne hej
        · have hlt : C.attempt.finish < E.finish gjob := lt_of_le_of_ne hle (Ne.symm he)
          linarith [C.later gjob hlt]
      obtain ⟨g, hg, hgj, hgc, hgf⟩ := E.final_attempt gjob
      have hgfin : E.finish g.job = g.finish := by rw [hgj, hgf]
      have hgr' : r < g.finish := by simpa [hgf] using hgr
      have hgs' : g.finish < B.start := by simpa [hgf] using hgs
      have hgprior' : g.finish < C.attempt.finish := by simpa [hgf] using hgprior
      have hgcne : g.job ≠ C.attempt.job := by simpa [hgj] using hgne
      have hgnot : g.job ∉ H := by
        intro hi
        rcases Finset.mem_insert.mp hi with he | hi
        · exact hgcne he
        · have hu := B.job_unfinished_at_start p hi
          linarith
      have hsep := E.finalSchedule.separated g.job C.attempt.job hgcne
      change E.finish g.job+1 ≤ E.finish C.attempt.job ∨
        E.finish C.attempt.job+1 ≤ E.finish g.job at hsep
      have hgv : g.finish ≤ C.attempt.start := by
        rw [hgfin, C.finish_eq] at hsep
        rcases hsep with hh | hh <;> linarith
      have htwo := E.only_two_completions B.start_nonneg hs3 hgs
        (show E.finish C.attempt.job < B.start by rw [C.finish_eq]; exact C.before) hgne
      have honlyg : ∀ i, g.finish < E.finish i → E.finish i < B.start → i = C.attempt.job := by
        intro i hi hs
        rcases htwo i hs with he | he
        · rw [he, ← hgf] at hi
          exact False.elim (lt_irrefl _ hi)
        · exact he
      have hcover := cover honlyg
      have hnc : ∀ i, g.finish < E.finish i → C.attempt.start < E.finish i := by
        intro i hi
        apply lt_of_not_ge
        intro hil
        have hs : E.finish i < B.start := by linarith [C.before]
        rw [honlyg i hi hs, C.finish_eq] at hil
        linarith
      have hg0 : 0 ≤ g.start := (I.release_nonneg _).trans (E.released g hg)
      -- If g has weight at least 1/Delta, all k+2 jobs contribute to a
      -- weighted capacity bound; no more history analysis is needed.
      by_cases hwg : 1/p.D ≤ I.weight g.job
      · let F := insert g.job H
        have hFcard : F.card = B.size+2 := by
          rw [Finset.card_insert_of_notMem hgnot, hHcard]
        have hDinv : 1/p.D ≤ 1 := (div_le_iff₀ p.D_pos).2 (by linarith [p.D_gt_one])
        have hwF : ∀ i ∈ F, 1/p.D ≤ I.weight i := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hwg
          · exact hDinv.trans (hHw i hi)
        have hh := O.weighted_lower_bound hV F ⟨g.job, Finset.mem_insert_self _ _⟩
          (one_div_nonneg.mpr p.D_pos.le) (r := 0) (fun i _ => I.release_nonneg i) hwF
        rw [hFcard, Nat.cast_add, Nat.cast_ofNat, zero_add] at hh
        have hm := mul_le_mul_of_nonneg_left hh p.D_pos.le
        have he : p.D*((1/p.D)*((B.size : ℝ)+2)) = B.size+2 := by
          field_simp [p.D_pos.ne']
        rw [he] at hm
        exact EarlierCompletionCase.twoSubstantial hsT hm
      · have hwgl : I.weight g.job < 1/p.D := lt_of_not_ge hwg
        -- A lighter g forces every H-release to be at or after q(g.start).
        -- The joined episodes then allow at most k interruptions and a 1/R credit.
        have hrelH : ∀ i ∈ H, q p.R g.start ≤ I.release i := by
          intro i hi
          have hw : p.D*I.weight g.job < I.weight i := by
            have hh := (lt_div_iff₀ p.D_pos).mp hwgl
            nlinarith only [hh, hHw i hi]
          exact E.final_attempt_release_lower p.R_gt_one p.D_gt_one.le hg hgc hw
            (hgv.trans_lt (hHu i hi))
        have hVq : q p.R g.start+B.size+1 ≤ V := by
          have hh := O.weighted_lower_bound hV H hH (by norm_num : (0 : ℝ) ≤ 1) hrelH hHw
          rw [one_mul, hHcard, Nat.cast_add, Nat.cast_one] at hh
          linarith
        obtain ⟨A, hAg, hAv, hAsub⟩ := E.heavy_waiting_episode p H hg hgc hgv hHw hcover hnc
          hh hgr'.le (hgv.trans_lt (hHu h hh))
        let Q : JoinedEpisodes E := {
          before := A
          after := P
          bridge := by rw [hPa, hAv, hcf]
          after_nontrivial := by rw [hPa, hPs]; exact C.before
          middle := C.attempt
          middle_mem := C.mem
          middle_start := hAv.symm
          last := last
          last_mem := hlast
          last_start := hlasts.trans hPs.symm
        }
        have hqcount : Q.interruptors.card ≤ B.size := by
          have hh := Q.count_bound H hAsub hPsub
          rw [hHcard] at hh
          omega
        have htime := Q.stop_bound p.R_gt_one hPT
        have hAgT : A.start ≤ T p.R := by rw [hAg]; exact hgs'.le.trans hsT.le
        have hnm := n_count_mono p.R_gt_one hAgT hqcount
        change P.stop ≤ n p.R Q.interruptors.card A.start+1/p.R at htime
        have hsb : B.start ≤ n p.R B.size (g.start+1)+1/p.R := by
          have hcg : g.finish = g.start+1 := hgc
          rw [hPs, hAg, hcg] at htime
          rw [hAg, hcg] at hnm
          linarith
        exact EarlierCompletionCase.heavyLightPredecessor g.start hg0 hsb hVq

/-- Present the proved Case 3 in the interface consumed by the weight
split in `PriorAssembly.lean`. This only introduces the quantified data. -/
theorem heavy_prior_classification (p : Parameters) : HeavyPriorClassification p := by
  intro N I E O V z B hmax hV hz hwz hbad hlight C hcw
  exact B.heavy_prior_case p hmax O hV hz hwz hbad hlight C hcw

end RW1274
