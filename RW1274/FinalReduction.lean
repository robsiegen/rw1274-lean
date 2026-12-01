import RW1274.Assembly
import RW1274.Episode

/-!
# Verified final interruption-chain reduction

This connects arbitrary completion-free RW histories to the two final
numerical cases. The distinct-job count is derived from actual starts,
and the offline order is split explicitly.

There are two exits: `FinalCase.ordinary` has at most k-2 cutoff steps,
while `FinalCase.weighted` allows k-1 steps but a stronger offline bound.
If every block job occurs in the chain, z must be the first job and all
others have weight above Delta. When z is last offline, start the analysis
again at the first interruption to recover the ordinary k-2-step case.
-/

noncomputable section

namespace RW1274

/-- After earlier completions have been excluded, construct the interruption
episode and derive either the ordinary cutoff bound or the stronger
weighted offline bound. The numerical conclusions are in `final_case_bound`. -/
theorem final_chain_reduction (p : Parameters) : FinalChainReduction p := by
  intro N I E O V z B hmax hV hz hwz hbad hlight hnone
  classical
  have hk2 := B.size_ge_two p hmax O hV hlight hbad
  have hsT := B.start_lt_T p hmax O hV hlight hbad
  obtain ⟨j, hj, hmin⟩ := B.jobs.exists_min_image I.release ⟨z, B.critical_mem⟩
  let r := I.release j
  have hr0 : 0 ≤ r := I.release_nonneg j
  obtain ⟨early, hearly, hrearly⟩ := B.early_job_of_counterexample p O hV hlight hbad
  have hrs : r < B.start := (hmin early hearly).trans_lt hrearly
  have hrT : r ≤ T p.R := hrs.le.trans hsT.le
  have hnc : E.NoCompletions p r B.start := fun i _ => hnone i
  obtain ⟨a, ha, has, haj⟩ := B.first_arrival_starts p hmax O hV hlight hbad hz hwz
    hj (show I.release j = r from rfl) hmin hrs hnc
  have har : I.release a.job = r := by
    have h₁ := E.released a ha
    have h₂ := hmin a.job haj
    linarith
  -- Build the actual chain from r_S to the first final start s_1; no
  -- job completes in this interval, so every new start is a fresh arrival.
  let P : Episode E := {
    start := r
    stop := B.start
    start_le_stop := hrs.le
    first := a
    first_mem := ha
    first_start := has
    first_release := har
    first_unfinished := B.job_unfinished_at_start p haj
    no_completion := fun i _ => hnone i
  }
  have hsub : P.seen ⊆ B.jobs := by
    intro i hi
    obtain ⟨b, hb, hbt, hbs, hbi⟩ := P.mem_seen.mp hi
    have hh := B.only_block_started p hz hwz hlight hnc hj
      (show I.release j ≤ r from le_refl _) hb hbt hbs
    simpa [hbi] using hh
  have hcard : P.seen.card ≤ B.size := by
    simpa [B.card_jobs] using Finset.card_le_card hsub
  obtain ⟨b, hb, hbj, hbc, hbs, hbf⟩ := B.attempt_for ⟨0, B.size_pos⟩
  norm_num at hbs
  have htime : B.start ≤ n p.R (P.seen.card-1) r := P.stop_bound p.R_gt_one hrT hb hbs
  have hVbasic : r+B.size ≤ V := by
    have hh := O.weighted_lower_bound hV B.jobs ⟨z, B.critical_mem⟩
      (show (0 : ℝ) ≤ 1 by norm_num) hmin hlight
    simpa [B.card_jobs] using hh
  -- If fewer than k distinct jobs are seen, there are at most k-2
  -- cutoff steps and the ordinary offline lower bound V >= r_S+k suffices.
  by_cases hsmall : P.seen.card < B.size
  · apply FinalCase.ordinary r hr0 ?_ hVbasic
    exact htime.trans (n_count_mono p.R_gt_one hrT (show P.seen.card-1 ≤ B.size-2 by omega))
  · have hcEq : P.seen.card = B.size := by omega
    have hseen : P.seen = B.jobs := Finset.eq_of_subset_of_card_le hsub (by rw [B.card_jobs, hcEq])
    have hweights : ∀ i ∈ P.seen, 1 ≤ I.weight i := fun i hi => hlight i (hsub hi)
    have hzseen : z ∈ P.seen := by rw [hseen]; exact B.critical_mem
    -- If all k jobs are seen, every nonroot job has weight above Delta.
    -- The unit-weight critical job must therefore be the root.
    have hroot : z = P.first.job := by
      by_contra hn
      have hh := P.nonroot_heavy p.D_pos.le hweights hzseen hn
      rw [hwz] at hh
      linarith [p.D_gt_one]
    have hrz : I.release z = r := by rw [hroot]; exact P.first_release
    have hheavy : ∀ i ∈ B.jobs, i ≠ z → p.D < I.weight i := by
      intro i hi hine
      have him : i ∈ P.seen := by rw [hseen]; exact hi
      apply P.nonroot_heavy p.D_pos.le hweights him
      simpa [← hroot] using hine
    obtain ⟨last, hlast, hlastmax, hlastlate⟩ := O.exists_late_job B.jobs
      ⟨z, B.critical_mem⟩ hmin
    -- Split by the last S-job offline: a job other than z has weight
    -- above Delta and strengthens the offline lower bound.
    by_cases hne : last ≠ z
    · apply FinalCase.weighted r hr0 ?_ ?_
      · simpa [hcEq] using htime
      · calc
          p.D*(r+B.size) ≤ p.D*O.finish last :=
            mul_le_mul_of_nonneg_left (by simpa [B.card_jobs] using hlastlate) p.D_pos.le
          _ ≤ I.weight last*O.finish last :=
            mul_le_mul_of_nonneg_right (hheavy last hlast hne).le (O.finish_pos last).le
          _ ≤ V := hV last
    · have hlastz : last = z := not_ne_iff.mp hne
      have hzmax : ∀ i ∈ B.jobs, O.finish i ≤ O.finish z := by simpa [hlastz] using hlastmax
      -- If z is last offline, discard it from the release-time count and
      -- restart the analysis at the first interruption u.
      let H := B.jobs.erase z
      have hHcard : H.card+1 = B.size := by
        simpa [H, B.card_jobs] using Finset.card_erase_add_one B.critical_mem
      have hH : H.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₂, hj₂, hmin₂⟩ := H.exists_min_image I.release hH
      have hj₂B : j₂ ∈ B.jobs := Finset.mem_of_mem_erase hj₂
      have hj₂ne : j₂ ≠ z := (Finset.mem_erase.mp hj₂).1
      have hj₂seen : j₂ ∈ P.seen := by rw [hseen]; exact hj₂B
      let u := I.release j₂
      have hu0 : 0 ≤ u := I.release_nonneg j₂
      have hru : r < u := by
        have hlow := (P.release_bounds hj₂seen).1
        have hneq : u ≠ r := by
          intro he
          have hh := P.root_unique hj₂seen he
          exact hj₂ne (hh.trans hroot.symm)
        exact lt_of_le_of_ne hlow (Ne.symm hneq)
      have hus : u ≤ B.start := (P.release_bounds hj₂seen).2
      have huT : u ≤ T p.R := hus.trans hsT.le
      obtain ⟨a₂, ha₂, ha₂t, ha₂s, ha₂j⟩ := P.mem_seen.mp hj₂seen
      have ha₂r := P.starts_on_arrival ha₂ ha₂t ha₂s
      have ha₂u : a₂.start = u := by rw [ha₂j] at ha₂r; exact ha₂r.symm
      -- The truncated episode sees only S without z, hence at most k-2
      -- cutoff steps. Offline must process those jobs and then z after u.
      let P₂ : Episode E := {
        start := u
        stop := B.start
        start_le_stop := hus
        first := a₂
        first_mem := ha₂
        first_start := ha₂u
        first_release := by rw [ha₂j]
        first_unfinished := by simpa [ha₂j] using B.job_unfinished_at_start p hj₂B
        no_completion := fun i _ => hnone i
      }
      have hsub₂ : P₂.seen ⊆ H := by
        intro i hi
        obtain ⟨c, hc, hcu, hcs, hci⟩ := P₂.mem_seen.mp hi
        have hcr : r ≤ c.start := hru.le.trans hcu
        have hiP : i ∈ P.seen := P.mem_seen.mpr ⟨c, hc, hcr, hcs, hci⟩
        have hiB : i ∈ B.jobs := hsub hiP
        have hrel := P.starts_on_arrival hc hcr hcs
        have hine : i ≠ z := by
          intro he
          rw [hci, he, hrz] at hrel
          linarith
        exact Finset.mem_erase.mpr ⟨hine, hiB⟩
      have hc₂ := Finset.card_le_card hsub₂
      have ht₂ : B.start ≤ n p.R (P₂.seen.card-1) u := P₂.stop_bound p.R_gt_one huT hb hbs
      have hsbound : B.start ≤ n p.R (B.size-2) u :=
        ht₂.trans (n_count_mono p.R_gt_one huT (show P₂.seen.card-1 ≤ B.size-2 by omega))
      have hVu : u+B.size ≤ V := by
        obtain ⟨last₂, hlast₂, _, hlate₂⟩ := O.exists_late_job H hH hmin₂
        have hne₂ : last₂ ≠ z := (Finset.mem_erase.mp hlast₂).1
        have hbefore := hzmax last₂ (Finset.mem_of_mem_erase hlast₂)
        have hsep := O.separated last₂ z hne₂
        have hgap : O.finish last₂+1 ≤ O.finish z := by
          rcases hsep with h | h
          · exact h
          · linarith
        have hcR : (H.card : ℝ)+1 = B.size := by exact_mod_cast hHcard
        have hzV := hV z
        rw [hwz, one_mul] at hzV
        linarith
      exact FinalCase.ordinary u hu0 hsbound hVu

end RW1274
