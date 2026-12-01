import RW1274.JoinedEpisodes
import RW1274.Parameters

/-! # Starting an episode at the first release of a heavy selected set

Case 3 uses H = S union {p}. The caller proves that every sufficiently
heavy unfinished job belongs to H (`hcover`) and that no job completes in
the relevant interval (`hnc`). These lemmas then construct the first
episode, either at r_H or after another completed job g.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} (p : Parameters) {E : Execution I p.R p.D}

/-- The first release of H must start an H-job. Any outsider continuing
across it would be too light to reject that arrival before its interruption. -/
theorem Execution.heavy_first_start (H : Finset J) {r v : ℝ}
    (hrv : r ≤ v) (hrel : ∀ j ∈ H, r ≤ I.release j)
    (hweight : ∀ j ∈ H, 1 ≤ I.weight j)
    (hcover : ∀ j, r < E.finish j → 1/p.D ≤ I.weight j → j ∈ H)
    (hnc : ∀ j, r < E.finish j → v < E.finish j)
    {j : J} (hj : j ∈ H) (hjr : I.release j = r) (hju : r < E.finish j)
    {b : Attempt J} (hb : b ∈ E.attempts) (hbv : b.start = v) :
    ∃ a ∈ E.attempts, a.start = r ∧ a.job ∈ H ∧ I.release a.job = r := by
  obtain ⟨a, ha, has, haf⟩ := E.nonidle j r hjr.le hju
  have hafu : r < E.finish a.job := haf.trans_le (E.attempt_finish_le_job_finish ha)
  by_cases he : a.start = r
  · have hw := E.heaviest_start a ha j (by linarith) (by linarith)
    have hDinv : 1/p.D ≤ 1 := (div_le_iff₀ p.D_pos).2 (by linarith [p.D_gt_one])
    have haH := hcover a.job hafu (hDinv.trans ((hweight j hj).trans hw))
    have har : I.release a.job = r := le_antisymm
      ((E.released a ha).trans he.le) (hrel a.job haH)
    exact ⟨a, ha, he, haH, har⟩
  · have hal : a.start < r := lt_of_le_of_ne has he
    have hae : a.finish ≤ v := by
      have hh := E.earlier_end_le ha hb (by linarith)
      linarith
    have hc : ¬a.Complete := by
      intro hc
      have hf := E.completed_exact a ha hc
      have hu := hnc a.job hafu
      linarith
    have hshort : a.finish < a.start+1 := lt_of_le_of_ne (E.duration a ha).2 hc
    have hcut := (E.interruption a ha hshort).1
    have haout : a.job ∉ H := by
      intro hi
      have hh := hrel a.job hi
      have hg := E.released a ha
      linarith
    have hwsmall : I.weight a.job < 1/p.D := by
      apply lt_of_not_ge
      intro hw
      exact haout (hcover a.job hafu hw)
    have hw := E.no_missed_interruption a ha j (by linarith) (by linarith) (by linarith)
    have hmult := (lt_div_iff₀ p.D_pos).mp hwsmall
    have hwj := hweight j hj
    nlinarith only [hw, hmult, hwj]

/-- Package the interval from the first H-release to v as an episode
containing only H-jobs, under the stated coverage and no-completion bounds. -/
theorem Execution.heavy_head_episode (H : Finset J) {r v : ℝ}
    (hrv : r ≤ v) (hrel : ∀ j ∈ H, r ≤ I.release j)
    (hweight : ∀ j ∈ H, 1 ≤ I.weight j)
    (hcover : ∀ j, r < E.finish j → 1/p.D ≤ I.weight j → j ∈ H)
    (hnc : ∀ j, r < E.finish j → v < E.finish j)
    {j : J} (hj : j ∈ H) (hjr : I.release j = r) (hju : r < E.finish j)
    {b : Attempt J} (hb : b ∈ E.attempts) (hbv : b.start = v) :
    ∃ P : WaitingEpisode E, P.start = r ∧ P.stop = v ∧
      I.release P.first.job = r ∧ P.seen ⊆ H := by
  obtain ⟨a, ha, has, haj, har⟩ := E.heavy_first_start p H hrv hrel hweight hcover hnc
    hj hjr hju hb hbv
  have hau : v < E.finish a.job := hnc a.job (by
    have hd := (E.duration a ha).1
    have hf := E.attempt_finish_le_job_finish ha
    linarith)
  let P : WaitingEpisode E := {
    start := r
    stop := v
    start_le_stop := hrv
    first := a
    first_mem := ha
    first_start := has
    first_unfinished := hau
    no_completion := hnc
  }
  refine ⟨P, rfl, rfl, har, ?_⟩
  intro i hi
  obtain ⟨c, hc, hcr, hcv, hci⟩ := P.mem_seen.mp hi
  have hw := E.heaviest_start c hc a.job (by linarith) (by linarith)
  have hwi : 1/p.D ≤ I.weight c.job := by
    have hh := hweight a.job haj
    have hDinv : 1/p.D ≤ 1 := (div_le_iff₀ p.D_pos).2 (by linarith [p.D_gt_one])
    exact hDinv.trans (hh.trans hw)
  have hcu := E.no_work_after_finish c hc
  have hm := hcover c.job (by linarith) hwi
  simpa [hci] using hm

/-- Construct the analogous episode after g finishes, when an H-job is
already waiting. Its first job need not start on arrival. -/
theorem Execution.heavy_waiting_episode (H : Finset J) {v : ℝ}
    {g : Attempt J} (hg : g ∈ E.attempts) (hgc : g.Complete) (hgv : g.finish ≤ v)
    (hweight : ∀ j ∈ H, 1 ≤ I.weight j)
    (hcover : ∀ j, g.finish < E.finish j → 1/p.D ≤ I.weight j → j ∈ H)
    (hnc : ∀ j, g.finish < E.finish j → v < E.finish j)
    {j : J} (hj : j ∈ H) (hjr : I.release j ≤ g.finish) (hju : g.finish < E.finish j) :
    ∃ P : WaitingEpisode E, P.start = g.finish ∧ P.stop = v ∧ P.seen ⊆ H := by
  obtain ⟨a, ha, has⟩ := E.start_after_completion hg hgc hjr hju
  have hDinv : 1/p.D ≤ 1 := (div_le_iff₀ p.D_pos).2 (by linarith [p.D_gt_one])
  have hw := E.heaviest_start a ha j (by linarith) (by linarith)
  have hau : g.finish < E.finish a.job := by
    have hh := E.no_work_after_finish a ha
    linarith
  have haH := hcover a.job hau (hDinv.trans ((hweight j hj).trans hw))
  have haur := E.released a ha
  let P : WaitingEpisode E := {
    start := g.finish
    stop := v
    start_le_stop := hgv
    first := a
    first_mem := ha
    first_start := has
    first_unfinished := hnc a.job hau
    no_completion := hnc
  }
  refine ⟨P, rfl, rfl, ?_⟩
  intro i hi
  obtain ⟨b, hb, hbt, hbs, hbi⟩ := P.mem_seen.mp hi
  have hh := E.heaviest_start b hb a.job (by linarith) (by linarith [P.first_unfinished])
  have hwb := hDinv.trans ((hweight a.job haH).trans hh)
  have hbu := E.no_work_after_finish b hb
  have hm := hcover b.job (by linarith) hwb
  simpa [hbi] using hm

end RW1274
