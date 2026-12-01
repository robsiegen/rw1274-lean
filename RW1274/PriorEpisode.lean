import RW1274.WaitingEpisode
import RW1274.LightestReduction

/-! # The final completion before the critical block

The record C represents the paper's last completed job p before s_1:
`C.attempt.job` is p, `C.attempt.start` is v, and `C.attempt.finish` is v+1.
The last two lemmas cover the common setup of all three weight cases:
start an episode at the first release of S, or immediately after p finishes
if an S-job is already waiting. Neither route excludes earlier completions globally.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

/-- The last completed attempt before s, with no job completion in
(attempt.finish,s]. At a maximal block boundary there is no completion
at s either; `Block.last_completion` proves existence when needed. -/
structure LastCompletion (E : Execution I R D) (s : ℝ) where
  attempt : Attempt J
  mem : attempt ∈ E.attempts
  complete : attempt.Complete
  before : attempt.finish < s
  later : ∀ j, attempt.finish < E.finish j → s < E.finish j

namespace LastCompletion

variable {E : Execution I R D} {s : ℝ} (C : LastCompletion E s)

theorem finish_eq : E.finish C.attempt.job = C.attempt.finish :=
  (E.completed_exact C.attempt C.mem C.complete).symm

theorem start_nonneg : 0 ≤ C.attempt.start :=
  (I.release_nonneg _).trans (E.released _ C.mem)

theorem finish_ge_one : 1 ≤ C.attempt.finish := by
  have hh := C.complete
  change C.attempt.finish = C.attempt.start+1 at hh
  linarith [C.start_nonneg]

end LastCompletion

/-- Select the latest earlier completion from the finite input. Maximality
excludes a completion exactly at the block boundary. -/
theorem Block.last_completion [Fintype J] {E : Execution I R D} {z : J}
    (B : Block E z) (hmax : B.Maximal) (hex : ∃ j, E.finish j < B.start) :
    Nonempty (LastCompletion E B.start) := by
  classical
  let F := Finset.univ.filter (fun j => E.finish j < B.start)
  have hF : F.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j, hj, hmaxj⟩ := F.exists_max_image E.finish hF
  obtain ⟨a, ha, haj, hac, haf⟩ := E.final_attempt j
  refine ⟨⟨a, ha, hac, ?_, ?_⟩⟩
  · rw [haf]
    exact (Finset.mem_filter.mp hj).2
  · intro i hi
    apply lt_of_not_ge
    intro hil
    have hist : E.finish i < B.start := lt_of_le_of_ne hil (hmax i)
    have hm := hmaxj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hist⟩)
    linarith

variable (p : Parameters) {E : Execution I p.R p.D} {z : J} (B : Block E z)
  (hmax : B.Maximal) (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V)
  (hz : E.Critical z) (hwz : I.weight z = 1)
  (hbad : p.R*V < E.finish z) (hlight : ∀ j ∈ B.jobs, 1 ≤ I.weight j)

-- Common arrival estimate: with no completion after r_S, build an
-- episode containing at most k jobs and use its k-1-step bound.
include hmax O hV hz hwz hbad hlight in
theorem Block.arrival_time_bound {j : J} (hj : j ∈ B.jobs)
    (hmin : ∀ i ∈ B.jobs, I.release j ≤ I.release i)
    (hr : I.release j < B.start)
    (hnc : E.NoCompletions p (I.release j) B.start) :
    B.start ≤ n p.R (B.size-1) (I.release j) := by
  classical
  obtain ⟨a, ha, has, haj⟩ := B.first_arrival_starts p hmax O hV hlight hbad hz hwz
    hj rfl hmin hr hnc
  have har : I.release a.job = I.release j := by
    have hh := E.released a ha
    have hl := hmin a.job haj
    linarith
  let P : Episode E := {
    start := I.release j
    stop := B.start
    start_le_stop := hr.le
    first := a
    first_mem := ha
    first_start := has
    first_release := har
    first_unfinished := B.job_unfinished_at_start p haj
    no_completion := hnc
  }
  have hsub : P.seen ⊆ B.jobs := by
    intro i hi
    obtain ⟨b, hb, hbt, hbs, hbi⟩ := P.mem_seen.mp hi
    have hh := B.only_block_started p hz hwz hlight hnc hj (le_refl _) hb hbt hbs
    simpa [hbi] using hh
  have hcard : P.seen.card ≤ B.size := by
    simpa [B.card_jobs] using Finset.card_le_card hsub
  obtain ⟨b, hb, _, _, hbs, _⟩ := B.attempt_for ⟨0, B.size_pos⟩
  norm_num at hbs
  have hrT := hr.le.trans (B.start_lt_T p hmax O hV hlight hbad).le
  exact (P.stop_bound p.R_gt_one hrT hb hbs).trans
    (n_count_mono p.R_gt_one hrT (by omega))

-- If an S-job is waiting when p completes, the next episode begins
-- at p's completion, even when its first job arrived earlier.
include hz hwz hlight in
theorem Block.after_last_episode (C : LastCompletion E B.start) {j : J}
    (hj : j ∈ B.jobs) (hr : I.release j ≤ C.attempt.finish) :
    ∃ P : WaitingEpisode E, P.start = C.attempt.finish ∧ P.stop = B.start ∧
      P.seen ⊆ B.jobs := by
  classical
  have hju := B.job_unfinished_at_start p hj
  obtain ⟨a, ha, has⟩ := E.start_after_completion C.mem C.complete hr (C.before.trans hju)
  have hnc : E.NoCompletions p C.attempt.finish B.start := C.later
  have haj : a.job ∈ B.jobs := B.only_block_started p hz hwz hlight hnc hj hr ha
    has.ge (has.le.trans C.before.le)
  let P : WaitingEpisode E := {
    start := C.attempt.finish
    stop := B.start
    start_le_stop := C.before.le
    first := a
    first_mem := ha
    first_start := has
    first_unfinished := B.job_unfinished_at_start p haj
    no_completion := C.later
  }
  refine ⟨P, rfl, rfl, ?_⟩
  intro i hi
  obtain ⟨b, hb, hbt, hbs, hbi⟩ := P.mem_seen.mp hi
  have hh := B.only_block_started p hz hwz hlight hnc hj hr hb hbt hbs
  simpa [hbi] using hh

end RW1274
