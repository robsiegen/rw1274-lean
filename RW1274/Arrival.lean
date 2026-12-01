import RW1274.ExecutionEvents

/-! # Release-time consequences of heaviest starts and rejected arrivals

These are the two basic ways of recovering release-time lower bounds:
a heavier unfinished job was not waiting at a lighter job's start, and a
job above the interruption threshold could not arrive before the cutoff
of a completed attempt. The second statement includes equality at the cutoff.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ} {E : Execution I R D}

/-- A heavier unfinished job cannot already have been available when a
lighter job started, since starts choose a heaviest available job. -/
theorem Execution.heavier_pending_released_after_start {a : Attempt J}
    (ha : a ∈ E.attempts) {j : J} (hw : I.weight a.job < I.weight j)
    (hu : a.start < E.finish j) : a.start < I.release j := by
  by_contra h
  have hh := E.heaviest_start a ha j (le_of_not_gt h) hu
  linarith

/-- A job above the interruption threshold, still unfinished after this
completed attempt, arrived at or after its cutoff. An earlier arrival
would either defeat the heaviest-start choice or force an interruption. -/
theorem Execution.final_attempt_release_lower (hR : 1 < R) (hD : 1 ≤ D)
    {a : Attempt J} (ha : a ∈ E.attempts) (hc : a.Complete) {j : J}
    (hw : D*I.weight a.job < I.weight j) (hu : a.finish < E.finish j) :
    q R a.start ≤ I.release j := by
  have hwa := I.weight_pos a.job
  have hheavier : I.weight a.job < I.weight j := by nlinarith
  have hstart : a.start < E.finish j := (E.duration a ha).1.trans hu
  have hr := E.heavier_pending_released_after_start ha hheavier hstart
  have han : 0 ≤ a.start := (I.release_nonneg a.job).trans (E.released a ha)
  have hq := cutoff_before_completion hR han
  unfold Attempt.Complete at hc
  by_contra h
  have hrq : I.release j < q R a.start := lt_of_not_ge h
  have hre : I.release j < a.finish := by linarith
  have hh := E.no_missed_interruption a ha j hr hre hrq
  linarith

end RW1274
