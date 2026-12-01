import RW1274.Basic

/-!
# Unit-job scheduling model

Inputs are finite, release times nonnegative, and weights positive. A
feasible offline schedule gives each job its final unit interval; abandoned
attempts are irrelevant to offline feasibility and can be deleted.

`Execution` below is a declarative trace semantics for RW. Its fields are
local execution rules, not structural conclusions of the competitive proof.
No competitive bound, block property, or interruption-count bound is built
into this definition.

Reading order: `Input` and `OfflineSchedule` specify the problem and objective;
`Execution` specifies the admissible online traces. Theorems below these
definitions derive elementary consequences of those rules. Finiteness of
the job type is imposed in the final theorem by using `Fin N`.
In this file `R` is the exact competitive parameter and `D` denotes Delta.
-/

noncomputable section

namespace RW1274

/-- Release times and weights indexed by a job type J. The final theorem
uses `Fin N`; this general definition itself does not require J to be finite. -/
structure Input (J : Type*) where
  release : J → ℝ
  weight : J → ℝ
  release_nonneg : ∀ j, 0 ≤ release j
  weight_pos : ∀ j, 0 < weight j

/-- An offline schedule is a collection of job completion times.
A job completes not earlier than one time unit after its release,
and distinct jobs have completion times at least one unit apart. -/
structure OfflineSchedule {J : Type*} (I : Input J) where
  finish : J → ℝ
  released : ∀ j, I.release j + 1 ≤ finish j
  separated : ∀ i j, i ≠ j → finish i + 1 ≤ finish j ∨ finish j + 1 ≤ finish i

/-- The maximum weighted completion time is at most B: every job j
satisfies `weight j * finish j <= B`. -/
def OfflineSchedule.CostAtMost {J : Type*} {I : Input J}
    (O : OfflineSchedule I) (B : ℝ) : Prop :=
  ∀ j, I.weight j * O.finish j ≤ B

/-- A job attempt is a record of a job's execution. If finish - start = 1, the attempt is successful. -/
structure Attempt (J : Type*) where
  job : J
  start : ℝ
  finish : ℝ

/-- A successful attempt consists of one uninterrupted unit of processing.
Earlier abandoned attempts provide no credit toward completion. -/
def Attempt.Complete {J : Type*} (a : Attempt J) : Prop := a.finish = a.start + 1

/-- An execution is a detailed description of the processing of an input by the online algorithm RW.

Note: The execution is not a schedule, but a trace of the algorithm's behavior.
It records all attempts, their start and finish times, and the final completion times of jobs.
The execution must satisfy several properties, including duration constraints,
release time constraints, chronological order of attempts,
and conditions for interruptions and missed interruptions.

NOTE: This Lean project does not contain a description of the RW algorithm itself,
but rather a formalization of its execution trace and properties. In particular,
the execution model captures the behavior of the algorithm in terms of job attempts,
completion times, and the conditions under which jobs are interrupted or completed.

This project does NOT prove that the RW algorithm indeed corresponds to the Execution
structure defined here, but rather provides a framework for analyzing the properties of such executions.
For instance, it does not formally prove that the RW algorithm will always produce an execution in which
all jobs are eventually completed, or any other properties of Execution defined below.
-/
structure Execution {J : Type*} (I : Input J) (R D : ℝ) where
  /-- Finite processing history, including abandoned and final attempts. -/
  attempts : List (Attempt J)
  /-- The final completion time advertised for each job. -/
  finish : J → ℝ
  /-- Every attempt uses a positive amount of time and at most one unit. -/
  duration : ∀ a ∈ attempts, a.start < a.finish ∧ a.finish ≤ a.start + 1
  /-- An attempt cannot start before its job arrives. -/
  released : ∀ a ∈ attempts, I.release a.job ≤ a.start
  /-- In list order, every earlier attempt ends before or at every later start. -/
  chronological : attempts.Pairwise (fun a b => a.finish ≤ b.start)
  /-- Every job eventually has a complete unit attempt ending at its advertised finish. -/
  final_attempt : ∀ j, ∃ a ∈ attempts,
    a.job = j ∧ a.Complete ∧ a.finish = finish j
  /-- Any successful attempt ends at that job's advertised final completion. -/
  completed_exact : ∀ a ∈ attempts, a.Complete → a.finish = finish a.job
  /-- No attempt starts at or after its job's final completion. -/
  no_work_after_finish : ∀ a ∈ attempts, a.start < finish a.job
  /-- At each start, choose a heaviest released job that is still unfinished. -/
  heaviest_start : ∀ a ∈ attempts, ∀ j,
    I.release j ≤ a.start → a.start < finish j → I.weight j ≤ I.weight a.job
  /-- Every time with pending work belongs to a processing interval [start,finish). -/
  nonidle : ∀ j t, I.release j ≤ t → t < finish j →
    ∃ a ∈ attempts, a.start ≤ t ∧ t < a.finish
  /-- Start on the job's own arrival, or immediately after a completed attempt. -/
  start_reason : ∀ a ∈ attempts,
    I.release a.job = a.start ∨
    ∃ b ∈ attempts, b.Complete ∧ b.finish = a.start
  /-- A short attempt ends before its cutoff and is replaced immediately by
  a new arrival of weight strictly above D times the interrupted weight. -/
  interruption : ∀ a ∈ attempts, a.finish < a.start + 1 →
    a.finish < q R a.start ∧
    ∃ b ∈ attempts, b.start = a.finish ∧ I.release b.job = a.finish ∧
      D * I.weight a.job < I.weight b.job
  /-- An arrival strictly inside an attempt and before its cutoff must fail
  the strict weight test; otherwise this attempt would have ended there. -/
  no_missed_interruption : ∀ a ∈ attempts, ∀ j,
    a.start < I.release j → I.release j < a.finish → I.release j < q R a.start →
      I.weight j ≤ D * I.weight a.job

/-- A critical job in an execution is any job with the highest weighted completion time. -/
def Execution.Critical {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) (z : J) : Prop :=
  ∀ j, I.weight j * E.finish j ≤ I.weight z * E.finish z

/-- All jobs in an offline schedule have positive completion times. -/
theorem OfflineSchedule.finish_pos {J : Type*} {I : Input J}
    (O : OfflineSchedule I) (j : J) : 0 < O.finish j := by
  have := O.released j
  have := I.release_nonneg j
  linarith

/-- A local form of Observation 3, retaining the endpoint restrictions.
If a job is released during an attempt but does not cause an interruption,
then either the job is released at or after the cutoff time or its weight does not exceed
D times the running job's weight. The hypotheses place the release strictly inside the attempt;
arrivals exactly at its start or finish are handled by the execution rules themselves.
-/
theorem Execution.arrival_after_cutoff_or_light {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) {a : Attempt J} (ha : a ∈ E.attempts) {j : J}
    (hstart : a.start < I.release j) (hend : I.release j < a.finish) :
    q R a.start ≤ I.release j ∨ I.weight j ≤ D * I.weight a.job := by
  by_cases h : I.release j < q R a.start
  · exact Or.inr (E.no_missed_interruption a ha j hstart hend h)
  · exact Or.inl (le_of_not_gt h)

/-- All interruptions take place before time T. -/
theorem Execution.interrupted_before_T {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) (hR : 1 < R) {a : Attempt J}
    (ha : a ∈ E.attempts) (hi : a.finish < a.start + 1) : a.finish < T R := by
  exact interruption_time_lt_T hR (E.duration a ha).1.le (E.interruption a ha hi).1

/-- Extract the chronological ordering of two distinct list members.
Pairwise stores only the forward list order, so either ordering is possible. -/
theorem pairwise_either {α : Type*} {rel : α → α → Prop} {xs : List α}
    (h : xs.Pairwise rel) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    rel a b ∨ rel b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact False.elim (hne rfl)
      · exact Or.inl (h.1 _ hb)
    · rcases hb with rfl | hb
      · exact Or.inr (h.1 _ ha)
      · exact ih h.2 ha hb

/-- Deleting all abandoned attempts leaves feasible, disjoint final unit
intervals. This connects the execution model to the offline capacity lemmas. -/
def Execution.finalSchedule {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) : OfflineSchedule I where
  finish := E.finish
  released := by
    intro j
    obtain ⟨a, ha, haj, hac, haf⟩ := E.final_attempt j
    have hr := E.released a ha
    rw [haj] at hr
    unfold Attempt.Complete at hac
    linarith
  separated := by
    intro i j hij
    obtain ⟨a, ha, hai, hac, haf⟩ := E.final_attempt i
    obtain ⟨b, hb, hbj, hbc, hbf⟩ := E.final_attempt j
    have hab : a ≠ b := by
      intro he
      apply hij
      calc
        i = a.job := hai.symm
        _ = b.job := congrArg Attempt.job he
        _ = j := hbj
    unfold Attempt.Complete at hac hbc
    rcases pairwise_either E.chronological ha hb hab with h | h
    · left; linarith
    · right; linarith

theorem Execution.finish_pos {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) (j : J) : 0 < E.finish j :=
  E.finalSchedule.finish_pos j

/-- A job at least as heavy as the critical job must finish no later;
otherwise it would have a larger weighted completion time. -/
theorem Execution.heavy_finishes_by_critical {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) {z j : J} (hz : E.Critical z)
    (hw : I.weight z ≤ I.weight j) : E.finish j ≤ E.finish z := by
  have hc := hz j
  have hwz := I.weight_pos z
  have hfj := E.finish_pos j
  have hm := mul_le_mul_of_nonneg_right hw hfj.le
  nlinarith

/-- Even an abandoned attempt ends no later than its job's final completion.
This follows from nonoverlap with the final attempt and the prohibition
on starting work after that completion. -/
theorem Execution.attempt_finish_le_job_finish {J : Type*} {I : Input J} {R D : ℝ}
    (E : Execution I R D) {a : Attempt J} (ha : a ∈ E.attempts) :
    a.finish ≤ E.finish a.job := by
  obtain ⟨b, hb, hbj, hbc, hbf⟩ := E.final_attempt a.job
  by_cases he : a = b
  · subst b
    exact hbf.le
  · have hstart := E.no_work_after_finish a ha
    have hdb := (E.duration b hb).1
    rcases pairwise_either E.chronological ha hb he with h | h <;> linarith

end RW1274
