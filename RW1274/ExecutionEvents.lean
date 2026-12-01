import RW1274.Events
import RW1274.Model

/-! # Projection of actual contiguous attempts to the event lemma

This is the bridge from trace feasibility to the abstract event calculation.
`toReach` checks each actual attempt against the appropriate event rule.
The last two lemmas identify the unique attempt at a start time and then
the new arrival responsible for an interruption; the episode proofs use them.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

/-- Classify an actual attempt by whether it reaches its full unit length. -/
def Attempt.event (a : Attempt J) : Event := by
  classical
  exact if a.Complete then Event.complete else Event.interrupt

/-- Attempts are stored in reverse chronological order, as in `Reach`.
Each attempt is an actual member of the execution and begins exactly when
the preceding attempt ended. -/
inductive Execution.Contiguous (E : Execution I R D) (a : ℝ) :
    List (Attempt J) → ℝ → Prop where
  | initial : E.Contiguous a [] a
  | step {xs t} (hx : E.Contiguous a xs t) (b : Attempt J)
      (hb : b ∈ E.attempts) (hs : b.start = t) :
      E.Contiguous a (b :: xs) b.finish

/-- Every contiguous sequence of actual attempts satisfies the abstract
event rules, by the duration and interruption fields of `Execution`. -/
theorem Execution.Contiguous.toReach {E : Execution I R D} {a t : ℝ}
    {xs : List (Attempt J)} (h : E.Contiguous a xs t) :
    Reach R a (xs.map Attempt.event) t := by
  classical
  induction h with
  | initial => exact Reach.initial
  | step hx b hb hs ih =>
    have hd := E.duration b hb
    by_cases hc : b.Complete
    · simp only [List.map_cons, Attempt.event, ite_eq_left hc]
      apply Reach.complete ih
      · linarith
      · unfold Attempt.Complete at hc
        linarith
    · simp only [List.map_cons, Attempt.event, ite_eq_right hc]
      have hbshort : b.finish < b.start + 1 := lt_of_le_of_ne hd.2 hc
      apply Reach.interrupt ih
      · linarith
      · simpa [hs] using (E.interruption b hb hbshort).1

theorem Execution.Contiguous.event_bound {E : Execution I R D} {a t : ℝ}
    {xs : List (Attempt J)} (h : E.Contiguous a xs t) (hR : 0 < R) :
    t ≤ n R (interruptions (xs.map Attempt.event)) a +
      ((completionDelays (xs.map Attempt.event)).map (fun d => 1 / R ^ d)).sum :=
  RW1274.event_bound hR h.toReach

/-- Nonoverlap and positive durations make the attempt at a given start
time unique. This also handles simultaneous arriving jobs. -/
theorem Execution.same_start {E : Execution I R D} {a b : Attempt J}
    (ha : a ∈ E.attempts) (hb : b ∈ E.attempts) (hs : a.start = b.start) : a = b := by
  by_contra hn
  have hda := (E.duration a ha).1
  have hdb := (E.duration b hb).1
  rcases pairwise_either E.chronological ha hb hn with h | h <;> linarith

/-- Identify the actual next attempt with the arrival promised by the
interruption rule, using uniqueness at its start time. -/
theorem Execution.successor_of_interruption {E : Execution I R D} {a b : Attempt J}
    (ha : a ∈ E.attempts) (hb : b ∈ E.attempts)
    (hshort : a.finish < a.start + 1) (hnext : b.start = a.finish) :
    I.release b.job = b.start ∧ D * I.weight a.job < I.weight b.job := by
  obtain ⟨_, c, hc, hcs, hcr, hcw⟩ := E.interruption a ha hshort
  have he : c = b := E.same_start hc hb (by linarith)
  subst c
  exact ⟨by linarith, hcw⟩

end RW1274
