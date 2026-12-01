import RW1274.WaitingEpisode

/-! # One completion between two interruption episodes

Interrupting arrivals in the two episodes are disjoint. Counting these
jobs, rather than counting arbitrary attempts, handles a restarted waiting
job after the completion. The completion contributes at most 1/R because
the second episode contains an interruption.

The first job after the completion may have run before it, so simply
adding the numbers of seen jobs would double-count. Erasing the first job
of each episode leaves exactly the interrupting arrivals; their release
times prove disjointness. `stop_bound` then composes the two cutoff bounds,
with at least one later interruption reducing the unit gap to at most 1/R.
-/

noncomputable section

namespace RW1274

theorem n_comp (R : ℝ) (a b : ℕ) (t : ℝ) : n R (a+b) t = n R b (n R a t) := by
  induction b with
  | zero => simp
  | succ b ih => simp only [Nat.add_succ, n_succ, ih]

variable {J : Type*} {I : Input J} {R D : ℝ} {E : Execution I R D}

namespace WaitingEpisode

theorem release_le_stop (P : WaitingEpisode E) {j : J} (hj : j ∈ P.seen) :
    I.release j ≤ P.stop := (le_max_right _ _).trans (P.time_bounds hj).2

/-- Erase the first job: all other seen jobs arrive as interruptors during
this episode. The first may instead be a restarted waiting job. -/
def interruptors (P : WaitingEpisode E) : Finset J := by
  classical
  exact P.seen.erase P.first.job

theorem mem_interruptors (P : WaitingEpisode E) {j : J} :
    j ∈ P.interruptors ↔ j ≠ P.first.job ∧ j ∈ P.seen := by
  classical
  exact Finset.mem_erase

theorem card_interruptors (P : WaitingEpisode E) :
    P.interruptors.card = P.seen.card-1 := by
  classical
  exact Finset.card_erase_of_mem P.first_seen

theorem interruptor_release (P : WaitingEpisode E) {j : J} (hj : j ∈ P.interruptors) :
    P.start < I.release j := P.nonroot_release (P.mem_interruptors.mp hj).2
      (P.mem_interruptors.mp hj).1

end WaitingEpisode

/-- Timing data for two completion-free episodes separated by a unit gap.
In applications that gap is p's final attempt. `bridge` records its length;
`middle` and `last` witness the attempt starts needed by the two stop bounds. -/
structure JoinedEpisodes (E : Execution I R D) where
  before : WaitingEpisode E
  after : WaitingEpisode E
  bridge : after.start = before.stop+1
  after_nontrivial : after.start < after.stop
  middle : Attempt J
  middle_mem : middle ∈ E.attempts
  middle_start : middle.start = before.stop
  last : Attempt J
  last_mem : last ∈ E.attempts
  last_start : last.start = after.stop

namespace JoinedEpisodes

variable (P : JoinedEpisodes E)

def interruptors : Finset J := by
  classical
  exact P.before.interruptors ∪ P.after.interruptors

theorem mem_interruptors {j : J} : j ∈ P.interruptors ↔
    j ∈ P.before.interruptors ∨ j ∈ P.after.interruptors := by
  classical
  exact Finset.mem_union

/-- The same job cannot interrupt in both episodes: the first episode
requires its release before the gap, the second strictly after the gap. -/
theorem disjoint : Disjoint P.before.interruptors P.after.interruptors := by
  classical
  apply Finset.disjoint_left.mpr
  intro j ha hb
  have hr₁ := P.before.release_le_stop (P.before.mem_interruptors.mp ha).2
  have hr₂ := P.after.interruptor_release hb
  linarith [P.bridge]

theorem card_interruptors : P.interruptors.card =
    (P.before.seen.card-1)+(P.after.seen.card-1) := by
  classical
  rw [interruptors, Finset.card_union_of_disjoint P.disjoint,
    P.before.card_interruptors, P.after.card_interruptors]

theorem interruptor_release {j : J} (hj : j ∈ P.interruptors) :
    P.before.start < I.release j := by
  classical
  rcases Finset.mem_union.mp hj with h | h
  · exact P.before.interruptor_release h
  · have hh := P.after.interruptor_release h
    linarith [P.bridge, P.before.start_le_stop]

theorem root_not_interruptor : P.before.first.job ∉ P.interruptors := by
  intro hi
  have hr := P.interruptor_release hi
  have hf := E.released P.before.first P.before.first_mem
  linarith [P.before.first_start]

/-- The initial job is not an interruptor. If all seen jobs lie in H,
at most |H|-1 distinct jobs can cause interruptions. -/
theorem count_bound (H : Finset J) (hA : P.before.seen ⊆ H) (hB : P.after.seen ⊆ H) :
    P.interruptors.card ≤ H.card-1 := by
  classical
  have hsub : insert P.before.first.job P.interruptors ⊆ H := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hA P.before.first_seen
    rcases P.mem_interruptors.mp hj with hj | hj
    · exact hA (P.before.mem_interruptors.mp hj).2
    · exact hB (P.after.mem_interruptors.mp hj).2
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem P.root_not_interruptor] at hh
  omega

/-- A second job already released by the initial time cannot be an
interruptor either, improving the count to |H|-2. -/
theorem two_excluded_count (H : Finset J) (hA : P.before.seen ⊆ H)
    (hB : P.after.seen ⊆ H) {j : J} (hj : j ∈ H)
    (hne : j ≠ P.before.first.job) (hr : I.release j ≤ P.before.start) :
    P.interruptors.card ≤ H.card-2 := by
  classical
  have hjn : j ∉ P.interruptors := by intro hi; linarith [P.interruptor_release hi]
  have hjn' : j ∉ insert P.before.first.job P.interruptors := by
    simp only [Finset.mem_insert]; tauto
  have hsub : insert j (insert P.before.first.job P.interruptors) ⊆ H := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hA P.before.first_seen
    rcases P.mem_interruptors.mp hi with hi | hi
    · exact hA (P.before.mem_interruptors.mp hi).2
    · exact hB (P.after.mem_interruptors.mp hi).2
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hjn', Finset.card_insert_of_notMem P.root_not_interruptor] at hh
  omega

theorem interruptor_heavy (hD : 0 ≤ D)
    (hA : ∀ j ∈ P.before.seen, 1 ≤ I.weight j)
    (hB : ∀ j ∈ P.after.seen, 1 ≤ I.weight j)
    {j : J} (hj : j ∈ P.interruptors) : D < I.weight j := by
  classical
  rcases Finset.mem_union.mp hj with hj | hj
  · exact P.before.nonroot_heavy hD hA (P.before.mem_interruptors.mp hj).2
      (P.before.mem_interruptors.mp hj).1
  · exact P.after.nonroot_heavy hD hB (P.after.mem_interruptors.mp hj).2
      (P.after.mem_interruptors.mp hj).1

/-- If the count reaches |H|-1, every job of H except the first is
one of the distinct interrupting arrivals. -/
theorem full_classification [DecidableEq J] (H : Finset J) (hA : P.before.seen ⊆ H)
    (hB : P.after.seen ⊆ H) (hcount : P.interruptors.card+1 = H.card) :
    H = insert P.before.first.job P.interruptors := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hA P.before.first_seen
    rcases P.mem_interruptors.mp hj with hj | hj
    · exact hA (P.before.mem_interruptors.mp hj).2
    · exact hB (P.after.mem_interruptors.mp hj).2
  · rw [Finset.card_insert_of_notMem P.root_not_interruptor]
    omega

/-- Compose the two episode bounds. The intervening unit gap contributes
1/R^m, where m >= 1 is the second episode's interruption count, hence
at most 1/R. This explicitly accounts for the position of the completion. -/
theorem stop_bound (hR : 1 < R) (ht : P.after.start ≤ T R) :
    P.after.stop ≤ n R P.interruptors.card P.before.start+1/R := by
  have hbT : P.before.start ≤ T R := by linarith [P.bridge, P.before.start_le_stop]
  have hbefore := P.before.stop_bound hR hbT P.middle_mem P.middle_start
  have hafter := P.after.stop_bound hR ht P.last_mem P.last_start
  -- The nontrivial second episode has at least one interruption.
  have hcount : 1 ≤ P.after.seen.card-1 := by
    by_contra hn
    have he : P.after.seen.card-1 = 0 := by omega
    rw [he, n] at hafter
    linarith [P.after_nontrivial]
  have hbridge : P.after.start ≤ n R (P.before.seen.card-1) P.before.start+1 := by
    linarith [P.bridge]
  have hm := n_mono (show 0 < R by linarith) (P.after.seen.card-1) hbridge
  -- The unit gap is divided by R once per later interruption; the
  -- remaining cutoff iterates combine by addition of the distinct counts.
  rw [n_add, ← n_comp, ← P.card_interruptors] at hm
  have hcredit := inverse_power_le_inverse hR.le hcount
  linarith

end JoinedEpisodes

end RW1274
