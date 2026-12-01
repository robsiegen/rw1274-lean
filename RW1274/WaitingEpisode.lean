import RW1274.Episode

/-! # Completion-free episodes whose first job may already be waiting

This variant is needed immediately after a completion: the first job
may have arrived earlier, while all later starts are still new arrivals.
`nodeTime j = max start (release j)` uses the actual start time for that
first job and the release time for every later job. This is bookkeeping
for the proof; it does not change any release time in the input.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

/-- The post-completion variant of `Episode`: the initial job may already
be waiting. No job completes in (start,stop]. -/
structure WaitingEpisode (E : Execution I R D) where
  start : ℝ
  stop : ℝ
  start_le_stop : start ≤ stop
  first : Attempt J
  first_mem : first ∈ E.attempts
  first_start : first.start = start
  first_unfinished : stop < E.finish first.job
  no_completion : ∀ j, start < E.finish j → stop < E.finish j

namespace WaitingEpisode

variable {E : Execution I R D} (P : WaitingEpisode E)

/-- Jobs whose attempts start in [start,stop]; the first job is included
even if its release predates start. -/
def seen : Finset J := by
  classical
  exact (E.attempts.toFinset.filter (fun a => P.start ≤ a.start ∧ a.start ≤ P.stop)).image Attempt.job

/-- Use start for an initially waiting job and its release for any later
arrival. `time_of_start` proves this equals each seen job's actual start. -/
def nodeTime (j : J) : ℝ := max P.start (I.release j)

theorem mem_seen {j : J} : j ∈ P.seen ↔
    ∃ a ∈ E.attempts, P.start ≤ a.start ∧ a.start ≤ P.stop ∧ a.job = j := by
  classical
  simp only [seen, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨a, ⟨ha, ht, hs⟩, hj⟩
    exact ⟨a, ha, ht, hs, hj⟩
  · rintro ⟨a, ha, ht, hs, hj⟩
    exact ⟨a, ⟨ha, ht, hs⟩, hj⟩

theorem first_seen : P.first.job ∈ P.seen :=
  P.mem_seen.mpr ⟨P.first, P.first_mem, P.first_start.ge,
    P.first_start.le.trans P.start_le_stop, rfl⟩

/-- Only the first start can use a previously waiting job; there is no
later completion to permit another such start. -/
theorem later_starts_on_arrival {a : Attempt J} (ha : a ∈ E.attempts)
    (ht : P.start < a.start) (hs : a.start ≤ P.stop) : I.release a.job = a.start := by
  rcases E.start_reason a ha with hr | ⟨b, hb, hbc, hbs⟩
  · exact hr
  · have hbf := E.completed_exact b hb hbc
    have hn := P.no_completion b.job (by linarith)
    linarith

theorem time_of_start {a : Attempt J} (ha : a ∈ E.attempts)
    (ht : P.start ≤ a.start) (hs : a.start ≤ P.stop) : P.nodeTime a.job = a.start := by
  by_cases he : a.start = P.start
  · have hr := E.released a ha
    dsimp [nodeTime]
    rw [max_eq_left (by linarith : I.release a.job ≤ P.start)]
    exact he.symm
  · have hr := P.later_starts_on_arrival ha (lt_of_le_of_ne ht (Ne.symm he)) hs
    simp only [nodeTime, hr, max_eq_right ht]

theorem first_time : P.nodeTime P.first.job = P.start := by
  have hh := P.time_of_start P.first_mem P.first_start.ge
    (P.first_start.le.trans P.start_le_stop)
  exact hh.trans P.first_start

theorem root_unique {j : J} (hj : j ∈ P.seen) (hr : P.nodeTime j = P.start) :
    j = P.first.job := by
  obtain ⟨a, ha, ht, hs, haj⟩ := P.mem_seen.mp hj
  have hrel := P.time_of_start ha ht hs
  have he : a = P.first := E.same_start ha P.first_mem (by rw [haj] at hrel; linarith [P.first_start])
  rw [he] at haj
  exact haj.symm

theorem time_bounds {j : J} (hj : j ∈ P.seen) :
    P.start ≤ P.nodeTime j ∧ P.nodeTime j ≤ P.stop := by
  obtain ⟨a, ha, ht, hs, haj⟩ := P.mem_seen.mp hj
  have hr := P.time_of_start ha ht hs
  rw [haj] at hr
  constructor <;> linarith

/-- The interrupted predecessor supplies the parent relation for nodeTime,
including when that predecessor is the initially waiting job. -/
theorem parent {j : J} (hj : j ∈ P.seen) (hr : P.start < P.nodeTime j) :
    ∃ i ∈ P.seen, P.nodeTime i < P.nodeTime j ∧
      P.nodeTime j < q R (P.nodeTime i) ∧ D*I.weight i < I.weight j := by
  obtain ⟨a, ha, hat, has, haj⟩ := P.mem_seen.mp hj
  have har := P.time_of_start ha hat has
  rw [haj] at har
  have hfirstrel := E.released P.first P.first_mem
  obtain ⟨b, hb, hbf⟩ := E.predecessor_at_start ha
    (show I.release P.first.job < a.start by linarith [P.first_start])
    (show a.start < E.finish P.first.job by linarith [P.first_unfinished])
  have hbs : P.start ≤ b.start := by
    by_contra hh
    have ht := E.earlier_end_le hb P.first_mem
      (show b.start < P.first.start by linarith [P.first_start])
    linarith [P.first_start]
  have hdb := (E.duration b hb).1
  have hbend : b.start ≤ P.stop := by linarith
  have hbr := P.time_of_start hb hbs hbend
  have hbc : ¬b.Complete := by
    intro hc
    have hf := E.completed_exact b hb hc
    have hn := P.no_completion b.job (by linarith)
    linarith
  have hshort : b.finish < b.start+1 := lt_of_le_of_ne (E.duration b hb).2 hbc
  have hcut := (E.interruption b hb hshort).1
  have hheavy := (E.successor_of_interruption hb ha hshort hbf.symm).2
  refine ⟨b.job, P.mem_seen.mpr ⟨b, hb, hbs, hbend, rfl⟩, ?_, ?_, ?_⟩
  · linarith
  · simpa [hbr, har, hbf] using hcut
  · simpa [haj] using hheavy

/-- The same card(seen)-1 cutoff bound as for `Episode`, now measured
from the first start rather than its possibly earlier release. -/
theorem stop_bound (hR : 1 < R) (ht : P.start ≤ T R) {a : Attempt J}
    (ha : a ∈ E.attempts) (hs : a.start = P.stop) :
    P.stop ≤ n R (P.seen.card-1) P.start := by
  have hmem : a.job ∈ P.seen := P.mem_seen.mpr
    ⟨a, ha, by linarith [P.start_le_stop], hs.le, rfl⟩
  have hp (j : J) (hj : j ∈ P.seen) (hjr : P.start < P.nodeTime j) := P.parent hj hjr
  have hb := finite_parent_bound hR ht P.seen P.nodeTime ⟨P.first.job, P.first_seen⟩
    (fun j hj hjr => by obtain ⟨i, hi, hij, hq, _⟩ := hp j hj hjr; exact ⟨i, hi, hij, hq⟩)
    a.job hmem
  have hr := P.time_of_start ha (by linarith [P.start_le_stop]) hs.le
  linarith

/-- All seen jobs other than the first arrive strictly after the episode start. -/
theorem nonroot_release {j : J} (hj : j ∈ P.seen) (hne : j ≠ P.first.job) :
    P.start < I.release j := by
  have ht : P.start < P.nodeTime j := by
    apply lt_of_le_of_ne (P.time_bounds hj).1
    intro he
    exact hne (P.root_unique hj he.symm)
  simpa only [nodeTime, lt_max_iff, lt_self_iff_false, false_or] using ht

/-- Every job except the first arrived as an interruptor; if its predecessor
had weight at least 1, its weight is above D. -/
theorem nonroot_heavy (hD : 0 ≤ D) (hweights : ∀ i ∈ P.seen, 1 ≤ I.weight i)
    {j : J} (hj : j ∈ P.seen) (hne : j ≠ P.first.job) : D < I.weight j := by
  have ht : P.start < P.nodeTime j := (P.nonroot_release hj hne).trans_le (le_max_right _ _)
  obtain ⟨i, hi, _, _, hw⟩ := P.parent hj ht
  have hm := mul_le_mul_of_nonneg_left (hweights i hi) hD
  nlinarith

end WaitingEpisode

/-- A completion with a job still waiting is immediately followed by a start. -/
theorem Execution.start_after_completion {E : Execution I R D} {a : Attempt J}
    (ha : a ∈ E.attempts) (_hc : a.Complete) {j : J}
    (hr : I.release j ≤ a.finish) (hu : a.finish < E.finish j) :
    ∃ b ∈ E.attempts, b.start = a.finish := by
  obtain ⟨b, hb, hbs, hbf⟩ := E.nonidle j a.finish hr hu
  have hab : a ≠ b := by intro he; subst b; linarith
  rcases pairwise_either E.chronological ha hb hab with h | h
  · exact ⟨b, hb, le_antisymm hbs h⟩
  · have hd := (E.duration a ha).1
    linarith

end RW1274
