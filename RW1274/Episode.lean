import RW1274.FiniteChain
import RW1274.Predecessor

/-! # Completion-free episodes and the distinct-job interruption count

An episode runs from `start` to a later attempt start `stop`, with no
completed job in (start, stop]. Its first job starts on arrival and remains
unfinished at stop. Every subsequent start must therefore be a new
interrupting arrival. `seen` records jobs whose attempts start in the
closed interval [start, stop], including the attempt beginning at stop.
`stop_bound` is the time estimate used in `FinalReduction.lean`.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

/-- A completion-free trace interval whose first job starts on arrival.
The stop time is included; applications provide an attempt starting there. -/
structure Episode (E : Execution I R D) where
  start : ℝ
  stop : ℝ
  start_le_stop : start ≤ stop
  first : Attempt J
  first_mem : first ∈ E.attempts
  first_start : first.start = start
  first_release : I.release first.job = start
  first_unfinished : stop < E.finish first.job
  no_completion : ∀ j, start < E.finish j → stop < E.finish j

namespace Episode

variable {E : Execution I R D} (P : Episode E)

/-- Jobs with an actual attempt starting in [start,stop], including both endpoints. -/
def seen : Finset J := by
  classical
  exact (E.attempts.toFinset.filter (fun a => P.start ≤ a.start ∧ a.start ≤ P.stop)).image Attempt.job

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

/-- With no completion to trigger a waiting-job start, every start in this
episode is on the job's own arrival. -/
theorem starts_on_arrival {a : Attempt J} (ha : a ∈ E.attempts)
    (ht : P.start ≤ a.start) (hs : a.start ≤ P.stop) : I.release a.job = a.start := by
  by_cases he : a.start = P.start
  · have hea : a = P.first := E.same_start ha P.first_mem (he.trans P.first_start.symm)
    subst a
    exact P.first_release.trans P.first_start.symm
  · have hlt : P.start < a.start := lt_of_le_of_ne ht (Ne.symm he)
    rcases E.start_reason a ha with hr | ⟨b, hb, hbc, hbs⟩
    · exact hr
    · have hbf := E.completed_exact b hb hbc
      have hn := P.no_completion b.job (by linarith)
      linarith

theorem release_bounds {j : J} (hj : j ∈ P.seen) :
    P.start ≤ I.release j ∧ I.release j ≤ P.stop := by
  obtain ⟨a, ha, ht, hs, haj⟩ := P.mem_seen.mp hj
  have hr := P.starts_on_arrival ha ht hs
  rw [haj] at hr
  constructor <;> linarith

theorem root_unique {j : J} (hj : j ∈ P.seen) (hr : I.release j = P.start) :
    j = P.first.job := by
  obtain ⟨a, ha, ht, hs, haj⟩ := P.mem_seen.mp hj
  have hrel := P.starts_on_arrival ha ht hs
  have he : a = P.first := E.same_start ha P.first_mem (by rw [haj] at hrel; linarith [P.first_start])
  rw [he] at haj
  exact haj.symm

/-- Every start after the first interrupts an earlier episode job, occurs
before its cutoff, and exceeds its weight by the factor D. -/
theorem parent {j : J} (hj : j ∈ P.seen) (hr : P.start < I.release j) :
    ∃ i ∈ P.seen, I.release i < I.release j ∧
      I.release j < q R (I.release i) ∧ D*I.weight i < I.weight j := by
  obtain ⟨a, ha, hat, has, haj⟩ := P.mem_seen.mp hj
  have har := P.starts_on_arrival ha hat has
  rw [haj] at har
  obtain ⟨b, hb, hbf⟩ := E.predecessor_at_start ha
    (show I.release P.first.job < a.start by linarith [P.first_release])
    (show a.start < E.finish P.first.job by linarith [P.first_unfinished])
  have hbs : P.start ≤ b.start := by
    by_contra hh
    have ht := E.earlier_end_le hb P.first_mem
      (show b.start < P.first.start by linarith [P.first_start])
    linarith [P.first_start]
  have hdb := (E.duration b hb).1
  have hbend : b.start ≤ P.stop := by linarith
  have hbr := P.starts_on_arrival hb hbs hbend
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

theorem seen_time_bound (hR : 1 < R) (ht : P.start ≤ T R) {j : J} (hj : j ∈ P.seen) :
    I.release j ≤ n R (P.seen.card-1) P.start := by
  apply finite_parent_bound hR ht P.seen I.release ⟨P.first.job, P.first_seen⟩ ?_ j hj
  intro a ha hr
  obtain ⟨b, hb, hba, hq, _⟩ := P.parent ha hr
  exact ⟨b, hb, hba, hq⟩

/-- Bound the start at stop by at most card(seen)-1 cutoff steps from
start, using `finite_parent_bound` on the distinct arriving jobs. -/
theorem stop_bound (hR : 1 < R) (ht : P.start ≤ T R) {a : Attempt J}
    (ha : a ∈ E.attempts) (hs : a.start = P.stop) :
    P.stop ≤ n R (P.seen.card-1) P.start := by
  have hmem : a.job ∈ P.seen := P.mem_seen.mpr ⟨a, ha, by linarith [P.start_le_stop], hs.le, rfl⟩
  have hb := P.seen_time_bound hR ht hmem
  have hr := P.starts_on_arrival ha (by linarith [P.start_le_stop]) hs.le
  linarith

/-- If all seen jobs have weight at least 1, every job except the first
has weight strictly greater than D because it arrived as an interruptor. -/
theorem nonroot_heavy (hD : 0 ≤ D) (hweights : ∀ i ∈ P.seen, 1 ≤ I.weight i)
    {j : J} (hj : j ∈ P.seen) (hne : j ≠ P.first.job) : D < I.weight j := by
  have hr : P.start < I.release j := by
    have hh := (P.release_bounds hj).1
    apply lt_of_le_of_ne hh
    intro he
    exact hne (P.root_unique hj he.symm)
  obtain ⟨i, hi, _, _, hw⟩ := P.parent hj hr
  have hm := mul_le_mul_of_nonneg_left (hweights i hi) hD
  nlinarith

end Episode

end RW1274
