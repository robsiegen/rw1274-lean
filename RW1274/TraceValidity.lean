import RW1274.TraceConstruction

/-! From operational runs to the existing declarative Execution model.
The induction invariant is a suffix certificate: only jobs in U need to
complete, and the first attempt may start at the incoming clock. -/
noncomputable section
namespace RW1274
namespace TraceConstruction

variable {J : Type*}

structure Suffix (I : Input J) (R D : ℝ) (U : Finset J) (t : ℝ)
    (xs : List (Attempt J)) where
  finish : J → ℝ
  job_mem : ∀ a ∈ xs, a.job ∈ U
  clock : ∀ a ∈ xs, t ≤ a.start
  duration : ∀ a ∈ xs, a.start < a.finish ∧ a.finish ≤ a.start + 1
  released : ∀ a ∈ xs, I.release a.job ≤ a.start
  chronological : xs.Pairwise (fun a b => a.finish ≤ b.start)
  final_attempt : ∀ j ∈ U, ∃ a ∈ xs, a.job = j ∧ a.Complete ∧ a.finish = finish j
  completed_exact : ∀ a ∈ xs, a.Complete → a.finish = finish a.job
  no_work_after_finish : ∀ a ∈ xs, a.start < finish a.job
  heaviest_start : ∀ a ∈ xs, ∀ j ∈ U,
    I.release j ≤ a.start → a.start < finish j → I.weight j ≤ I.weight a.job
  nonidle : ∀ j ∈ U, ∀ x, t ≤ x → I.release j ≤ x → x < finish j →
    ∃ a ∈ xs, a.start ≤ x ∧ x < a.finish
  start_reason : ∀ a ∈ xs, a.start = t ∨ I.release a.job = a.start ∨
    ∃ b ∈ xs, b.Complete ∧ b.finish = a.start
  interruption : ∀ a ∈ xs, a.finish < a.start + 1 →
    a.finish < q R a.start ∧
    ∃ b ∈ xs, b.start = a.finish ∧ I.release b.job = a.finish ∧
      D * I.weight a.job < I.weight b.job
  no_missed : ∀ a ∈ xs, ∀ j ∈ U, a.start < I.release j →
    I.release j < a.finish → I.release j < q R a.start →
    I.weight j ≤ D * I.weight a.job

theorem Suffix.finish_after {I : Input J} {R D : ℝ} {U : Finset J}
    {t : ℝ} {xs : List (Attempt J)} (S : Suffix I R D U t xs)
    {j : J} (hj : j ∈ U) : t < S.finish j := by
  obtain ⟨a, ha, _, _, hf⟩ := S.final_attempt j hj
  rw [← hf]
  exact (S.clock a ha).trans_lt (S.duration a ha).1

variable [LinearOrder J]

/-- If a job is not retained by a step, it is the job just completed. -/
theorem removed_job {U : Finset J} {a : Attempt J} {j : J}
    (hj : j ∈ U) (hn : j ∉ remaining U a) : a.Complete ∧ j = a.job := by
  classical
  by_contra h
  apply hn
  apply mem_remaining.mpr
  refine ⟨hj, ?_⟩
  intro hc he
  exact h ⟨hc, he⟩

/-- Extend a certified suffix backwards by one event. The interruption case
is the essential bridge: the next dispatch is at the interrupting time, and
no job released earlier can be as heavy as an eligible new arrival. -/
def prepend {I : Input J} {R D : ℝ} (hD : 1 ≤ D)
    {U : Finset J} {t : ℝ} {a : Attempt J} {xs : List (Attempt J)}
    (h : Step I R D U t a)
    (S : Suffix I R D (remaining U a) a.finish xs) :
    Suffix I R D U t (a :: xs) := by
  classical
  let F : J → ℝ := fun j => if j ∈ remaining U a then S.finish j else a.finish
  have keep (j : J) (hj : j ∈ remaining U a) : F j = S.finish j := by simp only [F, ite_eq_left hj]
  have drop (j : J) (hj : j ∉ remaining U a) : F j = a.finish := by simp only [F, ite_eq_right hj]
  have after (j : J) (hj : j ∈ U) : a.start < F j := by
    by_cases hn : j ∈ remaining U a
    · rw [keep j hn]
      exact h.duration.1.trans (S.finish_after hn)
    · rw [drop j hn]
      exact h.duration.1
  have threshold : I.weight a.job ≤ D * I.weight a.job := by
    simpa using mul_le_mul_of_nonneg_right hD (I.weight_pos a.job).le
  have replacement (hs : a.finish < a.start + 1) (b : Attempt J)
      (hb : b ∈ xs) (hbs : b.start = a.finish) :
      I.release b.job = a.finish ∧ D * I.weight a.job < I.weight b.job := by
    obtain ⟨j, hj, he, hjr⟩ := h.short hs
    have hc : ¬ a.Complete := ne_of_lt hs
    have hjn : j ∈ remaining U a := mem_remaining.mpr ⟨hj, fun hc' => (hc hc').elim⟩
    have hw := S.heaviest_start b hb j hjn (by simp [hjr, hbs])
      (by rw [hbs]; exact S.finish_after hjn)
    have heavy := he.2.2.2.trans_le hw
    refine ⟨?_, heavy⟩
    have hr := S.released b hb
    rw [hbs] at hr
    apply le_antisymm hr
    by_contra hn
    have hbr : I.release b.job < a.finish := lt_of_not_ge hn
    have hbU := remaining_subset U a (S.job_mem b hb)
    by_cases hbefore : I.release b.job ≤ a.start
    · exact (not_lt_of_ge ((h.heaviest b.job hbU hbefore).trans threshold)) heavy
    · have hq : I.release b.job < q R a.start := by
        have hh := he.2.2.1
        rw [hjr] at hh
        exact hbr.trans hh
      exact (not_lt_of_ge (h.no_missed hbU (lt_of_not_ge hbefore) hbr hq)) heavy
  refine {
    finish := F
    job_mem := ?_
    clock := ?_
    duration := ?_
    released := ?_
    chronological := ?_
    final_attempt := ?_
    completed_exact := ?_
    no_work_after_finish := ?_
    heaviest_start := ?_
    nonidle := ?_
    start_reason := ?_
    interruption := ?_
    no_missed := ?_ }
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.job_mem
    · exact remaining_subset U a (S.job_mem b hb)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.clock
    · exact h.clock.trans (h.duration.1.le.trans (S.clock b hb))
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.duration
    · exact S.duration b hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.released
    · exact S.released b hb
  · exact List.pairwise_cons.mpr ⟨fun b hb => S.clock b hb, S.chronological⟩
  · intro j hj
    by_cases hn : j ∈ remaining U a
    · obtain ⟨b, hb, hjb, hc, hf⟩ := S.final_attempt j hn
      exact ⟨b, List.mem_cons_of_mem _ hb, hjb, hc, hf.trans (keep j hn).symm⟩
    · obtain ⟨hc, rfl⟩ := removed_job hj hn
      exact ⟨a, (by simp), rfl, hc, (drop _ hn).symm⟩
  · intro b hb hc
    rcases List.mem_cons.mp hb with rfl | hb
    · have hn : b.job ∉ remaining U b := fun hn => (mem_remaining.mp hn).2 hc rfl
      exact (drop _ hn).symm
    · rw [keep _ (S.job_mem b hb)]
      exact S.completed_exact b hb hc
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact after _ h.job_mem
    · rw [keep _ (S.job_mem b hb)]
      exact S.no_work_after_finish b hb
  · intro b hb j hj hr hf
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.heaviest j hj hr
    · by_cases hn : j ∈ remaining U a
      · exact S.heaviest_start b hb j hn hr (by rwa [keep j hn] at hf)
      · rw [drop j hn] at hf
        exact (not_lt_of_ge (S.clock b hb) hf).elim
  · intro j hj x htx hr hf
    have hs := h.no_pending_before hj htx hr
    by_cases he : x < a.finish
    · exact ⟨a, (by simp), hs, he⟩
    · have hn : j ∈ remaining U a := by
        by_contra hn
        rw [drop j hn] at hf
        exact he hf
      obtain ⟨b, hb, hbs, hbf⟩ := S.nonidle j hn x (le_of_not_gt he) hr
        (by rwa [keep j hn] at hf)
      exact ⟨b, List.mem_cons_of_mem _ hb, hbs, hbf⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases h.start_reason with hs | hr
      · exact Or.inl hs
      · exact Or.inr (Or.inl hr)
    · rcases S.start_reason b hb with hbs | hr | ⟨c, hc, hcc, hcf⟩
      · by_cases hc : a.Complete
        · exact Or.inr (Or.inr ⟨a, (by simp), hc, hbs.symm⟩)
        · have hs : a.finish < a.start + 1 := lt_of_le_of_ne h.duration.2 hc
          exact Or.inr (Or.inl ((replacement hs b hb hbs).1.trans hbs.symm))
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨c, List.mem_cons_of_mem _ hc, hcc, hcf⟩)
  · intro b hb hs
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨j, _, he, hjr⟩ := h.short hs
      have hq := he.2.2.1
      rw [hjr] at hq
      have hn : b.job ∈ remaining U b :=
        mem_remaining.mpr ⟨h.job_mem, fun hc => (ne_of_lt hs hc).elim⟩
      obtain ⟨c, hc, hcs, _⟩ := S.nonidle b.job hn b.finish le_rfl
        (h.released.trans h.duration.1.le) (S.finish_after hn)
      have hcs' := le_antisymm hcs (S.clock c hc)
      obtain ⟨hr, hw⟩ := replacement hs c hc hcs'
      exact ⟨hq, c, List.mem_cons_of_mem _ hc, hcs', hr, hw⟩
    · obtain ⟨hq, c, hc, hcs, hcr, hw⟩ := S.interruption b hb hs
      exact ⟨hq, c, List.mem_cons_of_mem _ hc, hcs, hcr, hw⟩
  · intro b hb j hj hs he hq
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.no_missed hj hs he hq
    · by_cases hn : j ∈ remaining U a
      · exact S.no_missed b hb j hn hs he hq
      · obtain ⟨_, rfl⟩ := removed_job hj hn
        exact (not_lt_of_ge (h.released.trans (h.duration.1.le.trans (S.clock b hb))) hs).elim

/-- Every complete operational run has a suffix certificate. -/
theorem Run.certified {I : Input J} {R D : ℝ} (hD : 1 ≤ D)
    {U : Finset J} {t : ℝ} {xs : List (Attempt J)} (h : Run I R D U t xs) :
    Nonempty (Suffix I R D U t xs) := by
  induction h with
  | done t =>
    refine ⟨{ finish := fun _ => t,
              chronological := by simp,
              job_mem := ?_, clock := ?_, duration := ?_, released := ?_,
              final_attempt := ?_, completed_exact := ?_, no_work_after_finish := ?_,
              heaviest_start := ?_, nonidle := ?_, start_reason := ?_,
              interruption := ?_, no_missed := ?_ }⟩ <;> simp
  | cons hstep _ ih =>
    obtain ⟨S⟩ := ih
    exact ⟨prepend hD hstep S⟩

/-- Discharge the initial-clock exception using nonnegative release times. -/
def Suffix.toExecution [Fintype J] {I : Input J} {R D : ℝ}
    {xs : List (Attempt J)} (S : Suffix I R D Finset.univ 0 xs) : Execution I R D where
  attempts := xs
  finish := S.finish
  duration := S.duration
  released := S.released
  chronological := S.chronological
  final_attempt := fun j => S.final_attempt j (Finset.mem_univ j)
  completed_exact := S.completed_exact
  no_work_after_finish := S.no_work_after_finish
  heaviest_start := fun a ha j => S.heaviest_start a ha j (Finset.mem_univ j)
  nonidle := fun j t hr hf => S.nonidle j (Finset.mem_univ j) t
    ((I.release_nonneg j).trans hr) hr hf
  start_reason := by
    intro a ha
    rcases S.start_reason a ha with ht | h | h
    · exact Or.inl (le_antisymm (S.released a ha) (by rw [ht]; exact I.release_nonneg a.job))
    · exact Or.inl h
    · exact Or.inr h
  interruption := S.interruption
  no_missed_interruption := fun a ha j => S.no_missed a ha j (Finset.mem_univ j)

/-- Existence in the original model, with the operational witness retained. -/
theorem execution_exists {N : ℕ} (I : Input (Fin N)) (R D : ℝ) (hD : 1 ≤ D) :
    ∃ E : Execution I R D, Run I R D Finset.univ 0 E.attempts ∧
      E.attempts.length ≤ 2 * N := by
  obtain ⟨xs, hx, hl⟩ := run_exists I R D (Finset.univ : Finset (Fin N)) 0
  obtain ⟨S⟩ := hx.certified hD
  refine ⟨S.toExecution, hx, ?_⟩
  have hb := budget_le_two_card I (Finset.univ : Finset (Fin N)) 0
  change xs.length ≤ 2 * N
  simpa using hl.trans hb

end TraceConstruction
end RW1274
