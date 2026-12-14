import RW1274.TraceValidity

/-! Prefix consistency. Inputs may differ after the observation horizon;
even the finite sets of job labels may differ. The labels of already
released jobs are fixed, including for the deterministic tie-breaking rule. -/
noncomputable section
namespace RW1274
namespace TraceConstruction

variable {J : Type*} [LinearOrder J]

/-- The two unfinished sets have exactly the same released labeled jobs
through H, with identical release times and weights. -/
structure AgreeThrough (I K : Input J) (U V : Finset J) (H : ℝ) : Prop where
  visible : ∀ j, (j ∈ U ∧ I.release j ≤ H) ↔ (j ∈ V ∧ K.release j ≤ H)
  data : ∀ j ∈ U, I.release j ≤ H → I.release j = K.release j ∧ I.weight j = K.weight j

theorem AgreeThrough.symm {I K : Input J} {U V : Finset J} {H : ℝ}
    (h : AgreeThrough I K U V H) : AgreeThrough K I V U H := by
  refine ⟨fun j => (h.visible j).symm, ?_⟩
  intro j hj hr
  obtain ⟨hj', hr'⟩ := (h.visible j).mpr ⟨hj, hr⟩
  obtain ⟨he, hw⟩ := h.data j hj' hr'
  exact ⟨he.symm, hw.symm⟩

/-- A dispatch by H determines the same dispatch time and job in both
runs. Only data of jobs visible by H are used. -/
theorem Step.dispatch_agrees {I K : Input J} {R D H t : ℝ} {U V : Finset J}
    {a b : Attempt J} (ha : Step I R D U t a) (hb : Step K R D V t b)
    (h : AgreeThrough I K U V H) (hH : a.start ≤ H) :
    a.start = b.start ∧ a.job = b.job := by
  have arH := ha.released.trans hH
  have haV := ((h.visible a.job).mp ⟨ha.job_mem, arH⟩).1
  obtain ⟨har, haw⟩ := h.data a.job ha.job_mem arH
  have hba := hb.no_pending_before haV ha.clock (by rw [← har]; exact ha.released)
  have brH := hb.released.trans (hba.trans hH)
  have hbU := ((h.visible b.job).mpr ⟨hb.job_mem, brH⟩).1
  obtain ⟨hbr, hbw⟩ := h.symm.data b.job hb.job_mem brH
  have hab := ha.no_pending_before hbU hb.clock (by rw [← hbr]; exact hb.released)
  have hs := le_antisymm hab hba
  have hra : K.release a.job ≤ b.start := by rw [← har, ← hs]; exact ha.released
  have hrb : I.release b.job ≤ a.start := by rw [← hbr, hs]; exact hb.released
  have hw1 := ha.heaviest b.job hbU hrb
  have hw2 := hb.heaviest a.job haV hra
  rw [← haw, hbw] at hw2
  have hw := le_antisymm hw1 hw2
  have hj1 := ha.tie b.job hbU hrb hw
  have hj2 := hb.tie a.job haV hra (by rw [← haw, hbw, hw])
  exact ⟨hs, le_antisymm hj1 hj2⟩

/-- If one attempt has ended by H, and the dispatches agree, the other
attempt cannot end later. This includes a normal completion at H. -/
theorem Step.end_le {I K : Input J} {R D H t : ℝ} {U V : Finset J}
    {a b : Attempt J} (ha : Step I R D U t a) (hb : Step K R D V t b)
    (h : AgreeThrough I K U V H) (hs : a.start = b.start)
    (hj : a.job = b.job) (hH : a.finish ≤ H) : b.finish ≤ a.finish := by
  by_cases hc : a.Complete
  · unfold Attempt.Complete at hc
    rw [hc, hs]
    exact hb.duration.2
  · have hshort : a.finish < a.start + 1 := lt_of_le_of_ne ha.duration.2 hc
    obtain ⟨j, hjU, he, hr⟩ := ha.short hshort
    have hjH : I.release j ≤ H := hr.le.trans hH
    have hjV := ((h.visible j).mp ⟨hjU, hjH⟩).1
    obtain ⟨hjr, hjw⟩ := h.data j hjU hjH
    have haw := (h.data a.job ha.job_mem
      (ha.released.trans (ha.duration.1.le.trans hH))).2
    have he' : Eligible K R D b j := by
      unfold Eligible at he ⊢
      rw [← hs, ← hj, ← hjr, ← hjw, ← haw]
      exact he
    exact (hb.first j hjV he').trans (by simp [← hjr, hr])

/-- After a common completed event (including an interruption), the
visible unfinished sets still agree. -/
theorem AgreeThrough.remaining {I K : Input J} {U V : Finset J} {H : ℝ}
    (h : AgreeThrough I K U V H) {a b : Attempt J}
    (hj : a.job = b.job) (hc : a.Complete ↔ b.Complete) :
    AgreeThrough I K (TraceConstruction.remaining U a) (TraceConstruction.remaining V b) H := by
  refine ⟨?_, ?_⟩
  · intro j
    simp only [mem_remaining]
    constructor
    · rintro ⟨⟨hU, hne⟩, hr⟩
      obtain ⟨hV, hr'⟩ := (h.visible j).mp ⟨hU, hr⟩
      exact ⟨⟨hV, fun hb he => hne (hc.mpr hb) (he.trans hj.symm)⟩, hr'⟩
    · rintro ⟨⟨hV, hne⟩, hr⟩
      obtain ⟨hU, hr'⟩ := (h.visible j).mpr ⟨hV, hr⟩
      exact ⟨⟨hU, fun ha he => hne (hc.mp ha) (he.trans hj)⟩, hr'⟩
  · intro j hjU hr
    exact h.data j (remaining_subset U a hjU) hr

/-- Observe all dispatches at or before H, recording an end time only
when the end event has actually occurred. In particular a job dispatched
exactly at H is visible, but its future end time is not. -/
def observe (H : ℝ) : List (Attempt J) → List (J × ℝ × Option ℝ)
  | [] => []
  | a :: xs => by
    classical
    exact if a.start ≤ H then
      if a.finish ≤ H then (a.job, a.start, some a.finish) :: observe H xs
      else [(a.job, a.start, none)]
    else []

/-- Prefix consistency for arbitrary finite active sets of persistent job
labels. The two full runs can have different lengths and future inputs. -/
theorem Run.prefix {I K : Input J} {R D H t : ℝ} {U V : Finset J}
    {xs ys : List (Attempt J)} (hA : Run I R D U t xs)
    (hB : Run K R D V t ys) (h : AgreeThrough I K U V H) :
    observe H xs = observe H ys := by
  classical
  induction hA generalizing V ys with
  | done t =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      cases hB with
      | cons hb htail =>
        have hlate : ¬ b.start ≤ H := by
          intro hstart
          have hv := (h.visible b.job).mpr ⟨hb.job_mem, hb.released.trans hstart⟩
          simpa using hv.1
        simp [observe, hlate]
  | @cons U t a xs ha htail ih =>
    cases ys with
    | nil =>
      cases hB with
      | done =>
        have hlate : ¬ a.start ≤ H := by
          intro hstart
          have hv := (h.visible a.job).mp ⟨ha.job_mem, ha.released.trans hstart⟩
          simpa using hv.1
        simp [observe, hlate]
    | cons b ys =>
      cases hB with
      | cons hb htailB =>
        by_cases hstart : a.start ≤ H
        · obtain ⟨hs, hj⟩ := ha.dispatch_agrees hb h hstart
          have hstartB : b.start ≤ H := hs ▸ hstart
          by_cases hend : a.finish ≤ H
          · have hba := ha.end_le hb h hs hj hend
            have hendB := hba.trans hend
            have hab := hb.end_le ha h.symm hs.symm hj.symm hendB
            have he := le_antisymm hab hba
            have hc : a.Complete ↔ b.Complete := by simp [Attempt.Complete, hs, he]
            have htailAgree := h.remaining hj hc
            have htailB' : Run K R D (remaining V b) a.finish ys := by
              rw [he]; exact htailB
            have hobs := ih htailB' htailAgree
            simp [observe, hstart, hstartB, hend, hendB, hs, hj, he, hobs]
          · have hendB : ¬ b.finish ≤ H := by
              intro hbH
              exact hend ((hb.end_le ha h.symm hs.symm hj.symm hbH).trans hbH)
            simp [observe, hstart, hstartB, hend, hendB, hs, hj]
        · have hstartB : ¬ b.start ≤ H := by
            intro hbH
            obtain ⟨hs, _⟩ := hb.dispatch_agrees ha h.symm hbH
            exact hstart (hs ▸ hbH)
          simp [observe, hstart, hstartB]

/-- A fixed choice of execution; causality is independent of the choice
because every operational run has the same observed prefix. -/
def causalExecution {N : ℕ} (I : Input (Fin N)) (R D : ℝ) (hD : 1 ≤ D) :
    Execution I R D := Classical.choose (execution_exists I R D hD)

theorem causalExecution_run {N : ℕ} (I : Input (Fin N)) (R D : ℝ) (hD : 1 ≤ D) :
    Run I R D Finset.univ 0 (causalExecution I R D hD).attempts :=
  (Classical.choose_spec (execution_exists I R D hD)).1

theorem causalExecution_length {N : ℕ} (I : Input (Fin N)) (R D : ℝ) (hD : 1 ≤ D) :
    (causalExecution I R D hD).attempts.length ≤ 2 * N :=
  (Classical.choose_spec (execution_exists I R D hD)).2

theorem causalExecution_prefix {N : ℕ} (I K : Input (Fin N)) (R D H : ℝ) (hD : 1 ≤ D)
    (h : AgreeThrough I K Finset.univ Finset.univ H) :
    observe H (causalExecution I R D hD).attempts =
      observe H (causalExecution K R D hD).attempts :=
  (causalExecution_run I R D hD).prefix (causalExecution_run K R D hD) h

end TraceConstruction
end RW1274
