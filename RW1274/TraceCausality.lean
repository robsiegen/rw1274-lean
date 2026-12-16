import RW1274.TraceValidity

/-! Prefix consistency. Inputs may differ after the observation horizon;
even the finite sets of job labels may differ. The labels of already
released jobs are fixed, including for the deterministic tie-breaking rule. -/
noncomputable section
namespace RW1274
namespace TraceConstruction

variable {J : Type*}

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

variable [LinearOrder J]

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
            simp [observe, hstartB, hendB, hs, hj, he, hobs]
          · have hendB : ¬ b.finish ≤ H := by
              intro hbH
              exact hend ((hb.end_le ha h.symm hs.symm hj.symm hbH).trans hbH)
            simp [observe, hstartB, hend, hendB, hs, hj]
        · have hstartB : ¬ b.start ≤ H := by
            intro hbH
            obtain ⟨hs, _⟩ := hb.dispatch_agrees ha h.symm hbH
            exact hstart (hs ▸ hbH)
          simp [observe, hstart, hstartB]

/-! ### Comparing runs on different numbers of jobs

The numeric label of a job is persistent across inputs. Only the jobs
released by the horizon enter the hypothesis. In particular, the number
of jobs still to arrive need not be known. -/

/-- The labels, release times and weights revealed at or before `H`. -/
def arrivalsThrough {N : ℕ} (H : ℝ) (I : Input (Fin N)) : Set (ℕ × ℝ × ℝ) :=
  {x | ∃ j, I.release j ≤ H ∧ (j.val, I.release j, I.weight j) = x}

/-- Keep the entire observation, forgetting only the bound on each label. -/
def observeLabels {N : ℕ} (H : ℝ) (xs : List (Attempt (Fin N))) :
    List (ℕ × ℝ × Option ℝ) :=
  (observe H xs).map fun x => (x.1.val, x.2)

section
variable {N M : ℕ}

/- The common label type for Run.prefix is ℕ. The active set is always
the image of the original set, so values outside Fin N are never used. -/
private def natInput (I : Input (Fin N)) : Input ℕ where
  release i := if h : i < N then I.release ⟨i, h⟩ else 0
  weight i := if h : i < N then I.weight ⟨i, h⟩ else 1
  release_nonneg i := by
    split
    · exact I.release_nonneg _
    · exact le_rfl
  weight_pos i := by
    split
    · exact I.weight_pos _
    · exact zero_lt_one

private theorem nat_release (I : Input (Fin N)) (j : Fin N) :
    (natInput I).release j.val = I.release j := by simp [natInput, j.isLt]

private theorem nat_weight (I : Input (Fin N)) (j : Fin N) :
    (natInput I).weight j.val = I.weight j := by simp [natInput, j.isLt]

private def natAttempt (a : Attempt (Fin N)) : Attempt ℕ :=
  ⟨a.job.val, a.start, a.finish⟩

private theorem Step.natLabels {I : Input (Fin N)} {R D t : ℝ}
    {U : Finset (Fin N)} {a : Attempt (Fin N)} (h : Step I R D U t a) :
    Step (natInput I) R D (U.image Fin.val) t (natAttempt a) := by
  refine ⟨Finset.mem_image.mpr ⟨a.job, h.job_mem, rfl⟩, h.clock, ?_, ?_, ?_, ?_,
    h.duration, ?_, ?_⟩
  · simpa only [natAttempt, nat_release] using h.released
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa only [natAttempt, nat_release] using h.earliest j hj
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa only [natAttempt, nat_release, nat_weight] using h.heaviest j hj
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simp only [natAttempt, nat_release, nat_weight]
    exact h.tie j hj
  · intro hs
    obtain ⟨j, hj, he, hr⟩ := h.short hs
    refine ⟨j.val, Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    simpa only [Eligible, natAttempt, nat_release, nat_weight] using And.intro he hr
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa only [Eligible, natAttempt, nat_release, nat_weight] using h.first j hj

private theorem Run.natLabels {I : Input (Fin N)} {R D t : ℝ}
    {U : Finset (Fin N)} {xs : List (Attempt (Fin N))} (h : Run I R D U t xs) :
    Run (natInput I) R D (U.image Fin.val) t (xs.map natAttempt) := by
  classical
  induction h with
  | done t => simpa using (Run.done t : Run (natInput I) R D ∅ t [])
  | @cons U t a xs hs _ ih =>
    refine Run.cons hs.natLabels ?_
    have hr : (remaining U a).image Fin.val = remaining (U.image Fin.val) (natAttempt a) := by
      by_cases hc : a.Complete
      · simp only [remaining, natAttempt, Attempt.Complete] at hc ⊢
        simp [hc, Finset.image_erase Fin.val_injective]
      · simp only [remaining, natAttempt, Attempt.Complete] at hc ⊢
        simp [hc]
    rw [hr] at ih
    exact ih

private theorem observe_nat (H : ℝ) (xs : List (Attempt (Fin N))) :
    observe H (xs.map natAttempt) = observeLabels H xs := by
  unfold observeLabels
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hs : a.start ≤ H
    · by_cases hf : a.finish ≤ H <;> simp [observe, natAttempt, hs, hf, ih]
    · simp [observe, natAttempt, hs]

private theorem match_arrival {I : Input (Fin N)} {K : Input (Fin M)} {H : ℝ}
    (h : arrivalsThrough H I = arrivalsThrough H K) {i : ℕ}
    (hi : i ∈ (Finset.univ : Finset (Fin N)).image Fin.val)
    (hr : (natInput I).release i ≤ H) :
    (i ∈ (Finset.univ : Finset (Fin M)).image Fin.val ∧ (natInput K).release i ≤ H) ∧
    (natInput I).release i = (natInput K).release i ∧
    (natInput I).weight i = (natInput K).weight i := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  rw [nat_release] at hr
  have seen : (j.val, I.release j, I.weight j) ∈ arrivalsThrough H K := by
    rw [← h]
    exact ⟨j, hr, rfl⟩
  obtain ⟨k, hk, he⟩ := seen
  obtain ⟨hlabel, hdata⟩ := Prod.mk.inj he
  obtain ⟨ht, hw⟩ := Prod.mk.inj hdata
  refine ⟨⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hlabel⟩, ?_⟩, ?_, ?_⟩
  · rwa [← hlabel, nat_release]
  · rw [nat_release, ← hlabel, nat_release, ht]
  · rw [nat_weight, ← hlabel, nat_weight, hw]

/-- Prefix consistency for two runs with independently sized label types. -/
theorem Run.prefix_labels {I : Input (Fin N)} {K : Input (Fin M)} {R D H t : ℝ}
    {xs : List (Attempt (Fin N))} {ys : List (Attempt (Fin M))}
    (hI : Run I R D Finset.univ t xs) (hK : Run K R D Finset.univ t ys)
    (h : arrivalsThrough H I = arrivalsThrough H K) :
    observeLabels H xs = observeLabels H ys := by
  rw [← observe_nat, ← observe_nat]
  apply hI.natLabels.prefix hK.natLabels
  exact ⟨fun _ => ⟨fun hi => (match_arrival h hi.1 hi.2).1,
                    fun hi => (match_arrival h.symm hi.1 hi.2).1⟩,
         fun _ hi hr => (match_arrival h hi hr).2⟩

end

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

/-- Agreement of released jobs suffices even when the total job counts differ. -/
theorem causalExecution_prefix {N M : ℕ} (I : Input (Fin N)) (K : Input (Fin M))
    (R D H : ℝ) (hD : 1 ≤ D) (h : arrivalsThrough H I = arrivalsThrough H K) :
    observeLabels H (causalExecution I R D hD).attempts =
      observeLabels H (causalExecution K R D hD).attempts :=
  (causalExecution_run I R D hD).prefix_labels (causalExecution_run K R D hD) h

end TraceConstruction
end RW1274
