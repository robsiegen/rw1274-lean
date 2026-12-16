import RW1274.Model

/-! Event-driven operational semantics. The set U consists of jobs that have
not completed, including jobs not yet released. The clock t is the end of
the preceding attempt, or zero initially. Ties use the least job label. -/

noncomputable section
namespace RW1274
namespace TraceConstruction

variable {J : Type*} [LinearOrder J]

/-- An eligible interrupting arrival, excluding both endpoints of a full
attempt and the cutoff itself. -/
def Eligible (I : Input J) (R D : ℝ) (a : Attempt J) (j : J) : Prop :=
  a.start < I.release j ∧ I.release j < a.start + 1 ∧
  I.release j < q R a.start ∧ D * I.weight a.job < I.weight j

/-- A single event-driven step. The two endpoint conditions characterize
the first eligible arrival, or the unit completion if none exists. -/
structure Step (I : Input J) (R D : ℝ) (U : Finset J) (t : ℝ)
    (a : Attempt J) : Prop where
  job_mem : a.job ∈ U
  clock : t ≤ a.start
  released : I.release a.job ≤ a.start
  earliest : ∀ j ∈ U, a.start ≤ max t (I.release j)
  heaviest : ∀ j ∈ U, I.release j ≤ a.start → I.weight j ≤ I.weight a.job
  tie : ∀ j ∈ U, I.release j ≤ a.start → I.weight j = I.weight a.job → a.job ≤ j
  duration : a.start < a.finish ∧ a.finish ≤ a.start + 1
  short : a.finish < a.start + 1 →
    ∃ j ∈ U, Eligible I R D a j ∧ I.release j = a.finish
  first : ∀ j ∈ U, Eligible I R D a j → a.finish ≤ I.release j

/-- Every nonempty unfinished set admits a step. No assumptions on the
cutoff map are needed, since the candidate arrivals are filtered explicitly. -/
theorem step_exists (I : Input J) (R D : ℝ) (U : Finset J) (t : ℝ)
    (hU : U.Nonempty) : ∃ a : Attempt J, Step I R D U t a := by
  classical
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image U (fun j => max t (I.release j)) hU
  let s := max t (I.release k)
  let P := U.filter (fun j => I.release j ≤ s)
  have hkP : k ∈ P := Finset.mem_filter.mpr ⟨hk, le_max_right _ _⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P I.weight ⟨k, hkP⟩
  let H := P.filter (fun j => I.weight j = I.weight m)
  have hmH : m ∈ H := Finset.mem_filter.mpr ⟨hm, rfl⟩
  obtain ⟨i, hi, htie⟩ := Finset.exists_min_image H (fun j => j) ⟨m, hmH⟩
  have hiP := (Finset.mem_filter.mp hi).1
  have hiw := (Finset.mem_filter.mp hi).2
  let a : Attempt J := ⟨i, s, s + 1⟩
  let A := U.filter (Eligible I R D a)
  have make (e : ℝ) (hd : s < e ∧ e ≤ s + 1)
      (hs : e < s + 1 → ∃ j ∈ U, Eligible I R D a j ∧ I.release j = e)
      (hf : ∀ j ∈ U, Eligible I R D a j → e ≤ I.release j) :
      Step I R D U t ⟨i, s, e⟩ := by
    refine ⟨(Finset.mem_filter.mp hiP).1, le_max_left _ _,
      (Finset.mem_filter.mp hiP).2, hmin, ?_, ?_, hd, ?_, ?_⟩
    · intro j hj hr
      rw [hiw]
      exact hmax j (Finset.mem_filter.mpr ⟨hj, hr⟩)
    · intro j hj hr hw
      apply htie j
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj, hr⟩, hw.trans hiw⟩
    · exact hs
    · exact hf
  by_cases hA : A.Nonempty
  · obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image A I.release hA
    have hjU := (Finset.mem_filter.mp hj).1
    have hjE := (Finset.mem_filter.mp hj).2
    refine ⟨⟨i, s, I.release j⟩, make _ ⟨hjE.1, hjE.2.1.le⟩ ?_ ?_⟩
    · intro _
      exact ⟨j, hjU, hjE, rfl⟩
    · intro l hl he
      exact hjmin l (Finset.mem_filter.mpr ⟨hl, he⟩)
  · refine ⟨a, make _ ⟨by linarith, le_rfl⟩ ?_ ?_⟩
    · intro h
      exact (lt_irrefl _ h).elim
    · intro j hj he
      exact (hA ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩).elim

/-- An idle gap contains no released unfinished job. -/
theorem Step.no_pending_before {I : Input J} {R D : ℝ} {U : Finset J}
    {t : ℝ} {a : Attempt J} (h : Step I R D U t a)
    {j : J} (hj : j ∈ U) {x : ℝ} (ht : t ≤ x)
    (hr : I.release j ≤ x) : a.start ≤ x :=
  (h.earliest j hj).trans (max_le ht hr)

theorem Step.start_reason {I : Input J} {R D : ℝ} {U : Finset J}
    {t : ℝ} {a : Attempt J} (h : Step I R D U t a) :
    a.start = t ∨ I.release a.job = a.start := by
  have hm := h.earliest a.job h.job_mem
  rcases le_total t (I.release a.job) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_antisymm h.released hm)
  · rw [max_eq_left hle] at hm
    exact Or.inl (le_antisymm hm h.clock)

theorem Step.no_missed {I : Input J} {R D : ℝ} {U : Finset J}
    {t : ℝ} {a : Attempt J} (h : Step I R D U t a)
    {j : J} (hj : j ∈ U) (hs : a.start < I.release j)
    (he : I.release j < a.finish) (hq : I.release j < q R a.start) :
    I.weight j ≤ D * I.weight a.job := by
  by_contra hn
  have hfirst := h.first j hj ⟨hs, he.trans_le h.duration.2, hq, lt_of_not_ge hn⟩
  exact (not_lt_of_ge hfirst) he

/-- The state change removes a job exactly when its attempt is successful. -/
def remaining (U : Finset J) (a : Attempt J) : Finset J := by
  classical
  exact if a.Complete then U.erase a.job else U

@[simp] theorem mem_remaining {U : Finset J} {a : Attempt J} {j : J} :
    j ∈ remaining U a ↔ j ∈ U ∧ (a.Complete → j ≠ a.job) := by
  classical
  by_cases hc : a.Complete <;> simp [remaining, hc, and_comm]

theorem remaining_subset (U : Finset J) (a : Attempt J) : remaining U a ⊆ U :=
  fun _ hj => (mem_remaining.mp hj).1

/-- The distinct release times of still-unfinished jobs strictly after t.
A simultaneous batch contributes only one time. -/
def futureTimes (I : Input J) (U : Finset J) (t : ℝ) : Finset ℝ := by
  classical
  exact (U.image I.release).filter (fun u => t < u)

omit [LinearOrder J] in
theorem mem_futureTimes {I : Input J} {U : Finset J} {t u : ℝ} :
    u ∈ futureTimes I U t ↔ (∃ j ∈ U, I.release j = u) ∧ t < u := by
  classical
  simp [futureTimes, Finset.mem_image]

/-- Count successful completions still needed, plus distinct future arrival
 times. Each interruption consumes its own time once, irrespective of how
 many jobs arrive simultaneously. -/
def budget (I : Input J) (U : Finset J) (t : ℝ) : ℕ :=
  U.card + (futureTimes I U t).card

theorem Step.budget_decreases {I : Input J} {R D : ℝ} {U : Finset J}
    {t : ℝ} {a : Attempt J} (h : Step I R D U t a) :
    budget I (remaining U a) a.finish < budget I U t := by
  classical
  have ht := h.clock.trans_lt h.duration.1
  have hsub : futureTimes I (remaining U a) a.finish ⊆ futureTimes I U t := by
    intro u hu
    obtain ⟨⟨j, hj, hjr⟩, hr⟩ := mem_futureTimes.mp hu
    exact mem_futureTimes.mpr ⟨⟨j, remaining_subset U a hj, hjr⟩, ht.trans hr⟩
  have hcard := Finset.card_le_card hsub
  by_cases hc : a.Complete
  · have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a.job, h.job_mem⟩
    have he : (remaining U a).card = U.card - 1 := by
      simp [remaining, hc, Finset.card_erase_of_mem h.job_mem]
    unfold budget
    omega
  · have hshort : a.finish < a.start + 1 := lt_of_le_of_ne h.duration.2 hc
    obtain ⟨j, hj, _, he⟩ := h.short hshort
    have htime : a.finish ∈ futureTimes I U t :=
      mem_futureTimes.mpr ⟨⟨j, hj, he⟩, ht⟩
    have hsub' : futureTimes I (remaining U a) a.finish ⊆
        (futureTimes I U t).erase a.finish := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨(ne_of_gt (mem_futureTimes.mp hu).2), hsub hu⟩
    have hh := Finset.card_le_card hsub'
    rw [Finset.card_erase_of_mem htime] at hh
    have hp : 0 < (futureTimes I U t).card := Finset.card_pos.mpr ⟨_, htime⟩
    unfold budget
    simp only [remaining, hc, ite_false] at *
    omega

/-- A finished run is a finite sequence of event steps with no jobs left.
This is an inductive relation, not an assumption of existence. -/
inductive Run (I : Input J) (R D : ℝ) : Finset J → ℝ → List (Attempt J) → Prop
  | done (t : ℝ) : Run I R D ∅ t []
  | cons {U : Finset J} {t : ℝ} {a : Attempt J} {xs : List (Attempt J)} :
      Step I R D U t a → Run I R D (remaining U a) a.finish xs →
      Run I R D U t (a :: xs)

/-- Construct the entire run by induction on the natural-valued budget. -/
theorem run_exists (I : Input J) (R D : ℝ) (U : Finset J) (t : ℝ) :
    ∃ xs, Run I R D U t xs ∧ xs.length ≤ budget I U t := by
  classical
  have aux (k : ℕ) : ∀ (U : Finset J) (t : ℝ), budget I U t ≤ k →
      ∃ xs, Run I R D U t xs ∧ xs.length ≤ budget I U t := by
    induction k with
    | zero =>
      intro U t hb
      have he : U = ∅ := by
        have hc : U.card = 0 := by unfold budget at hb; omega
        exact Finset.card_eq_zero.mp hc
      subst U
      exact ⟨[], Run.done t, by simp⟩
    | succ k ih =>
      intro U t hb
      by_cases he : U = ∅
      · subst U
        exact ⟨[], Run.done t, by simp⟩
      · obtain ⟨a, ha⟩ := step_exists I R D U t (Finset.nonempty_iff_ne_empty.mpr he)
        have hd := ha.budget_decreases
        obtain ⟨xs, hx, hl⟩ := ih (remaining U a) a.finish (by omega)
        exact ⟨a :: xs, Run.cons ha hx, by simp only [List.length_cons]; omega⟩
  exact aux (budget I U t) U t le_rfl

omit [LinearOrder J] in
theorem budget_le_two_card (I : Input J) (U : Finset J) (t : ℝ) :
    budget I U t ≤ 2 * U.card := by
  classical
  have h : (futureTimes I U t).card ≤ (U.image I.release).card := by
    unfold futureTimes
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hi : (U.image I.release).card ≤ U.card := Finset.card_image_le
  unfold budget
  omega

end TraceConstruction
end RW1274
