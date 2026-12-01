import RW1274.Model

/-! # Offline capacity and weighted completion lower bounds

All bounds apply to any feasible offline schedule O with cost at most V.
`capacity` is the underlying counting argument. The following lemmas turn
the last selected job's completion into a weighted lower bound. They never
assume that O is optimal or that its job order agrees with the online order.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J}

/-- Unit final attempts of `S`, all released at or after `r` and finished by
`d`, occupy at least `S.card` units of the interval `[r,d]`. -/
theorem OfflineSchedule.capacity (O : OfflineSchedule I) (S : Finset J)
    {r d : ℝ} (hrd : r ≤ d)
    (hr : ∀ j ∈ S, r ≤ I.release j)
    (hd : ∀ j ∈ S, O.finish j ≤ d) : r + S.card ≤ d := by
  classical
  induction S using Finset.strongInductionOn generalizing d
  rename_i S ih
  by_cases hs : S.Nonempty
  -- Remove the last-finishing selected job. Every other selected job
  -- must finish by the start of its final unit interval.
  · obtain ⟨j, hj, hmax⟩ := S.exists_max_image O.finish hs
    have hsub : S.erase j ⊂ S := Finset.erase_ssubset hj
    have hrd' : r ≤ O.finish j - 1 := by
      have := O.released j
      have := hr j hj
      linarith
    have hrt : ∀ i ∈ S.erase j, r ≤ I.release i := by
      intro i hi
      exact hr i (Finset.mem_of_mem_erase hi)
    have hdt : ∀ i ∈ S.erase j, O.finish i ≤ O.finish j - 1 := by
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hmi := hmax i (Finset.mem_of_mem_erase hi)
      rcases O.separated i j hij with h | h
      · linarith
      · linarith
    have hp := ih (S.erase j) hsub hrd' hrt hdt
    have hc : ((S.erase j).card : ℝ) + 1 = S.card := by
      exact_mod_cast Finset.card_erase_add_one hj
    have := hd j hj
    linarith
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [he] using hrd

/-- The last job of a nonempty selected set has completion at least
`r + S.card`, independently of the order chosen offline. -/
theorem OfflineSchedule.exists_late_job (O : OfflineSchedule I) (S : Finset J)
    (hs : S.Nonempty) {r : ℝ} (hr : ∀ j ∈ S, r ≤ I.release j) :
    ∃ j ∈ S, (∀ i ∈ S, O.finish i ≤ O.finish j) ∧ r + S.card ≤ O.finish j := by
  classical
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image O.finish hs
  have hrd : r ≤ O.finish j := by
    have := hr j hj
    have := O.released j
    linarith
  exact ⟨j, hj, hmax, O.capacity S hrd hr hmax⟩

/-- If all selected jobs arrive at or after r and have weight at least w,
their last completion proves `w * (r + card S) <= B`. -/
theorem OfflineSchedule.weighted_lower_bound (O : OfflineSchedule I)
    {B r w : ℝ} (hB : O.CostAtMost B) (S : Finset J) (hs : S.Nonempty)
    (hw : 0 ≤ w) (hr : ∀ j ∈ S, r ≤ I.release j)
    (hweight : ∀ j ∈ S, w ≤ I.weight j) : w * (r + S.card) ≤ B := by
  obtain ⟨j, hj, _, hlate⟩ := O.exists_late_job S hs hr
  calc
    w * (r + S.card) ≤ w * O.finish j := mul_le_mul_of_nonneg_left hlate hw
    _ ≤ I.weight j * O.finish j :=
      mul_le_mul_of_nonneg_right (hweight j hj) (O.finish_pos j).le
    _ ≤ B := hB j

/-- Only the last selected job needs to meet the weight threshold. This is
the form used when the normalized critical job is not last offline. -/
theorem OfflineSchedule.last_weight_lower_bound (O : OfflineSchedule I)
    {B r w : ℝ} (hB : O.CostAtMost B) (S : Finset J) (hs : S.Nonempty)
    (hw : 0 ≤ w) (hr : ∀ j ∈ S, r ≤ I.release j)
    (hlast : ∀ j ∈ S, (∀ i ∈ S, O.finish i ≤ O.finish j) → w ≤ I.weight j) :
    w * (r + S.card) ≤ B := by
  obtain ⟨j, hj, hmax, hlate⟩ := O.exists_late_job S hs hr
  calc
    w * (r + S.card) ≤ w * O.finish j := mul_le_mul_of_nonneg_left hlate hw
    _ ≤ I.weight j * O.finish j :=
      mul_le_mul_of_nonneg_right (hlast j hj hmax) (O.finish_pos j).le
    _ ≤ B := hB j

/-- If every selected job finishes by z, use their occupied processing
time and a weight lower bound for z. Job z need not belong to S. -/
theorem OfflineSchedule.before_job_lower_bound (O : OfflineSchedule I)
    {B r w : ℝ} (hB : O.CostAtMost B) (S : Finset J) (z : J)
    (hw : 0 ≤ w) (hwz : w ≤ I.weight z)
    (hrd : r ≤ O.finish z) (hr : ∀ j ∈ S, r ≤ I.release j)
    (hbefore : ∀ j ∈ S, O.finish j ≤ O.finish z) : w * (r + S.card) ≤ B := by
  have hp := O.capacity S hrd hr hbefore
  calc
    w * (r + S.card) ≤ w * O.finish z := mul_le_mul_of_nonneg_left hp hw
    _ ≤ I.weight z * O.finish z :=
      mul_le_mul_of_nonneg_right hwz (O.finish_pos z).le
    _ ≤ B := hB z

end RW1274
