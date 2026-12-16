import RW1274

open RW1274 RW1274.TraceConstruction

#print axioms RW1274.TraceConstruction.Run.prefix_labels
#print axioms RW1274.TraceConstruction.causalExecution_prefix

noncomputable section

-- One job at time zero. With two jobs, a heavier job arrives at time 1/2.
private def sample (N : ℕ) : Input (Fin N) where
  release j := (j.val : ℝ) / 2
  weight j := (j.val : ℝ) + 1
  release_nonneg _ := by positivity
  weight_pos _ := by positivity

-- The second job is still hidden. A start exactly at time zero is visible.
example (p : Parameters) :
    observeLabels 0 (rwExecution p (sample 1)).attempts =
    observeLabels 0 (rwExecution p (sample 2)).attempts := by
  apply rwExecution_prefix
  apply Set.ext
  intro x
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨0, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have h : j.val = 0 := by
      by_contra hn
      have hp : (0 : ℝ) < (sample 2).release j := by
        change (0 : ℝ) < (j.val : ℝ) / 2
        have hpos : 0 < j.val := Nat.pos_of_ne_zero hn
        positivity
      exact (not_lt_of_ge hj) hp
    have hj0 : j = 0 := Fin.ext h
    subst j
    exact ⟨0, hj, rfl⟩

-- At the second arrival the histories have become different.
example : arrivalsThrough (1 / 2) (sample 1) ≠ arrivalsThrough (1 / 2) (sample 2) := by
  intro he
  have hx : (1, (1 : ℝ) / 2, (2 : ℝ)) ∈ arrivalsThrough (1 / 2) (sample 1) := by
    rw [he]
    refine ⟨1, ?_, ?_⟩ <;> norm_num [sample]
  obtain ⟨j, _, hj⟩ := hx
  have h := (Prod.mk.inj hj).1
  omega

-- Even an empty input agrees with any input whose first job is still in the future.
example (p : Parameters) {M : ℕ} (I : Input (Fin 0)) (K : Input (Fin M))
    (H : ℝ) (hlate : ∀ j, H < K.release j) :
    observeLabels H (rwExecution p I).attempts =
    observeLabels H (rwExecution p K).attempts := by
  apply rwExecution_prefix
  apply Set.ext
  intro x
  constructor
  · rintro ⟨j, _⟩
    exact Fin.elim0 j
  · rintro ⟨j, hj, _⟩
    exact (not_lt_of_ge hj (hlate j)).elim

end
