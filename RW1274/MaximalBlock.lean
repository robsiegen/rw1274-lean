import RW1274.Block

/-! # Existence of a maximal critical block for every finite execution

Begin with the final unit attempt of z and extend left whenever another
job completes at the block's start. Injectivity bounds the number of jobs,
so a longest block exists. This establishes the block used in `Assembly.lean`;
maximality is proved, rather than assumed for all executions.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}
variable {E : Execution I R D} {z : J}

/-- Begin the block with the final unit attempt of z alone. -/
def Block.singleton (E : Execution I R D) (z : J) : Block E z where
  size := 1
  size_pos := by norm_num
  start := E.finish z-1
  start_nonneg := by
    have h := E.finalSchedule.released z
    change I.release z+1 ≤ E.finish z at h
    linarith [I.release_nonneg z]
  job := fun _ => z
  injective := fun _ _ _ => Subsingleton.elim _ _
  timing := by
    intro i
    simp
  last_finish := by simp

/-- Prepend a completed job that ends exactly at the current block start. -/
def Block.extend (B : Block E z) (j : J) (hj : E.finish j = B.start) : Block E z := by
  let f : Fin (B.size+1) → J := Fin.cases j B.job
  have ht : ∀ i : Fin (B.size+1), E.finish (f i) = B.start-1+(i : ℕ)+1 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [f, hj]
    · simp only [f, Fin.cases_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [B.timing]
      ring
  have hf : Function.Injective f := by
    intro i k hik
    have hh := congrArg E.finish hik
    rw [ht, ht] at hh
    apply Fin.ext
    have : ((i : ℕ) : ℝ) = (k : ℕ) := by linarith
    exact_mod_cast this
  refine {
    size := B.size+1
    size_pos := by omega
    start := B.start-1
    start_nonneg := ?_
    job := f
    injective := hf
    timing := ht
    last_finish := ?_
  }
  · have h := E.finalSchedule.released j
    change I.release j+1 ≤ E.finish j at h
    rw [hj] at h
    linarith [I.release_nonneg j]
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith [B.last_finish]

theorem Block.size_le_card [Fintype J] (B : Block E z) : B.size ≤ Fintype.card J := by
  simpa using Fintype.card_le_of_injective B.job B.injective

/-- A longest block exists because its distinct jobs are bounded by the
finite input size. Any possible left extension would contradict that length. -/
theorem Execution.exists_maximal_block [Fintype J] (E : Execution I R D) (z : J) :
    ∃ B : Block E z, B.Maximal := by
  classical
  -- S contains the attainable block lengths, all bounded by the input size.
  let S := (Finset.range (Fintype.card J+1)).filter
    (fun k => ∃ B : Block E z, B.size = k)
  have hmem (B : Block E z) : B.size ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by have := B.size_le_card; omega), B, rfl⟩
  have hS : S.Nonempty := ⟨(Block.singleton E z).size, hmem _⟩
  -- Take a largest attainable length; a completion at its left boundary
  -- would let us extend it and contradict maximality.
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image id hS
  obtain ⟨B, hB⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨B, ?_⟩
  intro j hj
  have hh := hmax (B.extend j hj).size (hmem (B.extend j hj))
  change B.size+1 ≤ k at hh
  omega

/-- Choose a job attaining the maximum weighted completion time in a
nonempty finite input; used when removing normalization. -/
theorem Execution.exists_critical [Fintype J] [Nonempty J] (E : Execution I R D) :
    ∃ z, E.Critical z := by
  classical
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image
    (fun j => I.weight j * E.finish j) Finset.univ_nonempty
  exact ⟨z, fun j => hz j (Finset.mem_univ _)⟩

end RW1274
