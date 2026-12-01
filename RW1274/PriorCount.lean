import RW1274.HeadEpisode
import RW1274.JoinedClassification

/-! # At most two completions before the critical block

The parameter bound T < 3 and the earlier result s_1 < T imply that
at most two jobs completed before s_1. Consequently, in the heavy prior
case, once a second completion g is found before p, no third completion
needs to be considered. The proof uses only unit processing and nonoverlap.
-/

noncomputable section

namespace RW1274

variable {J : Type*} [Fintype J] {I : Input J} {R D : ℝ} {E : Execution I R D}

/-- Before time s < 3, disjoint final unit attempts allow at most two
completed jobs, regardless of abandoned processing. -/
theorem Execution.completed_before_card {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < 3) :
    (Finset.univ.filter (fun j => E.finish j < s)).card ≤ 2 := by
  classical
  let F := Finset.univ.filter (fun j => E.finish j < s)
  have hh := E.finalSchedule.capacity F (r := 0) (d := s) hs0
    (fun j _ => I.release_nonneg j) (fun j hj => (Finset.mem_filter.mp hj).2.le)
  have hc : (F.card : ℝ) < 3 := by linarith
  have hn : F.card < 3 := by exact_mod_cast hc
  change F.card ≤ 2
  omega

/-- If two distinct jobs already complete before s < 3, every completion
before s is one of those two. This makes the heavy-prior case exhaustive. -/
theorem Execution.only_two_completions {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < 3)
    {x y : J} (hx : E.finish x < s) (hy : E.finish y < s) (hxy : x ≠ y) :
    ∀ j, E.finish j < s → j = x ∨ j = y := by
  classical
  let F := Finset.univ.filter (fun j => E.finish j < s)
  have hcard : F.card ≤ 2 := E.completed_before_card hs0 hs3
  have hsub : {x, y} ⊆ F := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hj with rfl | rfl
    · exact hx
    · exact hy
  have hpair : ({x, y} : Finset J).card = 2 := by simp [hxy]
  have heq : ({x, y} : Finset J) = F := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro j hj
  have hm : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  rw [← heq] at hm
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

end RW1274
