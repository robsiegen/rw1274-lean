import RW1274.Offline
import RW1274.Arithmetic

/-!
# The three-heavy-jobs reduction in Property 1

This proves the offline ordering claim and cardinality bound for an
arbitrary heavy suffix `H`. Identifying this suffix and classifying its
possible online history are separate scheduling obligations.

The counterexample inequality forces V < 4. Moreover every job of weight
at least 1/R must finish offline by the last job of H; otherwise its own
weighted completion already rules out the counterexample. Capacity then
limits this entire collection to three jobs, including jobs outside H.
-/

noncomputable section

namespace RW1274

/-- Under the displayed counterexample inequality, every job of weight
at least 1/R finishes offline by the last H-job, before time 4. Therefore
there are at most three such jobs in the entire input. -/
theorem three_heavy_jobs {J : Type*} [Fintype J] {I : Input J} (p : Parameters)
    (O : OfflineSchedule I) {V t : ℝ} (hV : O.CostAtMost V)
    (H : Finset J) (hH : H.Nonempty)
    (hr : ∀ j ∈ H, t ≤ I.release j) (hw : ∀ j ∈ H, 1 ≤ I.weight j)
    (hbad : p.R*V < t+H.card+1) :
    ∃ last ∈ H, (∀ j, 1/p.R ≤ I.weight j → O.finish j ≤ O.finish last) ∧
      O.finish last < 4 ∧
      (Finset.univ.filter (fun j => 1/p.R ≤ I.weight j)).card ≤ 3 := by
  classical
  have hvlow := O.weighted_lower_bound hV H hH (show (0 : ℝ) ≤ 1 by norm_num) hr hw
  rw [one_mul] at hvlow
  -- V >= t+|H| and R*V < t+|H|+1 imply (R-1)*V < 1.
  have hV4 : V < 4 := by
    have hR := p.R_lower
    norm_num [Rlo] at hR
    nlinarith
  obtain ⟨last, hlast, hmax, hlate⟩ := O.exists_late_job H hH hr
  have hlastV : O.finish last ≤ V := by
    have hh := mul_le_mul_of_nonneg_right (hw last hlast) (O.finish_pos last).le
    simp only [one_mul] at hh
    exact hh.trans (hV last)
  -- A job of weight at least 1/R finishing after the last H-job would
  -- add one unit to its completion time and contradict the counterexample.
  have hall : ∀ j, 1/p.R ≤ I.weight j → O.finish j ≤ O.finish last := by
    intro j hwj
    by_contra hn
    have hfj : O.finish last < O.finish j := lt_of_not_ge hn
    have hne : last ≠ j := by intro he; subst j; exact lt_irrefl _ hfj
    have hsep := O.separated last j hne
    have hgap : O.finish last+1 ≤ O.finish j := by
      rcases hsep with h | h
      · exact h
      · linarith
    have hwr := (div_le_iff₀ p.R_pos).mp hwj
    have hm := mul_le_mul_of_nonneg_right hwr (O.finish_pos j).le
    have hc := mul_le_mul_of_nonneg_right (hV j) p.R_pos.le
    nlinarith
  refine ⟨last, hlast, hall, hlastV.trans_lt hV4, ?_⟩
  -- All these heavy jobs finish before time 4; unit capacity permits at most three.
  let S := Finset.univ.filter (fun j => 1/p.R ≤ I.weight j)
  have hp := O.capacity S (r := 0) (d := O.finish last) (O.finish_pos last).le
    (fun j _ => I.release_nonneg j)
    (fun j hj => hall j (Finset.mem_filter.mp hj).2)
  have hcard : (S.card : ℝ) < 4 := by linarith
  have hnat : S.card < 4 := by exact_mod_cast hcard
  exact Nat.le_of_lt_succ hnat

end RW1274
