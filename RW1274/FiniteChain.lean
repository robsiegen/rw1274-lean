import RW1274.Basic

/-!
# A finite interruption-parent bound

Each non-root start has a strictly earlier parent and is before the parent's
cutoff. With `k` distinct jobs this gives at most `k-1` cutoff iterations.
The theorem proves the count; it does not assume a bound on chain length.

This lemma contains no job weights or machine model. Given a finite set
of times and an earlier parent for every time above t, remove a maximum
and induct on the remaining set. Each parent step costs one application
of q. `Episode.parent` and `WaitingEpisode.parent` establish the hypotheses
from the actual execution.
-/

noncomputable section

namespace RW1274

/-- A finite set with earlier cutoff-parents has no chain longer than
card(S)-1. The proof removes a largest time and inducts on the remaining
set; no ordering of job names or extra chain-length assumption is required. -/
theorem finite_parent_bound {J : Type*} {R t : ℝ} (hR : 1 < R) (ht : t ≤ T R)
    (S : Finset J) (f : J → ℝ) (hs : S.Nonempty)
    (hparent : ∀ j ∈ S, t < f j →
      ∃ i ∈ S, f i < f j ∧ f j < q R (f i)) :
    ∀ j ∈ S, f j ≤ n R (S.card-1) t := by
  classical
  have hRp : 0 < R := by linarith
  have hbase (m : ℕ) : t ≤ n R m t := n_count_mono hR ht (Nat.zero_le m)
  revert hs hparent
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro hs hparent
  -- Remove a largest time. It cannot be a strictly earlier parent of
  -- any remaining node, so the induction hypothesis still applies.
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image f hs
  by_cases he : (S.erase a).Nonempty
  · have hparent' : ∀ j ∈ S.erase a, t < f j →
        ∃ i ∈ S.erase a, f i < f j ∧ f j < q R (f i) := by
      intro j hj htj
      have hjS := Finset.mem_of_mem_erase hj
      obtain ⟨i, hi, hij, hq⟩ := hparent j hjS htj
      have hia : i ≠ a := by
        intro hh
        subst i
        have hm := hmax j hjS
        linarith
      exact ⟨i, Finset.mem_erase.mpr ⟨hia, hi⟩, hij, hq⟩
    have hI := ih (S.erase a) (Finset.erase_ssubset ha) he hparent'
    have hcard := Finset.card_erase_add_one ha
    have hcardpos : 0 < (S.erase a).card := Finset.card_pos.mpr he
    intro j hj
    by_cases hja : j = a
    · subst j
      by_cases hta : f a ≤ t
      · exact hta.trans (hbase _)
      · obtain ⟨i, hi, hia, hq⟩ := hparent a ha (lt_of_not_ge hta)
        have hne : i ≠ a := by intro hh; subst i; exact lt_irrefl _ hia
        have hb := hI i (Finset.mem_erase.mpr ⟨hne, hi⟩)
        have hqb := q_mono hRp hb
        have hc : (S.erase a).card-1+1 = S.card-1 := by omega
        have hn : q R (n R ((S.erase a).card-1) t) = n R (S.card-1) t := by
          rw [← n_succ, hc]
        rw [hn] at hqb
        exact hq.le.trans hqb
    · have hb := hI j (Finset.mem_erase.mpr ⟨hja, hj⟩)
      have hc : (S.erase a).card-1 ≤ S.card-1 := by omega
      exact hb.trans (n_count_mono hR ht hc)
  · intro j hj
    by_cases htj : f j ≤ t
    · exact htj.trans (hbase _)
    · obtain ⟨i, hi, hij, hq⟩ := hparent j hj (lt_of_not_ge htj)
      have hja : j = a := by
        by_contra hne
        exact he ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩
      have hia : i ≠ a := by intro hh; rw [hh, hja] at hij; exact lt_irrefl _ hij
      exact False.elim (he ⟨i, Finset.mem_erase.mpr ⟨hia, hi⟩⟩)

end RW1274
