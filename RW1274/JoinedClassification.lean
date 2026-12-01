import RW1274.JoinedEpisodes
import RW1274.PriorAssembly

/-! # The offline-order split for a one-completion history

This is the one-completion part of Property 8, Case 3, with |H| = k+1.
If fewer than k arrivals interrupt, return `heavySpare`. Otherwise all
jobs but z are interruptors with weight above Delta. If z is not last
offline, return `heavyFull`; if it is last, truncate at the first
interruption and recover `heavySpare` with a later release-time bound.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} (p : Parameters) {E : Execution I p.R p.D}

/-- Turn a one-completion history on k+1 heavy jobs into the numerical
`heavySpare` or `heavyFull` case. The full-count branch explicitly
distinguishes whether the unit-weight job z is last offline. -/
theorem JoinedEpisodes.classify (P : JoinedEpisodes E) (H : Finset J) {k : ℕ}
    (hcard : H.card = k+1) (hA : P.before.seen ⊆ H) (hB : P.after.seen ⊆ H)
    (hw : ∀ j ∈ H, 1 ≤ I.weight j)
    (hr : ∀ j ∈ H, P.before.start ≤ I.release j)
    (hrootr : I.release P.before.first.job = P.before.start)
    {z : J} (hz : z ∈ H) (hwz : I.weight z = 1)
    (hm : P.middle.job ∈ H) (hmz : P.middle.job ≠ z)
    (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V)
    (hT : P.after.start ≤ T p.R) : EarlierCompletionCase p P.after.stop V k := by
  classical
  have hr0 : 0 ≤ P.before.start := by rw [← hrootr]; exact I.release_nonneg _
  have hrT : P.before.start ≤ T p.R := by linarith [P.bridge, P.before.start_le_stop]
  have hcount : P.interruptors.card ≤ k := by
    have hh := P.count_bound H hA hB
    rw [hcard] at hh
    omega
  have htime := P.stop_bound p.R_gt_one hT
  have hVbasic : P.before.start+k+1 ≤ V := by
    have hh := O.weighted_lower_bound hV H ⟨z, hz⟩ (by norm_num : (0 : ℝ) ≤ 1) hr hw
    rw [one_mul, hcard, Nat.cast_add, Nat.cast_one] at hh
    linarith
  -- Fewer than k interruptors leaves the ordinary k-1-step bound plus 1/R.
  by_cases hsmall : P.interruptors.card < k
  · apply EarlierCompletionCase.heavySpare P.before.start hr0 ?_ hVbasic
    have hh := n_count_mono p.R_gt_one hrT (show P.interruptors.card ≤ k-1 by omega)
    linarith
  · have heq : P.interruptors.card = k := by omega
    have hfull := P.full_classification H hA hB (by omega)
    have hwu : ∀ j ∈ P.interruptors, p.D < I.weight j :=
      fun j hj => P.interruptor_heavy p.D_pos.le (fun i hi => hw i (hA hi))
        (fun i hi => hw i (hB hi)) hj
    -- A full count makes every nonroot job heavier than Delta, so z is first.
    have hroot : z = P.before.first.job := by
      rw [hfull] at hz
      rcases Finset.mem_insert.mp hz with h | h
      · exact h
      · have hh := hwu z h
        rw [hwz] at hh
        linarith [p.D_gt_one]
    have hnonroot {j : J} (hj : j ∈ H) (hne : j ≠ z) : j ∈ P.interruptors := by
      rw [hfull] at hj
      rcases Finset.mem_insert.mp hj with h | h
      · exact False.elim (hne (h.trans hroot.symm))
      · exact h
    obtain ⟨last, hl, hlast, hlate⟩ := O.exists_late_job H ⟨z, hz⟩ hr
    -- A different last offline job yields the stronger Delta-weighted bound.
    by_cases hlz : last ≠ z
    · apply EarlierCompletionCase.heavyFull P.before.start hr0 (by simpa [heq] using htime)
      calc
        p.D*(P.before.start+k+1) ≤ p.D*O.finish last := by
          apply mul_le_mul_of_nonneg_left _ p.D_pos.le
          rw [hcard, Nat.cast_add, Nat.cast_one] at hlate
          linarith
        _ ≤ I.weight last*O.finish last :=
          mul_le_mul_of_nonneg_right (hwu last (hnonroot hl hlz)).le (O.finish_pos last).le
        _ ≤ V := hV last
    · have hlzeq : last = z := not_ne_iff.mp hlz
      have hzlast : ∀ i ∈ H, O.finish i ≤ O.finish z := by simpa [hlzeq] using hlast
      -- If z is last offline, let u be the first release among the other jobs.
      let F := H.erase z
      have hF : F.Nonempty := ⟨P.middle.job, Finset.mem_erase.mpr ⟨hmz, hm⟩⟩
      have hFcard : F.card = k := by
        have hh := Finset.card_erase_add_one hz
        change F.card+1 = H.card at hh
        omega
      obtain ⟨j, hj, hmin⟩ := F.exists_min_image I.release hF
      let u := I.release j
      have hu0 : 0 ≤ u := I.release_nonneg j
      have hjH : j ∈ H := Finset.mem_of_mem_erase hj
      have hjz : j ≠ z := (Finset.mem_erase.mp hj).1
      have hju : j ∈ P.interruptors := hnonroot hjH hjz
      have hru : P.before.start < u := P.interruptor_release hju
      have huend : u ≤ P.before.stop := by
        have hh := hmin P.middle.job (Finset.mem_erase.mpr ⟨hmz, hm⟩)
        have hmrel := E.released P.middle P.middle_mem
        linarith [P.middle_start]
      have hjA : j ∈ P.before.seen := by
        rcases Finset.mem_union.mp hju with h | h
        · exact (P.before.mem_interruptors.mp h).2
        · have hh := P.after.interruptor_release h
          linarith [P.bridge]
      obtain ⟨a, ha, hat, has, haj⟩ := P.before.mem_seen.mp hjA
      have hasu : a.start = u := by
        have hh := P.before.time_of_start ha hat has
        rw [haj] at hh
        have htu : P.before.nodeTime j = u := max_eq_right hru.le
        linarith
      have hafu : P.before.stop < E.finish a.job := P.before.no_completion a.job (by
        have hh := E.no_work_after_finish a ha
        linarith)
      -- Truncate the first episode at u. The old root z and the new first
      -- job are both excluded from the new interruptor count.
      let A₂ : WaitingEpisode E := {
        start := u
        stop := P.before.stop
        start_le_stop := huend
        first := a
        first_mem := ha
        first_start := hasu
        first_unfinished := hafu
        no_completion := fun i hi => P.before.no_completion i (hru.trans hi)
      }
      have hA₂ : A₂.seen ⊆ H := by
        intro i hi
        obtain ⟨b, hb, hbt, hbs, hbi⟩ := A₂.mem_seen.mp hi
        exact hA (P.before.mem_seen.mpr ⟨b, hb, hru.le.trans hbt, hbs, hbi⟩)
      let Q : JoinedEpisodes E := {
        before := A₂
        after := P.after
        bridge := P.bridge
        after_nontrivial := P.after_nontrivial
        middle := P.middle
        middle_mem := P.middle_mem
        middle_start := P.middle_start
        last := P.last
        last_mem := P.last_mem
        last_start := P.last_start
      }
      have hzrel : I.release z = P.before.start := by rw [hroot]; exact hrootr
      have hqcount : Q.interruptors.card ≤ k-1 := by
        have hh := Q.two_excluded_count H hA₂ hB hz
          (show z ≠ A₂.first.job by dsimp [A₂]; rw [haj]; exact Ne.symm hjz)
          (show I.release z ≤ A₂.start by rw [hzrel]; exact hru.le)
        rw [hcard] at hh
        omega
      have hqt := Q.stop_bound p.R_gt_one hT
      have huT : u ≤ T p.R := by linarith [P.bridge]
      have hsb : P.after.stop ≤ n p.R (k-1) u+1/p.R := by
        have hn := n_count_mono p.R_gt_one huT hqcount
        change P.after.stop ≤ n p.R Q.interruptors.card u+1/p.R at hqt
        linarith
      -- Offline processes the k other jobs released after u and then z: V >= u+k+1.
      have hVlast : u+k+1 ≤ V := by
        obtain ⟨l, hlF, _, hlateF⟩ := O.exists_late_job F hF hmin
        have hsep := O.separated l z (Finset.mem_erase.mp hlF).1
        have hbefore := hzlast l (Finset.mem_of_mem_erase hlF)
        have hgap : O.finish l+1 ≤ O.finish z := by
          rcases hsep with h | h
          · exact h
          · linarith
        have hzV := hV z
        rw [hwz, one_mul] at hzV
        rw [hFcard] at hlateF
        linarith
      exact EarlierCompletionCase.heavySpare u hu0 hsb hVlast

end RW1274
