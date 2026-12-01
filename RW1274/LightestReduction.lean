import RW1274.LightestSetup
import RW1274.FinalReduction

/-! # The critical job is lightest in its block

After the three-heavy-job reduction, the proof traces back only the
immediate predecessors of the last lighter job. This implements the
manuscript's three heavy-interval forms without assuming exhaustiveness.

In `LightSuffix.impossible`, x is job 0, t is its final start, and H is
the heavy tail of size k. These are local names: k here counts the tail,
not the whole maximal block used in Property 8. The job g completed just
before x. If g is heavy, the three-heavy-job bound leaves k = 1; tracing
the predecessor of g then exhausts the remaining possibilities.
`lightest_reduction` simply extracts such a suffix and applies the contradiction.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace RW1274

variable {J : Type*} [Fintype J] {I : Input J} (p : Parameters)
  {E : Execution I p.R p.D} {z : J}

/-- Property 1's substantive proof: rule out a last lighter job by
examining its actual predecessors. The heavy-count argument limits
the remaining histories; each is contradicted by an offline capacity bound. -/
theorem LightSuffix.impossible (L : LightSuffix E z) (O : OfflineSchedule I)
    {V : ℝ} (hV : O.CostAtMost V) (hbad : p.R*V < E.finish z) : False := by
  classical
  -- Notation for this local argument: x is job 0, t its final start,
  -- H the heavy tail, and k = |H|. S here also includes x.
  let a := L.zeroAttempt
  let x := a.job
  let t := a.start
  let H := L.tail.jobs
  let k := L.tail.size
  let S := insert x H
  have ha := L.zero_mem
  have hax : a.job = x := rfl
  have hat : a.start = t := rfl
  have haf : a.finish = t+1 := L.zero_complete
  have hfx : E.finish x = t+1 := L.zero_finish.trans haf
  have ht0 : 0 ≤ t := (I.release_nonneg _).trans (E.released _ ha)
  have hkpos : 1 ≤ k := L.tail.size_pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hCt : E.finish z = t+k+1 := L.critical_time
  have hbad' : p.R*V < t+k+1 := by simpa [hCt] using hbad
  have hxn : x ∉ H := L.zero_not_tail
  have hScard : S.card = k+1 := by
    rw [Finset.card_insert_of_notMem hxn]
    exact congrArg (·+1) L.tail.card_jobs
  have hS : S.Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
  have hHrel : ∀ j ∈ H, t < I.release j := fun j hj => L.tail_released_after hj
  have hHun : ∀ j ∈ H, t+1 < E.finish j := by
    intro j hj
    have hh : a.finish < E.finish j := L.tail_unfinished hj
    simpa [haf] using hh
  have hSun : ∀ j ∈ S, t < E.finish j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · linarith [hfx]
    · linarith [hHun j hj]
  have hwx : 1/p.D ≤ I.weight x := L.zero_weight p O hV hbad
  have hDR1 : p.D/p.R ≤ 1 := (div_le_iff₀ p.R_pos).2 (by linarith [p.D_lt_R])
  have hD1 : 1/p.R ≤ p.D/p.R := div_le_div_of_nonneg_right p.D_gt_one.le p.R_pos.le
  have hstrongS : ∀ j ∈ S, p.D/p.R ≤ I.weight j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact p.threshold_one.trans hwx
    · exact hDR1.trans (L.tail_heavy j hj)
  have hheavyS : ∀ j ∈ S, 1/p.R ≤ I.weight j := fun j hj => hD1.trans (hstrongS j hj)
  -- All jobs of weight at least 1/R finish by this heavy tail job offline.
  -- There are at most three of them in the entire input.
  obtain ⟨last, hlast, hall, hlastV, hcount⟩ := L.heavy_data p O hV hbad
  let G := Finset.univ.filter (fun j => 1/p.R ≤ I.weight j)
  have hGmem : ∀ j, j ∈ G ↔ 1/p.R ≤ I.weight j := by intro j; simp [G]
  have hGcard : G.card ≤ 3 := hcount
  have capacity (F : Finset J) (hF : F.Nonempty) {r : ℝ}
      (hr : ∀ j ∈ F, r ≤ I.release j) (hw : ∀ j ∈ F, 1/p.R ≤ I.weight j) :
      r+F.card ≤ V :=
    O.selected_capacity (L.tail_heavy last hlast) hV F hF hr (fun j hj => hall j (hw j hj))
  have lowerS {r : ℝ} (hr : ∀ j ∈ S, r ≤ I.release j) : r+k+1 ≤ V := by
    have hh := capacity S hS hr hheavyS
    rw [hScard, Nat.cast_add, Nat.cast_one] at hh
    linarith
  -- If x starts on arrival, all of S is released at or after t; capacity
  -- already gives the full online completion time as a lower bound.
  have no_arrival (hrx : I.release x = t) : False := by
    have hv := lowerS (r := t) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrx.ge
      · exact (hHrel j hj).le)
    have hpos : 0 ≤ t+k+1 := by positivity
    have hm := mul_le_mul_of_nonneg_right p.R_gt_one.le hpos
    have hmV := mul_le_mul_of_nonneg_left hv p.R_pos.le
    linarith
  -- Therefore x starts after a completion g. Inspect g rather than assuming
  -- a separate classification of all preceding histories.
  obtain ⟨g, hg, hgc, hgt⟩ : ∃ g ∈ E.attempts, g.Complete ∧ g.finish = t := by
    rcases E.start_reason a ha with h | h
    · exact False.elim (no_arrival h)
    · exact h
  have hfg : E.finish g.job = t := (E.completed_exact g hg hgc).symm.trans hgt
  have hgs : g.start+1 = t := by change g.finish = g.start+1 at hgc; linarith
  have hg0 : 0 ≤ g.start := (I.release_nonneg _).trans (E.released g hg)
  have ht1 : 1 ≤ t := by linarith
  -- If g is below 1/R, every S-job exceeds its interruption threshold.
  -- Their releases are after its cutoff, giving the contradiction directly.
  by_cases hglight : I.weight g.job < 1/p.R
  · have hrS : ∀ j ∈ S, q p.R (t-1) ≤ I.release j := by
      intro j hj
      have hw : p.D*I.weight g.job < I.weight j := by
        have hh := mul_lt_mul_of_pos_left hglight p.D_pos
        have hs := hstrongS j hj
        rw [mul_one_div] at hh
        linarith
      have hr := E.final_attempt_release_lower p.R_gt_one p.D_gt_one.le hg hgc hw
        (by rw [hgt]; exact hSun j hj)
      have he : t-1 = g.start := by linarith
      simpa [he] using hr
    have hv := lowerS hrS
    have hm := mul_le_mul_of_nonneg_left hv p.R_pos.le
    have hq := p.cutoff_mul (t-1)
    have hmul := mul_nonneg (sub_nonneg.mpr p.R_gt_one.le) (show (0 : ℝ) ≤ k by positivity)
    nlinarith only [hm, hq, hbad', hmul]
  · have hwg : 1/p.R ≤ I.weight g.job := le_of_not_gt hglight
    have hgS : g.job ∉ S := by
      intro hm
      have hh := hSun g.job hm
      linarith [hfg]
    let K := insert g.job S
    have hKcard : K.card = k+2 := by
      rw [Finset.card_insert_of_notMem hgS, hScard]
    have hK : K.Nonempty := ⟨g.job, Finset.mem_insert_self _ _⟩
    have hheavyK : ∀ j ∈ K, 1/p.R ≤ I.weight j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hwg
      · exact hheavyS j hj
    have hsub : K ⊆ G := fun j hj => (hGmem j).2 (hheavyK j hj)
    have hkc := (Finset.card_le_card hsub).trans hGcard
    -- A heavy g joins x and the nonempty tail in the three-job budget.
    -- Thus the tail has just one job, and these are all the heavy jobs.
    have hk1 : k = 1 := by rw [hKcard] at hkc; omega
    have hK3 : K.card = 3 := by omega
    have hKeq : K = G := Finset.eq_of_subset_of_card_le hsub (by omega)
    have heavy_cases {j : J} (hw : 1/p.R ≤ I.weight j) : j = g.job ∨ j = x ∨ j ∈ H := by
      have hm : j ∈ K := by rw [hKeq]; exact (hGmem j).2 hw
      simpa only [K, S, Finset.mem_insert] using hm
    have lowerK {r : ℝ} (hr : ∀ j ∈ K, r ≤ I.release j) : r+3 ≤ V := by
      have hh := capacity K hK hr hheavyK
      simpa [hK3] using hh
    have hKunfinished : ∀ j ∈ K, g.start < E.finish j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith [hfg]
      · linarith [hSun j hj]
    have old_light {d : Attempt J} (hd : d ∈ E.attempts) (hdc : d.Complete)
        (hdf : d.finish ≤ g.start) : I.weight d.job < 1/p.R := by
      apply lt_of_not_ge
      intro hge
      have hm : d.job ∈ K := by rw [hKeq]; exact (hGmem _).2 hge
      have hu := hKunfinished d.job hm
      have hf := E.completed_exact d hd hdc
      linarith
    have hCg : E.finish z = g.start+3 := by rw [hk1] at hCt; norm_num at hCt; linarith
    have hbadg : p.R*V < g.start+3 := by linarith
    -- If x arrives after g's cutoff, the release bound already suffices.
    -- Otherwise g must be heavy enough to reject x before that cutoff.
    by_cases hrx : q p.R g.start ≤ I.release x
    · have hrS : ∀ j ∈ S, q p.R g.start ≤ I.release j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hrx
        · have hq := cutoff_before_completion p.R_gt_one hg0
          linarith [hHrel j hj]
      have hv := lowerS hrS
      rw [hk1] at hv
      norm_num at hv
      have hm := mul_le_mul_of_nonneg_left hv p.R_pos.le
      have hq := p.cutoff_mul g.start
      nlinarith only [hm, hq, hbadg, p.R_gt_one]
    · have hrxq : I.release x < q p.R g.start := lt_of_not_ge hrx
      have hwgx : I.weight x/p.D ≤ I.weight g.job := by
        apply le_of_not_gt
        intro hlt
        have hw : p.D*I.weight g.job < I.weight x := by
          have hh := (lt_div_iff₀ p.D_pos).mp hlt
          nlinarith only [hh]
        have hh := E.final_attempt_release_lower p.R_gt_one p.D_gt_one.le hg hgc hw
          (by linarith [hfx])
        linarith
      have hwgstrong : p.D/p.R ≤ I.weight g.job := by
        have hdiv := div_le_div_of_nonneg_right hwx p.D_pos.le
        have he : (1/p.D)/p.D = 1/p.D^2 := by field_simp
        rw [he] at hdiv
        exact p.threshold_two.trans (hdiv.trans hwgx)
      have hstrongK : ∀ j ∈ K, p.D/p.R ≤ I.weight j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hwgstrong
        · exact hstrongS j hj
      -- Every completion before g is light. Its cutoff therefore bounds
      -- the releases of all three remaining heavy jobs.
      have light_boundary {d : Attempt J} (hd : d ∈ E.attempts) (hdc : d.Complete)
          (hdf : d.finish ≤ g.start) : q p.R d.start+3 ≤ V := by
        have hwlight := old_light hd hdc hdf
        apply lowerK
        intro j hj
        have hw : p.D*I.weight d.job < I.weight j := by
          have hh := mul_lt_mul_of_pos_left hwlight p.D_pos
          rw [mul_one_div] at hh
          linarith [hstrongK j hj]
        exact E.final_attempt_release_lower p.R_gt_one p.D_gt_one.le hd hdc hw
          (hdf.trans_lt (hKunfinished j hj))
      have completion_at_g {d : Attempt J} (hd : d ∈ E.attempts) (hdc : d.Complete)
          (hdf : d.finish = g.start) : False := by
        have hv := light_boundary hd hdc hdf.le
        have hm := mul_le_mul_of_nonneg_left hv p.R_pos.le
        have hq := p.cutoff_mul d.start
        change d.finish = d.start+1 at hdc
        nlinarith only [hm, hq, hdc, hdf, hbadg, p.R_gt_one]
      -- A completion immediately before g would violate the bound just proved;
      -- so g itself starts on arrival.
      have hgr : I.release g.job = g.start := by
        rcases E.start_reason g hg with h | ⟨d, hd, hdc, hdf⟩
        · exact h
        · exact False.elim (completion_at_g hd hdc hdf)
      -- If x was released no earlier than g, all three heavy jobs have a
      -- common late release bound. Otherwise inspect the attempt just before g.
      by_cases hrxg : g.start ≤ I.release x
      · have hv := lowerK (r := g.start) (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hgr.ge
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hrxg
          · linarith [hHrel j hj])
        have hm := mul_le_mul_of_nonneg_right p.R_gt_one.le (show 0 ≤ g.start+3 by linarith)
        have hmV := mul_le_mul_of_nonneg_left hv p.R_pos.le
        linarith
      -- There is pending work before g starts, hence an actual predecessor b.
      · obtain ⟨b, hb, hbf⟩ := E.predecessor_at_start hg (lt_of_not_ge hrxg)
          (show g.start < E.finish x by linarith [hfx])
        have hbs := (E.duration b hb).1
        have hb0 : 0 ≤ b.start := (I.release_nonneg _).trans (E.released b hb)
        by_cases hbc : b.Complete
        · exact completion_at_g hb hbc hbf
        · have hbshort : b.finish < b.start+1 :=
            lt_of_le_of_ne (E.duration b hb).2 hbc
          have hbi := (E.interruption b hb hbshort).1
          -- The interrupted predecessor must be x. A different heavy job is
          -- not yet available, and a light job could not have kept x waiting.
          have hbx : b.job = x := by
            by_contra hne
            have hblight : I.weight b.job < 1/p.R := by
              by_contra hn
              rcases heavy_cases (le_of_not_gt hn) with he | he | he
              · have hr := E.released b hb
                rw [he, hgr] at hr
                linarith
              · exact hne he
              · have hr := E.released b hb
                linarith [hHrel b.job he]
            have hw : p.D*I.weight b.job < I.weight x := by
              have hh := mul_lt_mul_of_pos_left hblight p.D_pos
              rw [mul_one_div] at hh
              have hs := p.threshold_one.trans hwx
              linarith
            have hh := E.release_after_abandoned p hb hbshort hw
              (show b.finish < E.finish x by linarith [hfx])
            linarith
          -- The last two histories: this earlier attempt of x starts on arrival,
          -- or after a light completion. Both give explicit cutoff/capacity contradictions.
          rcases E.start_reason b hb with hbr | ⟨d, hd, hdc, hdf⟩
          · have hv := lowerK (r := b.start) (by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj
              · rw [hgr]; linarith
              rcases Finset.mem_insert.mp hj with rfl | hj
              · rw [hbx] at hbr; exact hbr.ge
              · linarith [hHrel j hj])
            have hm := mul_le_mul_of_nonneg_left hv p.R_pos.le
            have hh := p.light_interruption_arrival hb0
            linarith
          · have hdfg : d.finish ≤ g.start := by linarith
            have hv := light_boundary hd hdc hdfg
            have hd0 : 0 ≤ d.start := (I.release_nonneg _).trans (E.released d hd)
            change d.finish = d.start+1 at hdc
            have hb1 : 1 ≤ b.start := by linarith
            have hdstart : d.start = b.start-1 := by linarith
            rw [hdstart] at hv
            have hm := mul_le_mul_of_nonneg_left hv p.R_pos.le
            have hh := p.light_interruption_completion hb1
            linarith

/-- Property 1 in the interface expected by `Assembly.lean`: extract a
last lighter job if one exists, then apply `LightSuffix.impossible`. -/
theorem lightest_reduction (p : Parameters) : LightestReduction p := by
  intro N I E O V z B _ hV _ hwz hbad
  by_contra hn
  obtain ⟨L⟩ := B.exists_light_suffix hwz hn
  exact L.impossible p O hV hbad

end RW1274
