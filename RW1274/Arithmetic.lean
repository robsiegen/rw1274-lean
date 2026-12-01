import RW1274.Parameters

/-!
# Finite arithmetic in the upper bound

All endpoint estimates use exact rational comparisons. The exceptional
six-job equality uses the defining polynomial and no numerical tolerance.

Only the integer k is enumerated, over the proved range 2 <= k <= 9.
The time variables are handled separately in `CaseBounds.lean`. The rational
constants such as 1171/1000 are convenient strict bounds for non-tight
subcases; `CaseAnalysis.lean` proves each is below the exact p.R. They do
not replace p.R or p.D in the algorithm. The tight six-job case is instead
settled by the exact polynomial identity `six_job_identity`.
-/

noncomputable section

namespace RW1274

namespace Parameters

variable (p : Parameters)

theorem n_upper (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : n p.R m t ≤ n Rlo m t :=
  n_parameter_antitone (by norm_num [Rlo]) (by norm_num [Rlo]) p.R_lower ht m

theorem inv_upper : 1 / p.R ≤ 1 / Rlo :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num [Rlo]) p.R_lower

theorem q_zero_lower : q Rhi 0 ≤ q p.R 0 := by
  unfold q
  exact sub_le_sub_right
    (div_le_div_of_nonneg_left (by norm_num) p.R_pos p.R_upper) 1

theorem T_lt_265 : T p.R < 265 / 100 := by
  unfold T
  apply (div_lt_iff₀ (show 0 < p.R - 1 by linarith [p.R_gt_one])).2
  have := p.R_lower
  norm_num [Rlo] at this
  linarith

/-- The tight equality for k = 6. Clearing denominators reduces it
exactly to the defining polynomial for R. -/
theorem six_job_identity : n p.R 4 0 = 6 * (p.R - 1) := by
  have hr : p.R ≠ 0 := ne_of_gt p.R_pos
  have hp := p.root
  unfold polynomial at hp
  norm_num [n, q]
  field_simp [hr]
  nlinarith only [hp]

/-- Check the final k-2-step bound at initial time zero. All k except 6
have enough slack for rational enclosures; k = 6 uses the exact identity. -/
theorem final_chain_zero (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R (k-2) 0 + k ≤ p.R * k := by
  by_cases hk6 : k = 6
  · subst k
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    rw [p.six_job_identity]
    linarith
  · have hn := p.n_upper (k-2) (show (0 : ℝ) ≤ 0 by norm_num)
    have he : n Rlo (k-2) 0 + k ≤ Rlo * k := by
      interval_cases k <;> norm_num [n, q, Rlo] at *
    have hm := mul_le_mul_of_nonneg_right p.R_lower (Nat.cast_nonneg k)
    linarith

/-- Extend the final-chain inequality to every nonnegative initial time.
The left side grows with slope at most 1, the right side with slope R > 1. -/
theorem final_chain (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {t : ℝ} (ht : 0 ≤ t) :
    n p.R (k-2) t + k ≤ p.R * (t+k) := by
  have hg := n_growth_le p.R_gt_one.le ht (k-2) (t := 0)
  simp only [zero_add] at hg
  have hb := p.final_chain_zero k hk2 hk9
  have hm : t ≤ p.R * t := by nlinarith [p.R_gt_one]
  nlinarith

/-- Common arrival case at r_S = 1, also used when z is last in Case 1. -/
theorem endpoint_arrival (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R (k-1) 1 + k < (1171 / 1000 : ℝ) * (k+1) := by
  have hn := p.n_upper (k-1) (show (0 : ℝ) ≤ 1 by norm_num)
  have he : n Rlo (k-1) 1 + k < (1171 / 1000 : ℝ) * (k+1) := by
    interval_cases k <;> norm_num [n, q, Rlo]
  linarith

/-- Case 1, fewer than k jobs in the episode; endpoint v = 0. -/
theorem endpoint_light_spare (k : ℕ) (hk3 : 3 ≤ k) (hk9 : k ≤ 9) :
    n p.R (k-2) 1 + k < (1233 / 1000 : ℝ) * (q p.R 0+k) := by
  have hn := p.n_upper (k-2) (show (0 : ℝ) ≤ 1 by norm_num)
  have hq := p.q_zero_lower
  have he : n Rlo (k-2) 1 + k < (1233 / 1000 : ℝ) * (q Rhi 0+k) := by
    interval_cases k <;> norm_num [n, q, Rlo, Rhi]
  linarith

/-- Case 1, all k jobs in the episode and z not last offline; endpoint v = 0. -/
theorem endpoint_light_full (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R (k-1) 1 + k < (1214 / 1000 : ℝ) * (p.D * (q p.R 0+k)) := by
  have hn := p.n_upper (k-1) (show (0 : ℝ) ≤ 1 by norm_num)
  have hq := p.q_zero_lower
  have hpq : 0 ≤ q Rhi 0 + k := by
    have : 0 ≤ q Rhi 0 := by norm_num [q, Rhi]
    positivity
  have hdq : Dlo * (q Rhi 0+k) ≤ p.D * (q p.R 0+k) :=
    mul_le_mul p.D_lower (by linarith) hpq p.D_pos.le
  have he : n Rlo (k-1) 1 + k < (1214 / 1000 : ℝ) * (Dlo * (q Rhi 0+k)) := by
    interval_cases k <;> norm_num [n, q, Rlo, Rhi, Dlo]
  linarith

theorem scaled_n_upper (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    p.D * (n p.R m t+k) ≤ Dhi * (n Rlo m t+k) := by
  have hn := p.n_upper m ht
  have hz := n_nonneg p.R_pos p.R_lt_two.le ht m
  exact mul_le_mul p.D_upper (by linarith) (by positivity) (by norm_num [Dhi])

theorem square_scaled_n_upper (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    p.D^2 * (n p.R m t+k) ≤ Dhi^2 * (n Rlo m t+k) := by
  have hn := p.n_upper m ht
  have hz := n_nonneg p.R_pos p.R_lt_two.le ht m
  have hd := pow_le_pow_left₀ p.D_pos.le p.D_upper 2
  exact mul_le_mul hd (by linarith) (by positivity) (by positivity)

/-- Case 2, p starts on arrival; endpoint v = 0 with the 1/Delta weight bound. -/
theorem endpoint_medium_arrival (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    p.D * (n p.R (k-1) 1+k) < (1260 / 1000 : ℝ) * (k+1) := by
  have hn := p.scaled_n_upper (k-1) (show (0 : ℝ) ≤ 1 by norm_num) k
  have he : Dhi * (n Rlo (k-1) 1+k) < (1260 / 1000 : ℝ) * (k+1) := by
    interval_cases k <;> norm_num [n, q, Rlo, Dhi]
  linarith

/-- Case 2, p arrives after g's cutoff; endpoint v = 1. -/
theorem endpoint_medium_cutoff (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    p.D * (n p.R (k-1) 2+k) < (1248 / 1000 : ℝ) * (q p.R 0+k+1) := by
  have hn := p.scaled_n_upper (k-1) (show (0 : ℝ) ≤ 2 by norm_num) k
  have hq := p.q_zero_lower
  have he : Dhi * (n Rlo (k-1) 2+k) <
      (1248 / 1000 : ℝ) * (q Rhi 0+k+1) := by
    interval_cases k <;> norm_num [n, q, Rlo, Rhi, Dhi]
  linarith

/-- Case 2, g has weight at least 1/Delta^2 and an extra job finishes
after the last S-job offline; endpoint v = 1. -/
theorem endpoint_medium_predecessor (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    p.D^2 * (n p.R (k-1) 2+k) < (1224 / 1000 : ℝ) * (k+2) := by
  have hn := p.square_scaled_n_upper (k-1) (show (0 : ℝ) ≤ 2 by norm_num) k
  have he : Dhi^2 * (n Rlo (k-1) 2+k) < (1224 / 1000 : ℝ) * (k+2) := by
    interval_cases k <;> norm_num [n, q, Rlo, Dhi]
  linarith

/-- Case 2, both extra jobs finish before the last S-job offline; use s_1 < T. -/
theorem endpoint_both_before (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    T p.R+k < (1224 / 1000 : ℝ) * (k+2) := by
  have he : (265 / 100 : ℝ)+k < (1224 / 1000 : ℝ) * (k+2) := by
    interval_cases k <;> norm_num
  linarith [p.T_lt_265]

/-- Case 3, fewer than k interruptors around the one completion; endpoint r_H = 0. -/
theorem endpoint_heavy_spare (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R (k-1) 0 + 1/p.R+k < (1239 / 1000 : ℝ) * (k+1) := by
  have hn := p.n_upper (k-1) (show (0 : ℝ) ≤ 0 by norm_num)
  have hi := p.inv_upper
  have he : n Rlo (k-1) 0 + 1/Rlo+k < (1239 / 1000 : ℝ) * (k+1) := by
    interval_cases k <;> norm_num [n, q, Rlo]
  linarith

/-- Case 3, k interruptors and z not last offline; endpoint r_H = 0. -/
theorem endpoint_heavy_full (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R k 0 + 1/p.R+k < (1198 / 1000 : ℝ) * (p.D * (k+1)) := by
  have hn := p.n_upper k (show (0 : ℝ) ≤ 0 by norm_num)
  have hi := p.inv_upper
  have hd := mul_le_mul_of_nonneg_right p.D_lower (show (0 : ℝ) ≤ k+1 by positivity)
  have he : n Rlo k 0 + 1/Rlo+k < (1198 / 1000 : ℝ) * (Dlo * (k+1)) := by
    interval_cases k <;> norm_num [n, q, Rlo, Dlo]
  linarith

/-- Case 3 with another completion g of weight at least 1/Delta; use s_1 < T. -/
theorem endpoint_two_substantial (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    p.D * (T p.R+k) < (1251 / 1000 : ℝ) * (k+2) := by
  have hn : p.D * (T p.R+k) ≤ Dhi * ((265 / 100 : ℝ)+k) :=
    mul_le_mul p.D_upper (by linarith [p.T_lt_265])
      (by have := p.T_pos; positivity) (by norm_num [Dhi])
  have he : Dhi * ((265 / 100 : ℝ)+k) < (1251 / 1000 : ℝ) * (k+2) := by
    interval_cases k <;> norm_num [Dhi]
  linarith

/-- Case 3 with a lighter g; endpoint b = 0 for its final attempt start. -/
theorem endpoint_heavy_light_predecessor (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R k 1 + 1/p.R+k < (1238 / 1000 : ℝ) * (q p.R 0+k+1) := by
  have hn := p.n_upper k (show (0 : ℝ) ≤ 1 by norm_num)
  have hi := p.inv_upper
  have hq := p.q_zero_lower
  have he : n Rlo k 1 + 1/Rlo+k < (1238 / 1000 : ℝ) * (q Rhi 0+k+1) := by
    interval_cases k <;> norm_num [n, q, Rlo, Rhi]
  linarith

/-- Final chain with all k jobs seen and z not last offline; endpoint r_S = 0. -/
theorem endpoint_no_completion_full (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    n p.R (k-1) 0+k < (1248 / 1000 : ℝ) * (p.D * k) := by
  have hn := p.n_upper (k-1) (show (0 : ℝ) ≤ 0 by norm_num)
  have hd := mul_le_mul_of_nonneg_right p.D_lower (Nat.cast_nonneg k)
  have he : n Rlo (k-1) 0+k < (1248 / 1000 : ℝ) * (Dlo * k) := by
    interval_cases k <;> norm_num [n, q, Rlo, Dlo]
  linarith

end Parameters

end RW1274
