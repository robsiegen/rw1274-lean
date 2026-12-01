import RW1274.Arithmetic

/-! # Bounds with arbitrary real release and start times

These lemmas lift the finite endpoint checks to all admissible times. They
formalise the monotonicity arguments in Property 8 and the final theorem.

`lift_time` and `lift_cutoff_time` justify checking the smallest admissible
time: increasing it by x increases the numerator by at most w*x, or
w*x/R when at least one cutoff is present, while the right-hand side
increases at least as fast. Thus the endpoint checks hold for every real
time, without numerical optimization or an unstated worst-order assumption.
The remaining names match the endpoint lemmas in `Arithmetic.lean`.
-/

noncomputable section

namespace RW1274.Parameters

variable (p : RW1274.Parameters)

/-- Extend an endpoint inequality by comparing the coefficients of a
nonnegative time increment. The repeated-cutoff term grows by at most t. -/
theorem lift_time {m : ℕ} {b t e w c d : ℝ} (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hwc : w ≤ c)
    (hbase : w * (n p.R m b+e) < c*d) :
    w * (n p.R m (b+t)+e) < c*(d+t) := by
  have hg := n_growth_le p.R_gt_one.le ht m (t := b)
  have hn := mul_le_mul_of_nonneg_left (add_le_add_left hg e) hw
  have hs := mul_le_mul_of_nonneg_right hwc ht
  nlinarith

/-- When m >= 1, the repeated-cutoff term grows by at most t/R.
This matches the growth of an offline lower bound containing q. -/
theorem lift_cutoff_time {m : ℕ} {b t e w c d : ℝ} (ht : 0 ≤ t)
    (hm : 1 ≤ m) (hw : 0 ≤ w) (hwc : w ≤ c)
    (hbase : w * (n p.R m b+e) < c*d) :
    w * (n p.R m (b+t)+e) < c*(d+t/p.R) := by
  have hg := n_growth_le_inverse p.R_gt_one.le ht hm (t := b)
  have hn := mul_le_mul_of_nonneg_left (add_le_add_left hg e) hw
  have htR : 0 ≤ t/p.R := div_nonneg ht p.R_pos.le
  have hs := mul_le_mul_of_nonneg_right hwc htR
  nlinarith

theorem arrival_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {t : ℝ} (ht : 1 ≤ t) :
    n p.R (k-1) t+k < (1171/1000 : ℝ)*(t+k) := by
  have h := p.lift_time (m := k-1) (b := 1) (t := t-1) (e := k)
    (w := 1) (c := 1171/1000) (d := k+1) (by linarith) (by norm_num)
    (by norm_num) (by simpa using p.endpoint_arrival k hk2 hk9)
  have he : (1 : ℝ)+(t-1) = t := by ring
  rw [he, one_mul] at h
  nlinarith

theorem light_spare_bound (k : ℕ) (hk3 : 3 ≤ k) (hk9 : k ≤ 9) {v : ℝ} (hv : 0 ≤ v) :
    n p.R (k-2) (v+1)+k < (1233/1000 : ℝ)*(q p.R v+k) := by
  have h := p.lift_cutoff_time (m := k-2) (b := 1) (t := v) (e := k)
    (w := 1) (c := 1233/1000) (d := q p.R 0+k) hv (by omega) (by norm_num)
    (by norm_num) (by simpa using p.endpoint_light_spare k hk3 hk9)
  have hq := q_add p.R 0 v
  simp only [zero_add] at hq
  rw [one_mul, add_comm 1 v] at h
  nlinarith

theorem light_full_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {v : ℝ} (hv : 0 ≤ v) :
    n p.R (k-1) (v+1)+k < (1214/1000 : ℝ)*(p.D*(q p.R v+k)) := by
  have hd : (1 : ℝ) ≤ (1214/1000)*p.D := by nlinarith [p.D_gt_one]
  have h := p.lift_cutoff_time (m := k-1) (b := 1) (t := v) (e := k)
    (w := 1) (c := (1214/1000)*p.D) (d := q p.R 0+k) hv (by omega)
    (by norm_num) hd (by nlinarith [p.endpoint_light_full k hk2 hk9])
  have hq := q_add p.R 0 v
  simp only [zero_add] at hq
  rw [one_mul, add_comm 1 v] at h
  nlinarith

theorem medium_arrival_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {v : ℝ} (hv : 0 ≤ v) :
    p.D*(n p.R (k-1) (v+1)+k) < (1260/1000 : ℝ)*(v+k+1) := by
  have hd : p.D ≤ (1260/1000 : ℝ) := p.D_upper.trans (by norm_num [Dhi])
  have h := p.lift_time (m := k-1) (b := 1) (t := v) (e := k)
    (w := p.D) (c := 1260/1000) (d := k+1) hv p.D_pos.le hd
    (p.endpoint_medium_arrival k hk2 hk9)
  rw [add_comm 1 v] at h
  nlinarith

theorem medium_cutoff_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {v : ℝ} (hv : 1 ≤ v) :
    p.D*(n p.R (k-1) (v+1)+k) < (1248/1000 : ℝ)*(q p.R (v-1)+k+1) := by
  have hd : p.D ≤ (1248/1000 : ℝ) := p.D_upper.trans (by norm_num [Dhi])
  have h := p.lift_cutoff_time (m := k-1) (b := 2) (t := v-1) (e := k)
    (w := p.D) (c := 1248/1000) (d := q p.R 0+k+1) (by linarith) (by omega)
    p.D_pos.le hd (p.endpoint_medium_cutoff k hk2 hk9)
  have hq := q_add p.R 0 (v-1)
  simp only [zero_add] at hq
  have he : (2 : ℝ)+(v-1) = v+1 := by ring
  rw [he] at h
  nlinarith

theorem medium_predecessor_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {v : ℝ} (hv : 1 ≤ v) :
    p.D^2*(n p.R (k-1) (v+1)+k) < (1224/1000 : ℝ)*(v+k+1) := by
  have hd : p.D^2 ≤ (1224/1000 : ℝ) :=
    (pow_le_pow_left₀ p.D_pos.le p.D_upper 2).trans (by norm_num [Dhi])
  have h := p.lift_time (m := k-1) (b := 2) (t := v-1) (e := k)
    (w := p.D^2) (c := 1224/1000) (d := k+2) (by linarith) (sq_nonneg _) hd
    (p.endpoint_medium_predecessor k hk2 hk9)
  have he : (2 : ℝ)+(v-1) = v+1 := by ring
  rw [he] at h
  nlinarith

theorem heavy_spare_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {r : ℝ} (hr : 0 ≤ r) :
    n p.R (k-1) r+1/p.R+k < (1239/1000 : ℝ)*(r+k+1) := by
  have h := p.lift_time (m := k-1) (b := 0) (t := r) (e := 1/p.R+k)
    (w := 1) (c := 1239/1000) (d := k+1) hr (by norm_num) (by norm_num)
    (by simpa [add_assoc] using p.endpoint_heavy_spare k hk2 hk9)
  simp only [zero_add, one_mul] at h
  nlinarith

theorem heavy_full_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) {r : ℝ} (hr : 0 ≤ r) :
    n p.R k r+1/p.R+k < (1198/1000 : ℝ)*(p.D*(r+k+1)) := by
  have hd : (1 : ℝ) ≤ (1198/1000)*p.D := by nlinarith [p.D_gt_one]
  have h := p.lift_time (m := k) (b := 0) (t := r) (e := 1/p.R+k)
    (w := 1) (c := (1198/1000)*p.D) (d := k+1) hr (by norm_num) hd
    (by nlinarith [p.endpoint_heavy_full k hk2 hk9])
  simp only [zero_add, one_mul] at h
  nlinarith

theorem heavy_light_predecessor_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    {b : ℝ} (hb : 0 ≤ b) :
    n p.R k (b+1)+1/p.R+k < (1238/1000 : ℝ)*(q p.R b+k+1) := by
  have h := p.lift_cutoff_time (m := k) (b := 1) (t := b) (e := 1/p.R+k)
    (w := 1) (c := 1238/1000) (d := q p.R 0+k+1) hb (by omega)
    (by norm_num) (by norm_num)
    (by simpa [add_assoc] using p.endpoint_heavy_light_predecessor k hk2 hk9)
  have hq := q_add p.R 0 b
  simp only [zero_add] at hq
  rw [one_mul, add_comm 1 b] at h
  nlinarith

theorem no_completion_full_bound (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    {r : ℝ} (hr : 0 ≤ r) :
    n p.R (k-1) r+k < (1248/1000 : ℝ)*(p.D*(r+k)) := by
  have hd : (1 : ℝ) ≤ (1248/1000)*p.D := by nlinarith [p.D_gt_one]
  have h := p.lift_time (m := k-1) (b := 0) (t := r) (e := k)
    (w := 1) (c := (1248/1000)*p.D) (d := k) hr (by norm_num) hd
    (by nlinarith [p.endpoint_no_completion_full k hk2 hk9])
  simp only [zero_add, one_mul] at h
  nlinarith

end RW1274.Parameters
