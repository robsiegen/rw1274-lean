import RW1274.CaseBounds

/-!
# Certified conclusions of the scheduling cases

These datatypes spell out the precise data a structural classification must
produce. Their numerical conclusions are proved here. The existence of a
case for every RW history is NOT an assumption of the execution model.

This file separates arithmetic from scheduling. Each constructor records
an upper bound on s_1 and a lower bound on the offline cost V; constructing
one requires proofs of both inequalities. The case theorems verify that
each such pair implies the desired bound for s_1+k. Exhaustiveness is
proved later in the scheduling files, not postulated here.
The names `light`, `medium`, and `heavy` refer to the last completed job p;
`spare` means fewer than the maximum possible interrupting arrivals.
-/

noncomputable section

namespace RW1274

/-- The list of numerical outcomes for Property 8. Each constructor
contains proved bounds on s (= s_1) and V, with k = |S|. This is a
disjunction to be established from an execution, not an axiom about it. -/
inductive EarlierCompletionCase (p : Parameters) (s V : ℝ) (k : ℕ) : Prop where
  | arrival (r : ℝ) (hr : 1 ≤ r)
      (hs : s ≤ n p.R (k-1) r) (hV : r+k ≤ V)
  | lightSpare (v : ℝ) (hv : 0 ≤ v) (hk : 3 ≤ k)
      (hs : s ≤ n p.R (k-2) (v+1)) (hV : q p.R v+k ≤ V)
  | lightLast (v : ℝ) (hv : 0 ≤ v)
      (hs : s ≤ n p.R (k-1) (v+1)) (hV : v+1+k ≤ V)
  | lightFull (v : ℝ) (hv : 0 ≤ v)
      (hs : s ≤ n p.R (k-1) (v+1)) (hV : p.D*(q p.R v+k) ≤ V)
  | mediumArrival (v : ℝ) (hv : 0 ≤ v)
      (hs : s ≤ n p.R (k-1) (v+1)) (hV : v+k+1 ≤ p.D*V)
  | mediumCutoff (v : ℝ) (hv : 1 ≤ v)
      (hs : s ≤ n p.R (k-1) (v+1)) (hV : q p.R (v-1)+k+1 ≤ p.D*V)
  | bothBefore (hs : s < T p.R) (hV : (k : ℝ)+2 ≤ V)
  | mediumPredecessor (v : ℝ) (hv : 1 ≤ v)
      (hs : s ≤ n p.R (k-1) (v+1)) (hV : v+k+1 ≤ p.D^2*V)
  | heavySpare (r : ℝ) (hr : 0 ≤ r)
      (hs : s ≤ n p.R (k-1) r+1/p.R) (hV : r+k+1 ≤ V)
  | heavyFull (r : ℝ) (hr : 0 ≤ r)
      (hs : s ≤ n p.R k r+1/p.R) (hV : p.D*(r+k+1) ≤ V)
  | twoSubstantial (hs : s < T p.R) (hV : (k : ℝ)+2 ≤ p.D*V)
  | heavyLightPredecessor (b : ℝ) (hb : 0 ≤ b)
      (hs : s ≤ n p.R k (b+1)+1/p.R) (hV : q p.R b+k+1 ≤ V)

theorem Parameters.small_constant_lt_R (p : Parameters) {c : ℝ}
    (hc : c ≤ 126/100) : c < p.R :=
  hc.trans_lt ((show (126/100 : ℝ) < Rlo by norm_num [Rlo]).trans_le p.R_lower)

/-- Cancel a positive common weight scale and compare the resulting
strict subcase constant c with the exact R. -/
theorem scaled_ratio_bound (p : Parameters) {A V scale N L c : ℝ}
    (hV : 0 < V) (hscale : 0 < scale) (hc0 : 0 ≤ c) (hcR : c < p.R)
    (hA : scale*A ≤ N) (hN : N < c*L) (hL : L ≤ scale*V) : A < p.R*V := by
  have hmul : scale*A < scale*(c*V) := by
    calc
      scale*A ≤ N := hA
      _ < c*L := hN
      _ ≤ c*(scale*V) := mul_le_mul_of_nonneg_left hL hc0
      _ = scale*(c*V) := by ring
  have hratio : A < c*V := (mul_lt_mul_iff_of_pos_left hscale).mp hmul
  exact hratio.trans (mul_lt_mul_of_pos_right hcR hV)

/-- Every listed earlier-completion case forces s_1+k < R*V.
The scheduling case proofs supply a constructor; this theorem handles
only its numerical consequences. -/
theorem earlier_completion_case_bound (p : Parameters) {s V : ℝ} {k : ℕ}
    (hVpos : 0 < V) (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    (hcase : EarlierCompletionCase p s V k) : s+k < p.R*V := by
  cases hcase with
  | arrival r hr hs hv =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.arrival_bound k hk2 hk9 hr) (by simpa using hv)
  | lightSpare v hv hk hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.light_spare_bound k hk hk9 hv) (by simpa using hV)
  | lightLast v hv hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.arrival_bound k hk2 hk9 (show 1 ≤ v+1 by linarith)) (by simpa using hV)
  | lightFull v hv hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.light_full_bound k hk2 hk9 hv) (by simpa using hV)
  | mediumArrival v hv hs hV =>
    exact scaled_ratio_bound p hVpos p.D_pos (by norm_num)
      (p.small_constant_lt_R (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add_left hs (k : ℝ)) p.D_pos.le)
      (p.medium_arrival_bound k hk2 hk9 hv) hV
  | mediumCutoff v hv hs hV =>
    exact scaled_ratio_bound p hVpos p.D_pos (by norm_num)
      (p.small_constant_lt_R (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add_left hs (k : ℝ)) p.D_pos.le)
      (p.medium_cutoff_bound k hk2 hk9 hv) hV
  | bothBefore hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs.le (k : ℝ))
      (p.endpoint_both_before k hk2 hk9) (by simpa using hV)
  | mediumPredecessor v hv hs hV =>
    exact scaled_ratio_bound p hVpos (sq_pos_of_pos p.D_pos) (by norm_num)
      (p.small_constant_lt_R (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add_left hs (k : ℝ)) (sq_nonneg _))
      (p.medium_predecessor_bound k hk2 hk9 hv) hV
  | heavySpare r hr hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.heavy_spare_bound k hk2 hk9 hr) (by simpa using hV)
  | heavyFull r hr hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.heavy_full_bound k hk2 hk9 hr) (by simpa using hV)
  | twoSubstantial hs hV =>
    exact scaled_ratio_bound p hVpos p.D_pos (by norm_num)
      (p.small_constant_lt_R (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add_left hs.le (k : ℝ)) p.D_pos.le)
      (p.endpoint_two_substantial k hk2 hk9) hV
  | heavyLightPredecessor b hb hs hV =>
    exact scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.heavy_light_predecessor_bound k hk2 hk9 hb) (by simpa using hV)

/-- The two outcomes after excluding earlier completions: either at most
k-2 cutoff steps, or k-1 steps with an extra factor Delta in the
offline lower bound. -/
inductive FinalCase (p : Parameters) (s V : ℝ) (k : ℕ) : Prop where
  | ordinary (r : ℝ) (hr : 0 ≤ r)
      (hs : s ≤ n p.R (k-2) r) (hV : r+k ≤ V)
  | weighted (r : ℝ) (hr : 0 ≤ r)
      (hs : s ≤ n p.R (k-1) r) (hV : p.D*(r+k) ≤ V)

/-- Both final cases imply s_1+k <= R*V. Equality is allowed in the
ordinary six-job bound, which determines the exact value of R. -/
theorem final_case_bound (p : Parameters) {s V : ℝ} {k : ℕ}
    (hVpos : 0 < V) (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    (hcase : FinalCase p s V k) : s+k ≤ p.R*V := by
  cases hcase with
  | ordinary r hr hs hV =>
    calc
      s+k ≤ n p.R (k-2) r+k := add_le_add_left hs _
      _ ≤ p.R*(r+k) := p.final_chain k hk2 hk9 hr
      _ ≤ p.R*V := mul_le_mul_of_nonneg_left hV p.R_pos.le
  | weighted r hr hs hV =>
    exact (scaled_ratio_bound p hVpos (show (0 : ℝ) < 1 by norm_num)
      (by norm_num) (p.small_constant_lt_R (by norm_num))
      (by simpa using add_le_add_left hs (k : ℝ))
      (p.no_completion_full_bound k hk2 hk9 hr) (by simpa using hV)).le

end RW1274
