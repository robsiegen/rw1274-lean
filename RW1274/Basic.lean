import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Exact cutoff calculus for Relative Weight scheduling

The parameter `R` is kept explicit. No decimal approximation is substituted
for the competitive ratio. `q` is the cutoff map and `n` its iterate.

For the scheduling meaning, read `q`, `T`, `n`, and `n_closed` first.
The remaining lemmas are algebraic tools: time shifts are used in
`CaseBounds.lean`, while monotonicity in the iteration count converts a
bound on distinct interrupting jobs into a time bound in the episode files.
-/

noncomputable section

namespace RW1274

/-- Latest interruption threshold for an attempt started at t: an arriving job
passes the time test exactly when its release is strictly below `q R t`. -/
def q (R t : ℝ) : ℝ := (t + 2) / R - 1

/-- Fixed point of q. For R > 1 no admissible interruption can take place
at or after this time. -/
def T (R : ℝ) : ℝ := (2 - R) / (R - 1)

/-- The paper's n_m(t): apply the cutoff map q exactly m times to t.
Here the argument order is `n R m t`. -/
def n (R : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | m + 1, t => q R (n R m t)

@[simp] theorem n_zero (R t : ℝ) : n R 0 t = t := rfl

@[simp] theorem n_succ (R t : ℝ) (m : ℕ) :
    n R (m + 1) t = q R (n R m t) := rfl

theorem q_mono {R : ℝ} (hR : 0 < R) : Monotone (q R) := by
  intro a b hab
  unfold q
  exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hR.le) 1

theorem q_strictMono {R : ℝ} (hR : 0 < R) : StrictMono (q R) := by
  intro a b hab
  unfold q
  exact sub_lt_sub_right ((div_lt_div_iff_of_pos_right hR).2 (by linarith)) 1

theorem q_add (R t x : ℝ) : q R (t + x) = q R t + x / R := by
  unfold q
  ring

theorem q_fixed {R : ℝ} (hR : R ≠ 0) (hR1 : R ≠ 1) : q R (T R) = T R := by
  unfold q T
  field_simp [hR, sub_ne_zero.mpr hR1]
  ring

theorem q_center {R : ℝ} (hR : R ≠ 0) (hR1 : R ≠ 1) (t : ℝ) :
    q R t - T R = (t - T R) / R := by
  have h := q_fixed hR hR1
  unfold q at h ⊢
  linear_combination h

/-- Closed form of the repeated cutoff: the displacement from the fixed
point T is divided by R at each step. -/
theorem n_closed {R : ℝ} (hR : R ≠ 0) (hR1 : R ≠ 1) (m : ℕ) (t : ℝ) :
    n R m t = T R + (t - T R) / R ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      n R (m+1) t = T R + (n R m t - T R) / R := by
        rw [n_succ]
        linarith [q_center hR hR1 (n R m t)]
      _ = T R + (t - T R) / R ^ (m+1) := by
        rw [ih, pow_succ, div_mul_eq_div_div]
        ring

theorem n_add (R : ℝ) (m : ℕ) (t x : ℝ) :
    n R m (t + x) = n R m t + x / R ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [n_succ, ih, q_add, pow_succ, div_div]

theorem n_mono {R : ℝ} (hR : 0 < R) (m : ℕ) : Monotone (n R m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact (q_mono hR).comp ih

theorem n_strictMono {R : ℝ} (hR : 0 < R) (m : ℕ) : StrictMono (n R m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact (q_strictMono hR).comp ih

theorem n_nonneg {R t : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (ht : 0 ≤ t)
    (m : ℕ) : 0 ≤ n R m t := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    simp only [n_succ, q]
    have h : (1 : ℝ) ≤ (n R m t + 2) / R :=
      (le_div_iff₀ hR).2 (by nlinarith)
    linarith

theorem n_parameter_antitone {L R t : ℝ} (hL : 0 < L) (hL2 : L ≤ 2)
    (hLR : L ≤ R) (ht : 0 ≤ t) (m : ℕ) : n R m t ≤ n L m t := by
  have hR : 0 < R := hL.trans_le hLR
  induction m with
  | zero => exact le_refl _
  | succ m ih =>
    rw [n_succ, n_succ]
    apply le_trans (q_mono hR ih)
    unfold q
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (by linarith [n_nonneg hL hL2 ht m]) hL hLR

theorem inverse_power_le_one {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    1 / R ^ m ≤ 1 := by
  have hp : 1 ≤ R ^ m := one_le_pow₀ hR
  exact (div_le_one (by positivity)).2 hp

theorem inverse_power_le_inverse {R : ℝ} (hR : 1 ≤ R) {m : ℕ} (hm : 1 ≤ m) :
    1 / R ^ m ≤ 1 / R := by
  have hp : R ≤ R ^ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one]
    have hh : 1 ≤ R ^ d := one_le_pow₀ hR
    nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hp

theorem n_growth_le {R t x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (m : ℕ) :
    n R m (t + x) ≤ n R m t + x := by
  rw [n_add]
  have := mul_le_mul_of_nonneg_right (inverse_power_le_one hR m) hx
  simp only [div_eq_mul_inv, one_mul] at *
  nlinarith

theorem n_growth_le_inverse {R t x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x)
    {m : ℕ} (hm : 1 ≤ m) : n R m (t + x) ≤ n R m t + x / R := by
  rw [n_add]
  have := mul_le_mul_of_nonneg_right (inverse_power_le_inverse hR hm) hx
  simp only [div_eq_mul_inv, one_mul] at *
  nlinarith

theorem affine_bound {N N₀ D D₀ c α β t : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hN : N ≤ N₀ + α*t)
    (hD : D₀ + β*t ≤ D) (hbase : N₀ ≤ c*D₀) (hslope : α ≤ c*β) :
    N ≤ c*D := by
  have hm := mul_le_mul_of_nonneg_right hslope ht
  have hd := mul_le_mul_of_nonneg_left hD hc
  nlinarith

theorem interruption_start_lt_T {R t u : ℝ} (hR : 1 < R)
    (htu : t ≤ u) (hu : u < q R t) : t < T R := by
  have hp : 0 < R := by linarith
  have hr : 0 < R - 1 := by linarith
  have ht : t < q R t := lt_of_le_of_lt htu hu
  unfold q at ht
  have he : t + 1 < (t + 2) / R := by linarith
  have hm := (lt_div_iff₀ hp).mp he
  unfold T
  apply (lt_div_iff₀ hr).mpr
  nlinarith

theorem interruption_time_lt_T {R t u : ℝ} (hR : 1 < R)
    (htu : t ≤ u) (hu : u < q R t) : u < T R := by
  have hp : 0 < R := by linarith
  have ht := interruption_start_lt_T hR htu hu
  have hm := q_strictMono hp ht
  rw [q_fixed (ne_of_gt hp) (ne_of_gt hR)] at hm
  exact hu.trans hm

theorem cutoff_before_completion {R t : ℝ} (hR : 1 < R) (ht : 0 ≤ t) :
    q R t < t+1 := by
  have hp : 0 < R := by linarith
  have h : (t+2)/R < t+2 := (div_lt_iff₀ hp).2 (by nlinarith)
  unfold q
  linarith

theorem self_le_q {R t : ℝ} (hR : 1 < R) (ht : t ≤ T R) : t ≤ q R t := by
  have hp : 0 < R := by linarith
  have hr : 0 < R-1 := by linarith
  have hmul : t*(R-1) ≤ 2-R := (le_div_iff₀ hr).mp ht
  have hh : t+1 ≤ (t+2)/R := (le_div_iff₀ hp).mpr (by nlinarith)
  unfold q
  linarith

theorem n_le_T {R t : ℝ} (hR : 1 < R) (ht : t ≤ T R) (m : ℕ) : n R m t ≤ T R := by
  have hp : 0 < R := by linarith
  induction m with
  | zero => exact ht
  | succ m ih =>
    rw [n_succ]
    have hh := q_mono hp ih
    simpa [q_fixed (ne_of_gt hp) (ne_of_gt hR)] using hh

/-- Before the horizon T, allowing more cutoff iterations can only increase
the time bound. This justifies replacing an actual interruption count by
a larger bound derived from the number of jobs. -/
theorem n_count_mono {R t : ℝ} (hR : 1 < R) (ht : t ≤ T R) :
    Monotone (fun m => n R m t) := by
  apply monotone_nat_of_le_succ
  intro m
  exact self_le_q hR (n_le_T hR ht m)

end RW1274
