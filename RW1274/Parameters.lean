import RW1274.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact parameters and certified rational enclosures

The intermediate value theorem supplies the algebraic parameters. The
enclosures are proved with rational arithmetic, not floating-point tests.

`Parameters` specifies exact real numbers by polynomial equations and
rational enclosures. `Rlo`, `Rhi`, `Dlo`, and `Dhi` are certified bounds,
not values substituted for the algorithm's parameters. The same `p.R`
and `p.D` are carried through every execution and competitive theorem.
Here and throughout the proof, `p : Parameters` is a parameter record;
it should not be confused with the paper's last completed job p.
-/

noncomputable section

namespace RW1274

/-- Equation defining the exact ratio R; equivalently, the six-job final
chain satisfies `n R 4 0 = 6 * (R - 1)` (proved in `Arithmetic.lean`). -/
def polynomial (x : ℝ) : ℝ := 6*x^5 - 5*x^4 - x^3 - x^2 - x - 2

def Rlo : ℝ := 12739858 / 10000000
def Rhi : ℝ := 12739859 / 10000000
def Dlo : ℝ := 10756502 / 10000000
def Dhi : ℝ := 10756504 / 10000000

/-- Exact algorithm parameters with certified enclosures. `D` is Delta;
the enclosures select the relevant positive roots and support rational
comparisons in non-tight cases. -/
structure Parameters where
  R : ℝ
  D : ℝ
  R_lower : Rlo ≤ R
  R_upper : R ≤ Rhi
  root : polynomial R = 0
  D_lower : Dlo ≤ D
  D_upper : D ≤ Dhi
  fourth : D ^ 4 = (3 + 3 / R) / 4

/-- First locate a root R by the intermediate value theorem, then locate
a positive D with the required fourth power. All endpoint signs are
proved by exact rational arithmetic. -/
theorem parameters_exist : Nonempty Parameters := by
  have hab : Rlo ≤ Rhi := by norm_num [Rlo, Rhi]
  have hc : ContinuousOn polynomial (Set.Icc Rlo Rhi) := by
    apply Continuous.continuousOn
    unfold polynomial
    fun_prop
  have hv : (0 : ℝ) ∈ Set.Icc (polynomial Rlo) (polynomial Rhi) := by
    norm_num [polynomial, Rlo, Rhi]
  -- The polynomial changes sign on the certified R interval.
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc hab hc hv
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num [Rlo]) hr.1
  have hlo : 3 / Rhi ≤ 3 / r := by
    exact div_le_div_of_nonneg_left (by norm_num) hrpos hr.2
  have hhi : 3 / r ≤ 3 / Rlo := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num [Rlo]) hr.1
  have hdv : (3 + 3 / r) / 4 ∈ Set.Icc (Dlo ^ 4) (Dhi ^ 4) := by
    constructor
    · have : Dlo ^ 4 ≤ (3 + 3 / Rhi) / 4 := by norm_num [Dlo, Rhi]
      linarith
    · have : (3 + 3 / Rlo) / 4 ≤ Dhi ^ 4 := by norm_num [Dhi, Rlo]
      linarith
  have hdc : ContinuousOn (fun x : ℝ => x ^ 4) (Set.Icc Dlo Dhi) := by fun_prop
  -- The desired fourth power lies between Dlo^4 and Dhi^4.
  obtain ⟨d, hd, hfourth⟩ :=
    intermediate_value_Icc (show Dlo ≤ Dhi by norm_num [Dlo, Dhi]) hdc hdv
  exact ⟨⟨r, d, hr.1, hr.2, hroot, hd.1, hd.2, hfourth⟩⟩

/-- Fix one pair whose existence was proved above. The main theorem works
for every record satisfying `Parameters`, so this choice is optional. -/
noncomputable def parameters : Parameters := Classical.choice parameters_exist

namespace Parameters

variable (p : Parameters)

theorem R_pos : 0 < p.R := lt_of_lt_of_le (by norm_num [Rlo]) p.R_lower
theorem R_gt_one : 1 < p.R := lt_of_lt_of_le (by norm_num [Rlo]) p.R_lower
theorem R_lt_two : p.R < 2 := lt_of_le_of_lt p.R_upper (by norm_num [Rhi])
theorem D_gt_one : 1 < p.D := lt_of_lt_of_le (by norm_num [Dlo]) p.D_lower
theorem D_pos : 0 < p.D := lt_trans (by norm_num) p.D_gt_one

theorem T_pos : 0 < T p.R := by
  unfold T
  exact div_pos (by linarith [p.R_lt_two]) (by linarith [p.R_gt_one])

theorem T_lt_three : T p.R < 3 := by
  unfold T
  apply (div_lt_iff₀ (show 0 < p.R - 1 by linarith [p.R_gt_one])).2
  have := p.R_lower
  norm_num [Rlo] at this
  linarith

theorem T_lt_ten_mul : T p.R < 10 * (p.R - 1) := by
  unfold T
  apply (div_lt_iff₀ (show 0 < p.R - 1 by linarith [p.R_gt_one])).2
  have hr := p.R_lower
  norm_num [Rlo] at hr
  nlinarith [sq_nonneg (p.R - Rlo)]

/-- Combine the counterexample lower bound k*(R-1) < s with s < T
to obtain the finite range k <= 9 used in the numerical case checks. -/
theorem nine_jobs {k : ℕ} {s : ℝ}
    (hks : (k : ℝ) * (p.R - 1) < s) (hs : s < T p.R) : k ≤ 9 := by
  by_contra hk
  have hk10 : 10 ≤ k := by omega
  have hkreal : (10 : ℝ) ≤ k := by exact_mod_cast hk10
  have hmul := mul_le_mul_of_nonneg_right hkreal (le_of_lt (sub_pos.mpr p.R_gt_one))
  linarith [p.T_lt_ten_mul]

theorem D_cube_lt_R : p.D ^ 3 < p.R := by
  have hp := p.D_pos
  have hd : p.D ^ 3 ≤ Dhi ^ 3 := pow_le_pow_left₀ hp.le p.D_upper 3
  have hc : Dhi ^ 3 < Rlo := by norm_num [Dhi, Rlo]
  exact lt_of_le_of_lt hd (hc.trans_le p.R_lower)

theorem q_zero_pos : 0 < q p.R 0 := by
  unfold q
  have : (1 : ℝ) < 2 / p.R := (lt_div_iff₀ p.R_pos).2 (by linarith [p.R_lt_two])
  linarith

end Parameters

end RW1274
