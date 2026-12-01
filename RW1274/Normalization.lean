import RW1274.MaximalBlock

/-! # Exact weight normalisation preserves the algorithm and feasibility

All structural arguments use a critical job z of weight 1. Dividing
every weight by its positive weight preserves the execution rules and
scales the offline objective by the same factor. The last theorem reverses
this normalization and bounds every job via a maximum-cost job.
`NormalizedUpperBound` and `UpperBound` are abbreviations for propositions,
not additional scheduling assumptions.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

/-- Divide every weight by the positive weight of z; release times stay fixed. -/
def Input.normalized (I : Input J) (z : J) : Input J where
  release := I.release
  weight := fun j => I.weight j / I.weight z
  release_nonneg := I.release_nonneg
  weight_pos := fun j => div_pos (I.weight_pos j) (I.weight_pos z)

theorem Input.normalized_weight_self (I : Input J) (z : J) :
    (I.normalized z).weight z = 1 := div_self (ne_of_gt (I.weight_pos z))

/-- The same attempt trace satisfies RW's rules after weight scaling,
because all scheduling comparisons are homogeneous in the weights. -/
def Execution.normalized (E : Execution I R D) (z : J) :
    Execution (I.normalized z) R D where
  attempts := E.attempts
  finish := E.finish
  duration := E.duration
  released := E.released
  chronological := E.chronological
  final_attempt := E.final_attempt
  completed_exact := E.completed_exact
  no_work_after_finish := E.no_work_after_finish
  heaviest_start := by
    intro a ha j hr hf
    exact div_le_div_of_nonneg_right (E.heaviest_start a ha j hr hf) (I.weight_pos z).le
  nonidle := E.nonidle
  start_reason := E.start_reason
  interruption := by
    intro a ha hshort
    obtain ⟨hq, b, hb, hbs, hbr, hbw⟩ := E.interruption a ha hshort
    refine ⟨hq, b, hb, hbs, hbr, ?_⟩
    change D * (I.weight a.job / I.weight z) < I.weight b.job / I.weight z
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right (I.weight_pos z)).2 hbw
  no_missed_interruption := by
    intro a ha j hs he hq
    change I.weight j / I.weight z ≤ D * (I.weight a.job / I.weight z)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (E.no_missed_interruption a ha j hs he hq)
      (I.weight_pos z).le

def OfflineSchedule.normalized (O : OfflineSchedule I) (z : J) :
    OfflineSchedule (I.normalized z) where
  finish := O.finish
  released := O.released
  separated := O.separated

theorem OfflineSchedule.normalized_cost (O : OfflineSchedule I) {V : ℝ}
    (hV : O.CostAtMost V) (z : J) : (O.normalized z).CostAtMost (V/I.weight z) := by
  intro j
  change (I.weight j/I.weight z)*O.finish j ≤ V/I.weight z
  calc
    (I.weight j/I.weight z)*O.finish j = (I.weight j*O.finish j)/I.weight z := by ring
    _ ≤ V/I.weight z := div_le_div_of_nonneg_right (hV j) (I.weight_pos z).le

theorem Execution.normalized_critical (E : Execution I R D) {z : J}
    (hz : E.Critical z) : (E.normalized z).Critical z := by
  intro j
  change (I.weight j/I.weight z)*E.finish j ≤ (I.weight z/I.weight z)*E.finish z
  calc
    (I.weight j/I.weight z)*E.finish j = (I.weight j*E.finish j)/I.weight z := by ring
    _ ≤ (I.weight z*E.finish z)/I.weight z :=
      div_le_div_of_nonneg_right (hz j) (I.weight_pos z).le
    _ = (I.weight z/I.weight z)*E.finish z := by ring

/-- Target for a critical job of weight 1, so its weighted cost is simply
its completion time. `Assembly.lean` proves this statement by contradiction. -/
def NormalizedUpperBound (p : Parameters) : Prop :=
  ∀ (N : ℕ) (I : Input (Fin N)) (E : Execution I p.R p.D)
    (O : OfflineSchedule I) (V : ℝ) (z : Fin N),
    O.CostAtMost V → E.Critical z → I.weight z = 1 → E.finish z ≤ p.R*V

/-- Exact competitive bound for every job, every finite input, every
admissible execution, and every feasible offline schedule of cost at most V. -/
def UpperBound (p : Parameters) : Prop :=
  ∀ (N : ℕ) (I : Input (Fin N)) (E : Execution I p.R p.D)
    (O : OfflineSchedule I) (V : ℝ),
    O.CostAtMost V → ∀ j, I.weight j * E.finish j ≤ p.R*V

/-- Reduce the general objective to a unit-weight critical job, apply the
normalized theorem, and multiply back. Criticality then bounds every job. -/
theorem upperBound_of_normalized (p : Parameters) (h : NormalizedUpperBound p) :
    UpperBound p := by
  intro N I E O V hV j
  let : Nonempty (Fin N) := ⟨j⟩
  -- Choose a maximum-cost job; proving its bound suffices for every job.
  obtain ⟨z, hz⟩ := E.exists_critical
  -- Apply the structural theorem after dividing weights and V by w_z.
  have hn := h N (I.normalized z) (E.normalized z) (O.normalized z)
    (V/I.weight z) z (O.normalized_cost hV z) (E.normalized_critical hz)
    (I.normalized_weight_self z)
  change E.finish z ≤ p.R*(V/I.weight z) at hn
  -- Multiply by w_z again, then use criticality to recover the requested job bound.
  have hm := mul_le_mul_of_nonneg_right hn (I.weight_pos z).le
  have he : (p.R*(V/I.weight z))*I.weight z = p.R*V := by
    field_simp [ne_of_gt (I.weight_pos z)]
  rw [he] at hm
  exact (hz j).trans (by nlinarith)

end RW1274
