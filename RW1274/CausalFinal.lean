import RW1274.Final
import RW1274.TraceCausality

/-! Causality, attempt count and the competitive bound for the constructed RW execution. -/
noncomputable section
namespace RW1274
open TraceConstruction

def rwExecution (p : Parameters) {N : ℕ} (I : Input (Fin N)) : Execution I p.R p.D :=
  causalExecution I p.R p.D p.D_gt_one.le

theorem rwExecution_length (p : Parameters) {N : ℕ} (I : Input (Fin N)) :
    (rwExecution p I).attempts.length ≤ 2 * N :=
  causalExecution_length I p.R p.D p.D_gt_one.le

/-- The observed RW trace depends only on the jobs released through H.
The inputs can have different total numbers of jobs, including zero.
The observations retain each job's numeric label and all visible times. -/
theorem rwExecution_prefix (p : Parameters) {N M : ℕ}
    (I : Input (Fin N)) (K : Input (Fin M)) (H : ℝ)
    (h : arrivalsThrough H I = arrivalsThrough H K) :
    observeLabels H (rwExecution p I).attempts = observeLabels H (rwExecution p K).attempts :=
  causalExecution_prefix I K p.R p.D H p.D_gt_one.le h

theorem causal_weighted_completion_bound (p : Parameters) {N : ℕ}
    (I : Input (Fin N)) (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V) (j : Fin N) :
    I.weight j * (rwExecution p I).finish j ≤ p.R * V :=
  weighted_completion_bound p I (rwExecution p I) O hV j

end RW1274
