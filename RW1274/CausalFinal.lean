import RW1274.Final
import RW1274.TraceCausality

/-! The competitive bound for the constructed causal execution, rather
than an externally supplied declarative trace. -/
noncomputable section
namespace RW1274
open TraceConstruction

def rwExecution (p : Parameters) {N : ℕ} (I : Input (Fin N)) : Execution I p.R p.D :=
  causalExecution I p.R p.D p.D_gt_one.le

theorem rwExecution_length (p : Parameters) {N : ℕ} (I : Input (Fin N)) :
    (rwExecution p I).attempts.length ≤ 2 * N :=
  causalExecution_length I p.R p.D p.D_gt_one.le

theorem rwExecution_prefix (p : Parameters) {N : ℕ} (I K : Input (Fin N)) (H : ℝ)
    (h : AgreeThrough I K Finset.univ Finset.univ H) :
    observe H (rwExecution p I).attempts = observe H (rwExecution p K).attempts :=
  causalExecution_prefix I K p.R p.D H p.D_gt_one.le h

theorem causal_weighted_completion_bound (p : Parameters) {N : ℕ}
    (I : Input (Fin N)) (O : OfflineSchedule I) {V : ℝ} (hV : O.CostAtMost V) (j : Fin N) :
    I.weight j * (rwExecution p I).finish j ≤ p.R * V :=
  weighted_completion_bound p I (rwExecution p I) O hV j

#print axioms TraceConstruction.execution_exists
#print axioms TraceConstruction.Run.prefix
#print axioms causal_weighted_completion_bound

end RW1274
