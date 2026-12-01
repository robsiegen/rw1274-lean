import RW1274.Offline
import RW1274.Arithmetic

/-!
# Critical blocks and unfinished jobs

`Block` specifies consecutive final unit attempts ending at the critical
job's completion. It does not assume that the critical job is lightest,
that there are no earlier completions, or that any competitive bound holds.

Notation: `B.jobs` is the paper's set S, `B.size` is k, and `B.start`
is the start s_1 of the consecutive final attempts. Thus z finishes at
`B.start + B.size`. The type `Block E z` alone does not assert that z is
critical; a hypothesis `E.Critical z` supplies that when needed.
`outside_late` and `unfinished_heavy_mem` explain why sufficiently heavy
unfinished jobs cannot lie outside this block in a counterexample.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

theorem Execution.finish_injective (E : Execution I R D) : Function.Injective E.finish := by
  intro i j hij
  by_contra hn
  have h := E.finalSchedule.separated i j hn
  change E.finish i+1 ≤ E.finish j ∨ E.finish j+1 ≤ E.finish i at h
  rcases h with h | h <;> linarith

/-- A nonempty run of consecutive final unit attempts, ending at z.
The index in `job` is the online completion order, starting at zero. -/
structure Block (E : Execution I R D) (z : J) where
  size : ℕ
  size_pos : 0 < size
  start : ℝ
  start_nonneg : 0 ≤ start
  job : Fin size → J
  injective : Function.Injective job
  timing : ∀ i, E.finish (job i) = start + (i : ℕ) + 1
  last_finish : E.finish z = start + size

namespace Block

variable {E : Execution I R D} {z : J} (B : Block E z)

/-- The underlying finite job set S; `job` also retains its online order. -/
def jobs : Finset J := by
  classical
  exact Finset.univ.image B.job

theorem mem_jobs {j : J} : j ∈ B.jobs ↔ ∃ i, B.job i = j := by
  classical
  simp [jobs]

theorem card_jobs : B.jobs.card = B.size := by
  classical
  rw [jobs, Finset.card_image_of_injective _ B.injective]
  simp

theorem critical_mem : z ∈ B.jobs := by
  let i : Fin B.size := ⟨B.size-1, by have := B.size_pos; omega⟩
  apply B.mem_jobs.mpr
  refine ⟨i, E.finish_injective ?_⟩
  have hi := B.timing i
  have hn : ((B.size-1 : ℕ) : ℝ) + 1 = B.size := by
    have : B.size-1+1 = B.size := by have := B.size_pos; omega
    exact_mod_cast this
  change E.finish (B.job i) = E.finish z
  dsimp [i] at hi
  linarith [B.last_finish]

/-- Left-maximality: no completed unit job can be prepended to the block.
It does not exclude a strictly earlier completion separated from the block. -/
def Maximal : Prop := ∀ j, E.finish j ≠ B.start

/-- Recover the actual final attempt for a position in the block from
the completion-time description. -/
theorem attempt_for (i : Fin B.size) :
    ∃ a ∈ E.attempts, a.job = B.job i ∧ a.Complete ∧
      a.start = B.start + (i : ℕ) ∧ a.finish = B.start + (i : ℕ) + 1 := by
  obtain ⟨a, ha, haj, hac, haf⟩ := E.final_attempt (B.job i)
  refine ⟨a, ha, haj, hac, ?_, ?_⟩
  · have ht := B.timing i
    unfold Attempt.Complete at hac
    linarith
  · linarith [B.timing i]

/-- The block's first job starts on arrival: the alternative start reason
would be a completion at the boundary, contradicting maximality. -/
theorem first_starts_on_arrival (hmax : B.Maximal) :
    I.release (B.job ⟨0, B.size_pos⟩) = B.start := by
  obtain ⟨a, ha, haj, hac, has, haf⟩ := B.attempt_for ⟨0, B.size_pos⟩
  norm_num at has
  rcases E.start_reason a ha with h | ⟨b, hb, hbc, hbs⟩
  · simpa [haj, has] using h
  · have hbf := E.completed_exact b hb hbc
    exact False.elim (hmax b.job (by linarith))

end Block

theorem consecutive_separation_strict {s c : ℝ} (hsc : s < c) (k : ℕ)
    (hsep : ∀ i : ℕ, i < k → c+1 ≤ s+i+1 ∨ s+i+2 ≤ c) : s+k < c := by
  induction k with
  | zero => simpa using hsc
  | succ k ih =>
    have hp := ih (fun i hi => hsep i (by omega))
    have hl := hsep k (Nat.lt_succ_self k)
    simp only [Nat.cast_add, Nat.cast_one]
    rcases hl with hl | hl <;> linarith

theorem consecutive_separation {s c : ℝ} (hsc : s < c) {k : ℕ} (hk : 0 < k)
    (hsep : ∀ i : ℕ, i < k → c+1 ≤ s+i+1 ∨ s+i+2 ≤ c) : s+k+1 ≤ c := by
  have hp := consecutive_separation_strict hsc (k-1)
    (fun i hi => hsep i (by omega))
  have hl := hsep (k-1) (by omega)
  have hn : ((k-1 : ℕ) : ℝ) + 1 = k := by
    have : k-1+1 = k := by omega
    exact_mod_cast this
  rcases hl with hl | hl <;> linarith

/-- An outside job unfinished at the block start cannot finish inside its
consecutive unit intervals; it finishes at least one unit after z. -/
theorem Block.outside_late {E : Execution I R D} {z j : J} (B : Block E z)
    (hj : j ∉ B.jobs) (hu : B.start < E.finish j) : E.finish z+1 ≤ E.finish j := by
  have hs : ∀ i : ℕ, i < B.size →
      E.finish j+1 ≤ B.start+i+1 ∨ B.start+i+2 ≤ E.finish j := by
    intro i hi
    have hne : j ≠ B.job ⟨i, hi⟩ := by
      intro he
      exact hj (B.mem_jobs.mpr ⟨⟨i, hi⟩, he.symm⟩)
    have hh := E.finalSchedule.separated j (B.job ⟨i, hi⟩) hne
    change E.finish j+1 ≤ E.finish (B.job ⟨i, hi⟩) ∨
      E.finish (B.job ⟨i, hi⟩)+1 ≤ E.finish j at hh
    rw [B.timing] at hh
    rcases hh with hh | hh
    · left; exact hh
    · right; dsimp at hh; linarith
  rw [B.last_finish]
  exact consecutive_separation hu B.size_pos hs

/-- Property 5, with the precise small-completion-time hypothesis exposed. -/
theorem Block.unfinished_heavy_mem {E : Execution I R D} {z j : J} (B : Block E z)
    (hD : 0 < D) (hz : E.Critical z) (hwz : I.weight z = 1)
    (hsmall : (D-1)*E.finish z < 1)
    (hwj : 1/D ≤ I.weight j) (hu : B.start < E.finish j) : j ∈ B.jobs := by
  by_contra hj
  have hl := B.outside_late hj hu
  have hc := hz j
  rw [hwz, one_mul] at hc
  have hd := (div_le_iff₀ hD).mp hwj
  have hf := E.finish_pos j
  have hmul := mul_le_mul_of_nonneg_right hd hf.le
  have hcost := mul_le_mul_of_nonneg_right hc hD.le
  nlinarith

/-- The coarse bounds s < T and k <= 9 make `(Delta-1)*C_z < 1`.
This is the numerical prerequisite of the unfinished-job membership lemma. -/
theorem Parameters.small_critical_completion (p : Parameters) {A s : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hAs : A = s+k) (hs : s < T p.R) (hk : k ≤ 9) :
    (p.D-1)*A < 1 := by
  have hkr : (k : ℝ) ≤ 9 := by exact_mod_cast hk
  have hAu : A ≤ 1165/100 := by linarith [p.T_lt_265]
  have hDu : p.D-1 ≤ 8/100 := by
    have h := p.D_upper
    norm_num [Dhi] at h
    linarith
  have hm := mul_le_mul hDu hAu hA (show (0 : ℝ) ≤ 8/100 by norm_num)
  norm_num at hm
  linarith

end RW1274
