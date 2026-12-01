import RW1274.Block
import RW1274.Arrival

/-! # Extracting the suffix after the last lighter job

The job in `zeroAttempt` is the paper's job 0, namely the last job of
weight below 1 in a block ending at the unit-weight job z. Its `tail`
contains all subsequent block jobs and has weights at least 1. This tail
is itself a block, but need not be maximal. Its existence is the entry
point to the proof of Property 1.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ} {E : Execution I R D} {z : J}

/-- Keep only the final attempts strictly after position i in the block. -/
def Block.after (B : Block E z) (i : Fin B.size) (hi : i.val+1 < B.size) :
    Block E z where
  size := B.size-(i.val+1)
  size_pos := by omega
  start := B.start+i.val+1
  start_nonneg := by have := B.start_nonneg; positivity
  job j := B.job ⟨i.val+1+j.val, by omega⟩
  injective := by
    intro j k h
    have hh := congrArg Fin.val (B.injective h)
    apply Fin.ext
    dsimp at hh
    omega
  timing := by
    intro j
    have hh := B.timing ⟨i.val+1+j.val, by omega⟩
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hh
  last_finish := by
    have hn : i.val+1+(B.size-(i.val+1)) = B.size := by omega
    have hr : (i.val : ℝ)+1+(B.size-(i.val+1) : ℕ) = B.size := by
      exact_mod_cast hn
    linarith [B.last_finish]

/-- Job 0's final attempt followed by a nonempty heavy tail ending at z.
The weight threshold 1 is the normalization used in Property 1. -/
structure LightSuffix (E : Execution I R D) (z : J) where
  zeroAttempt : Attempt J
  zero_mem : zeroAttempt ∈ E.attempts
  zero_complete : zeroAttempt.Complete
  zero_light : I.weight zeroAttempt.job < 1
  tail : Block E z
  joined : tail.start = zeroAttempt.finish
  tail_heavy : ∀ j ∈ tail.jobs, 1 ≤ I.weight j

/-- Choose the last position of weight below 1. It cannot be z, so the
following nonempty tail has only jobs of weight at least 1. -/
theorem Block.exists_light_suffix (B : Block E z) (hwz : I.weight z = 1)
    (hl : ¬∀ j ∈ B.jobs, 1 ≤ I.weight j) : Nonempty (LightSuffix E z) := by
  classical
  let L := Finset.univ.filter (fun i : Fin B.size => I.weight (B.job i) < 1)
  have hL : L.Nonempty := by
    push Not at hl
    obtain ⟨j, hj, hwj⟩ := hl
    obtain ⟨i, rfl⟩ := B.mem_jobs.mp hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩⟩
  -- The largest light position is job 0. Every later block position is heavy.
  obtain ⟨i, hi, hmax⟩ := L.exists_max_image Fin.val hL
  have hwi : I.weight (B.job i) < 1 := (Finset.mem_filter.mp hi).2
  have hilast : i.val+1 < B.size := by
    by_contra hn
    have hh : i.val+1 = B.size := by omega
    have hhR : (i.val : ℝ)+1 = B.size := by exact_mod_cast hh
    have hiz : B.job i = z := E.finish_injective (by linarith [B.timing i, B.last_finish])
    rw [hiz, hwz] at hwi
    exact lt_irrefl _ hwi
  obtain ⟨a, ha, haj, hac, has, haf⟩ := B.attempt_for i
  refine ⟨{
    zeroAttempt := a
    zero_mem := ha
    zero_complete := hac
    zero_light := by simpa [haj] using hwi
    tail := B.after i hilast
    joined := haf.symm
    tail_heavy := ?_
  }⟩
  intro j hj
  obtain ⟨u, rfl⟩ := (B.after i hilast).mem_jobs.mp hj
  by_contra hn
  let v : Fin B.size := ⟨i.val+1+u.val, by have := u.isLt; dsimp [Block.after] at this; omega⟩
  have hwv : I.weight (B.job v) < 1 := lt_of_not_ge hn
  have hvm : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
  have hh := hmax v hvm
  dsimp [v] at hh
  omega

namespace LightSuffix

variable (L : LightSuffix E z)

theorem zero_finish : E.finish L.zeroAttempt.job = L.zeroAttempt.finish :=
  (E.completed_exact L.zeroAttempt L.zero_mem L.zero_complete).symm

theorem zero_not_tail : L.zeroAttempt.job ∉ L.tail.jobs := by
  intro h
  linarith [L.tail_heavy _ h, L.zero_light]

theorem tail_unfinished {j : J} (hj : j ∈ L.tail.jobs) :
    L.zeroAttempt.finish < E.finish j := by
  obtain ⟨i, rfl⟩ := L.tail.mem_jobs.mp hj
  have ht := L.tail.timing i
  have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  linarith [L.joined]

/-- Tail jobs are heavier and still unfinished when job 0 starts, so
heaviest-start implies they were released strictly later. -/
theorem tail_released_after {j : J} (hj : j ∈ L.tail.jobs) :
    L.zeroAttempt.start < I.release j := by
  apply E.heavier_pending_released_after_start L.zero_mem
  · linarith [L.tail_heavy _ hj, L.zero_light]
  · exact (E.duration _ L.zero_mem).1.trans (L.tail_unfinished hj)

/-- The cost at z is the start of job 0 plus its unit attempt and all
consecutive unit attempts in the tail. -/
theorem critical_time : E.finish z = L.zeroAttempt.start+L.tail.size+1 := by
  have hc := L.zero_complete
  unfold Attempt.Complete at hc
  linarith [L.tail.last_finish, L.joined]

end LightSuffix

end RW1274
