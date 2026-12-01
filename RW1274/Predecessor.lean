import RW1274.ExecutionEvents

/-! # Non-idling and the attempt immediately preceding a start

The non-idling rule speaks about processing at each real time, not about
adjacent list entries. `predecessor_at_start` derives the missing adjacency:
take the latest earlier ending attempt and rule out a gap by non-idling.
This lets later proofs inspect actual predecessors without assuming a
particular event enumeration.
-/

noncomputable section

namespace RW1274

variable {J : Type*} {I : Input J} {R D : ℝ}

theorem Execution.earlier_end_le {E : Execution I R D} {a b : Attempt J}
    (ha : a ∈ E.attempts) (hb : b ∈ E.attempts) (hs : a.start < b.start) :
    a.finish ≤ b.start := by
  have hn : a ≠ b := by intro h; subst b; exact lt_irrefl _ hs
  rcases pairwise_either E.chronological ha hb hn with h | h
  · exact h
  · have := (E.duration b hb).1
    linarith

/-- A waiting job and non-idling force a predecessor ending exactly at the
new start. Finiteness of the execution excludes an accumulation of attempts. -/
theorem Execution.predecessor_at_start {E : Execution I R D} {b : Attempt J}
    (hb : b ∈ E.attempts) {j : J} (hr : I.release j < b.start)
    (hu : b.start < E.finish j) :
    ∃ a ∈ E.attempts, a.finish = b.start := by
  classical
  let S : Finset (Attempt J) := E.attempts.toFinset.filter (fun a => a.finish ≤ b.start)
  have hSmem (a : Attempt J) : a ∈ S ↔ a ∈ E.attempts ∧ a.finish ≤ b.start := by
    simp [S]
  obtain ⟨a₀, ha₀, hs₀, he₀⟩ := E.nonidle j (I.release j) (le_refl _)
    (hr.trans hu)
  have hp₀ : a₀.finish ≤ b.start := E.earlier_end_le ha₀ hb (hs₀.trans_lt hr)
  have hS : S.Nonempty := ⟨a₀, (hSmem a₀).2 ⟨ha₀, hp₀⟩⟩
  -- Take the latest attempt ending no later than the new start.
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image Attempt.finish hS
  obtain ⟨hamem, haf⟩ := (hSmem a).1 ha
  refine ⟨a, hamem, ?_⟩
  by_contra hne
  have halt : a.finish < b.start := lt_of_le_of_ne haf hne
  -- If a gap remained, a time strictly inside it would still have pending
  -- work. Non-idling would give an even later preceding attempt.
  let t : ℝ := (max (I.release j) a.finish + b.start)/2
  have hmaxlt : max (I.release j) a.finish < b.start := max_lt hr halt
  have hrt : I.release j ≤ t := by
    dsimp [t]
    have := le_max_left (I.release j) a.finish
    linarith
  have hat : a.finish < t := by
    dsimp [t]
    have := le_max_right (I.release j) a.finish
    linarith
  have hts : t < b.start := by dsimp [t]; linarith
  obtain ⟨c, hc, hcs, hce⟩ := E.nonidle j t hrt (hts.trans hu)
  have hcf : c.finish ≤ b.start := E.earlier_end_le hc hb (hcs.trans_lt hts)
  have hcm := hmax c ((hSmem c).2 ⟨hc, hcf⟩)
  linarith

end RW1274
