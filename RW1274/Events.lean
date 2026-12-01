import RW1274.Basic

/-!
# Ordered event bound (Lemma 1 of the manuscript)

Lists are stored in reverse chronological order: the head is the last event.
`Reach` records the actual admissible event times; `bound` composes their
affine upper bounds. `completionDelays` records, for each completion, the
number of subsequent interruptions. Thus the order of events is retained.

The key identity is `bound_decomposition`. An interruption applies `q`;
a completion adds one. Since `q (t + x) = q t + x/R`, a completion with
d later interruptions contributes exactly `1/R^d` to the affine bound.
Read `event_bound` and `last_interruption_bound` for the two useful forms.
The episode files obtain the corresponding bounds from distinct-job counts;
`JoinedEpisodes.stop_bound` explicitly tracks the completion between episodes.
-/

noncomputable section

namespace RW1274

inductive Event where
  | interrupt
  | complete
  deriving DecidableEq, Repr

def interruptions : List Event → ℕ
  | [] => 0
  | Event.interrupt :: es => interruptions es + 1
  | Event.complete :: es => interruptions es

def completions : List Event → ℕ
  | [] => 0
  | Event.interrupt :: es => completions es
  | Event.complete :: es => completions es + 1

/-- Compose event-time upper bounds in chronological order, although the
list is stored backwards: q for an interruption and +1 for a completion. -/
def bound (R a : ℝ) : List Event → ℝ
  | [] => a
  | Event.interrupt :: es => q R (bound R a es)
  | Event.complete :: es => bound R a es + 1

/-- The part of the affine bound contributed by completions. Later
interruptions divide all previously accumulated credit by R. -/
def credit (R : ℝ) : List Event → ℝ
  | [] => 0
  | Event.interrupt :: es => credit R es / R
  | Event.complete :: es => credit R es + 1

/-- For each completion, record how many interruptions follow it.
The resulting list, like the event list, is in reverse chronological order. -/
def completionDelays : List Event → List ℕ
  | [] => []
  | Event.interrupt :: es => (completionDelays es).map (· + 1)
  | Event.complete :: es => 0 :: completionDelays es

/-- A sequence of actual event times, excluding an event at the initial time.
Completion bounds allow the interval to begin inside an existing attempt. -/
inductive Reach (R a : ℝ) : List Event → ℝ → Prop where
  | initial : Reach R a [] a
  | complete {es t u} : Reach R a es t → t ≤ u → u ≤ t + 1 →
      Reach R a (Event.complete :: es) u
  | interrupt {es t u} : Reach R a es t → t ≤ u → u < q R t →
      Reach R a (Event.interrupt :: es) u

theorem reach_le_bound {R a t : ℝ} {es : List Event} (hR : 0 < R)
    (h : Reach R a es t) : t ≤ bound R a es := by
  induction h with
  | initial => exact le_refl _
  | complete h htu hu ih => exact hu.trans (add_le_add_left ih 1)
  | interrupt h htu hu ih => exact (hu.trans_le (q_mono hR ih)).le

theorem reach_lt_bound {R a t : ℝ} {es : List Event} (hR : 0 < R)
    (h : Reach R a es t) (hi : 0 < interruptions es) : t < bound R a es := by
  induction h with
  | initial => simp [interruptions] at hi
  | complete h htu hu ih =>
    exact hu.trans_lt (add_lt_add_left (ih hi) 1)
  | interrupt h htu hu ih =>
    exact hu.trans_le (q_mono hR (reach_le_bound hR h))

/-- Separate the repeated-cutoff term from the contributions of completions. -/
theorem bound_decomposition (R a : ℝ) (es : List Event) :
    bound R a es = n R (interruptions es) a + credit R es := by
  induction es with
  | nil => simp [bound, interruptions, credit]
  | cons e es ih =>
    cases e with
    | interrupt => simp [bound, interruptions, credit, ih, q_add]
    | complete => simp [bound, interruptions, credit, ih]; ring

/-- A completion followed by d interruptions contributes `1/R^d`.
This identity keeps the order information needed for the event lemma. -/
theorem credit_eq_sum (R : ℝ) (es : List Event) :
    credit R es = ((completionDelays es).map (fun d => 1 / R ^ d)).sum := by
  induction es with
  | nil => simp [credit, completionDelays]
  | cons e es ih =>
    cases e with
    | interrupt =>
      have hs (ds : List ℕ) :
          ((ds.map (fun d => 1 / R ^ d)).sum) / R =
            (ds.map (fun d => (1 / R ^ d) / R)).sum := by
        induction ds with
        | nil => simp
        | cons d ds ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
      simp only [credit, completionDelays, ih, List.map_map, Function.comp_def,
        pow_succ, ← div_div]
      exact hs _
    | complete => simp [credit, completionDelays, ih, add_comm]

theorem completionDelays_length (es : List Event) :
    (completionDelays es).length = completions es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [completionDelays, completions, ih]

/-- The exact order-sensitive bound from the manuscript. -/
theorem event_bound {R a t : ℝ} {es : List Event} (hR : 0 < R)
    (h : Reach R a es t) :
    t ≤ n R (interruptions es) a +
      ((completionDelays es).map (fun d => 1 / R ^ d)).sum := by
  simpa [bound_decomposition, credit_eq_sum] using reach_le_bound hR h

/-- Any actual interruption makes the affine upper bound strict, because
the algorithm's cutoff test uses < rather than <=. -/
theorem event_bound_strict {R a t : ℝ} {es : List Event} (hR : 0 < R)
    (h : Reach R a es t) (hi : 0 < interruptions es) :
    t < n R (interruptions es) a +
      ((completionDelays es).map (fun d => 1 / R ^ d)).sum := by
  simpa [bound_decomposition, credit_eq_sum] using reach_lt_bound hR h hi

theorem credit_nonneg {R : ℝ} (hR : 0 < R) (es : List Event) : 0 ≤ credit R es := by
  induction es with
  | nil => simp [credit]
  | cons e es ih => cases e <;> simp only [credit] <;> positivity

theorem credit_le_completions {R : ℝ} (hR : 1 ≤ R) (es : List Event) :
    credit R es ≤ completions es := by
  induction es with
  | nil => simp [credit, completions]
  | cons e es ih =>
    cases e with
    | complete => simpa [credit, completions] using add_le_add_left ih 1
    | interrupt =>
      simp only [credit, completions]
      apply (div_le_iff₀ (show 0 < R by linarith)).2
      have hnonneg : (0 : ℝ) ≤ completions es := Nat.cast_nonneg _
      nlinarith

theorem credit_zero_of_no_completions {R : ℝ} (hR : 1 ≤ R) {es : List Event}
    (hc : completions es = 0) : credit R es = 0 := by
  have h := credit_le_completions hR es
  rw [hc, Nat.cast_zero] at h
  exact le_antisymm h (credit_nonneg (by linarith) es)

/-- Without completions the credit vanishes, leaving only iterates of q. -/
theorem no_completion_bound {R a t : ℝ} {es : List Event} (hR : 1 ≤ R)
    (h : Reach R a es t) (hc : completions es = 0) : t ≤ n R (interruptions es) a := by
  have hb := reach_le_bound (show 0 < R by linarith) h
  rw [bound_decomposition, credit_zero_of_no_completions hR hc, add_zero] at hb
  exact hb

/-- If the last event is an interruption, every earlier completion has
at least one subsequent interruption. Its contribution is at most `1/R`.
No assumption about the order of the other events is needed. -/
theorem last_interruption_bound {R a t : ℝ} {es : List Event} (hR : 1 ≤ R)
    (h : Reach R a (Event.interrupt :: es) t) :
    t < n R (interruptions es+1) a + (completions es : ℝ) / R := by
  have hr : 0 < R := by linarith
  have hb := reach_lt_bound hr h (by simp [interruptions])
  rw [bound_decomposition] at hb
  simp only [interruptions, credit] at hb
  have hc := div_le_div_of_nonneg_right (credit_le_completions hR es) hr.le
  exact hb.trans_le (add_le_add_right hc _)

/-- The frequently used one-completion specialization: regardless of the
earlier event order, the completion contributes at most 1/R. -/
theorem one_completion_before_last_interruption {R a t : ℝ} {es : List Event}
    (hR : 1 ≤ R) (h : Reach R a (Event.interrupt :: es) t)
    (hc : completions es = 1) :
    t < n R (interruptions es+1) a + 1 / R := by
  simpa [hc] using last_interruption_bound hR h

end RW1274
