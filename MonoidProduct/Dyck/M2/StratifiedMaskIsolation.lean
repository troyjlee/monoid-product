import MonoidProduct.Dyck.M2.StratifiedMask

set_option linter.style.header false

/-!
# Finite stratified-mask isolation and volume tails

Pairwise independence across distinct blocks, and impossibility of selecting
two sites from one block, suffice for the isolation lower bound. No reset
rank oracle and no conditional volume expectation are used.
-/

namespace MonoidProduct.M2
open scoped BigOperators

/-- A mask selects a specified reset and no other reset from the finite set. -/
def StratifiedMask.Isolates {k b : ℕ} (σ : StratifiedMask k b)
    (R : Finset (StratifiedSite k b)) (e : StratifiedSite k b) : Prop :=
  σ.Selects e ∧ ∀ f ∈ R, σ.Selects f → f = e

instance {k b : ℕ} (σ : StratifiedMask k b)
    (R : Finset (StratifiedSite k b)) (e : StratifiedSite k b) :
    Decidable (σ.Isolates R e) :=
  inferInstanceAs (Decidable (σ.Selects e ∧ ∀ f ∈ R, σ.Selects f → f = e))

/-- Pointwise union-bound subtraction for isolation of a specified site. -/
theorem stratified_isolation_indicator_lower {k b : ℕ}
    (σ : StratifiedMask k b) (R : Finset (StratifiedSite k b)) (e : StratifiedSite k b) :
    (if σ.Selects e then (1 : ℝ) else 0) -
      (∑ f ∈ R.erase e, if σ.Selects e ∧ σ.Selects f then (1 : ℝ) else 0) ≤
        if σ.Isolates R e then (1 : ℝ) else 0 := by
  classical
  have hnonneg : 0 ≤ ∑ f ∈ R.erase e,
      if σ.Selects e ∧ σ.Selects f then (1 : ℝ) else 0 := by positivity
  by_cases he : σ.Selects e
  · by_cases hi : σ.Isolates R e
    · simp only [he, hi, ite_true] at hnonneg ⊢
      linarith
    · have hex : ∃ f ∈ R, σ.Selects f ∧ f ≠ e := by
        by_contra hn
        apply hi
        refine ⟨he, ?_⟩
        intro f hf hsf
        by_contra hne
        exact hn ⟨f, hf, hsf, hne⟩
      obtain ⟨f, hf, hsf, hne⟩ := hex
      have hterm : (1 : ℝ) ≤ ∑ f ∈ R.erase e,
          if σ.Selects e ∧ σ.Selects f then (1 : ℝ) else 0 := by
        have h := Finset.single_le_sum
          (f := fun f => if σ.Selects e ∧ σ.Selects f then (1 : ℝ) else 0)
          (fun f (_ : f ∈ R.erase e) => by positivity)
          (Finset.mem_erase.2 ⟨hne, hf⟩)
        simpa only [he, hsf, and_self, ite_true] using h
      simp only [he, hi, ite_true, ite_false] at hterm ⊢
      linarith
  · have hi : ¬ σ.Isolates R e := fun h => he h.1
    simp [he, hi]

/-- Each reset is uniquely isolated with probability at least
`(1 - m/b)/b`. This bound is unconditional over the fresh mask. -/
theorem stratified_isolation_probability_lower {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) (e : StratifiedSite k b) :
    (1 - (R.card : ℝ) / b) / b ≤
      stratifiedAverage (fun σ => if σ.Isolates R e then 1 else 0) := by
  classical
  have hp := stratifiedAverage_mono
    (fun σ => stratified_isolation_indicator_lower σ R e)
  rw [stratifiedAverage_sub, stratifiedAverage_sum, stratified_select_probability hb] at hp
  have hsum : (∑ f ∈ R.erase e,
      stratifiedAverage (fun σ => if σ.Selects e ∧ σ.Selects f then 1 else 0)) ≤
        (R.card : ℝ) / (b : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _f ∈ R.erase e, 1 / (b : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro f hf
        exact stratified_pair_probability_le hb e f (Finset.mem_erase.1 hf).1
      _ = ((R.erase e).card : ℝ) / (b : ℝ) ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast (show (R.erase e).card ≤ R.card from Finset.card_erase_le))
        (sq_nonneg (b : ℝ))
  have he : (1 - (R.card : ℝ) / b) / b = 1 / (b : ℝ) - R.card / (b : ℝ) ^ 2 := by ring
  rw [he]
  linarith

/-- Two different resets cannot both be uniquely isolated by the same mask. -/
theorem stratified_isolation_unique {k b : ℕ} (σ : StratifiedMask k b)
    (R : Finset (StratifiedSite k b)) {e f : StratifiedSite k b}
    (hf : f ∈ R) (heiso : σ.Isolates R e) (hfiso : σ.Isolates R f) : f = e :=
  heiso.2 f hf hfiso.1

/-- A mask isolates some reset in a distinguished set, for example the central
half of the reset ranks. The distinguished set is only a mathematical event. -/
def StratifiedMask.IsolatesIn {k b : ℕ} (σ : StratifiedMask k b)
    (R C : Finset (StratifiedSite k b)) : Prop := ∃ e ∈ C, σ.Isolates R e

instance {k b : ℕ} (σ : StratifiedMask k b)
    (R C : Finset (StratifiedSite k b)) : Decidable (σ.IsolatesIn R C) :=
  inferInstanceAs (Decidable (∃ e ∈ C, σ.Isolates R e))

/-- Isolation events in a subset of the reset set are disjoint, so their
indicator sum is exactly the indicator of isolation within that subset. -/
theorem stratified_isolatesIn_indicator {k b : ℕ} (σ : StratifiedMask k b)
    (R C : Finset (StratifiedSite k b)) (hCR : C ⊆ R) :
    (∑ e ∈ C, if σ.Isolates R e then (1 : ℝ) else 0) =
      if σ.IsolatesIn R C then 1 else 0 := by
  classical
  by_cases h : σ.IsolatesIn R C
  · obtain ⟨e, he, hi⟩ := h
    have hsum : (∑ f ∈ C, if σ.Isolates R f then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single e]
      · simp only [hi, ite_true]
      · intro f hf hne
        have hn : ¬ σ.Isolates R f := fun hfiso =>
          hne (stratified_isolation_unique σ R (hCR hf) hi hfiso)
        simp only [hn, ite_false]
      · intro hn
        exact False.elim (hn he)
    rw [hsum, ite_eq_left (show σ.IsolatesIn R C from ⟨e, he, hi⟩)]
  · have hn (e : StratifiedSite k b) (he : e ∈ C) : ¬ σ.Isolates R e :=
      fun hi => h ⟨e, he, hi⟩
    rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun e he => ite_eq_right (hn e he))

/-- A central subset of `c` resets is uniquely isolated with probability at
least `(c/b)(1-m/b)`, with no assumption that resets occupy different blocks. -/
theorem stratified_isolatesIn_probability_lower {k b : ℕ} (hb : 0 < b)
    (R C : Finset (StratifiedSite k b)) (hCR : C ⊆ R) :
    ((C.card : ℝ) / b) * (1 - (R.card : ℝ) / b) ≤
      stratifiedAverage (fun σ => if σ.IsolatesIn R C then 1 else 0) := by
  classical
  simp_rw [← stratified_isolatesIn_indicator _ R C hCR]
  rw [stratifiedAverage_sum]
  calc
    _ = ∑ _e ∈ C, (1 - (R.card : ℝ) / b) / b := by simp; ring
    _ ≤ _ := Finset.sum_le_sum (fun e _ => stratified_isolation_probability_lower hb R e)

/-- In particular, the probability of isolating any reset is at least
`μ(1-μ)` for `μ=m/b`. -/
theorem stratified_any_isolation_probability_lower {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) :
    ((R.card : ℝ) / b) * (1 - (R.card : ℝ) / b) ≤
      stratifiedAverage (fun σ => if σ.IsolatesIn R R then 1 else 0) :=
  stratified_isolatesIn_probability_lower hb R R (fun _ h => h)

/-- Markov's inequality for the actual finite fresh-mask average, with no
conditioning on any isolation or previous algorithmic event. -/
theorem stratified_markov {k b : ℕ} (V : StratifiedMask k b → ℝ)
    (hV : ∀ σ, 0 ≤ V σ) (W : ℝ) (hW : 0 < W) :
    stratifiedAverage (fun σ => if W < V σ then 1 else 0) ≤
      stratifiedAverage V / W := by
  classical
  have hp : ∀ σ, W * (if W < V σ then (1 : ℝ) else 0) ≤ V σ := by
    intro σ
    split_ifs with h
    · simpa using h.le
    · simpa using hV σ
  have hm := stratifiedAverage_mono hp
  rw [stratifiedAverage_mul] at hm
  apply (le_div_iff₀ hW).2
  simpa only [mul_comm] using hm

/-- Bad volume and other failure events can be subtracted from a good event
without any independence assumption. -/
theorem stratified_subtract_two_bad {k b : ℕ}
    (P E F : StratifiedMask k b → Prop)
    [DecidablePred P] [DecidablePred E] [DecidablePred F] :
    stratifiedAverage (fun σ => if P σ then (1 : ℝ) else 0) -
      stratifiedAverage (fun σ => if E σ then (1 : ℝ) else 0) -
      stratifiedAverage (fun σ => if F σ then (1 : ℝ) else 0) ≤
      stratifiedAverage (fun σ => if P σ ∧ ¬ E σ ∧ ¬ F σ then 1 else 0) := by
  rw [← stratifiedAverage_sub, ← stratifiedAverage_sub]
  apply stratifiedAverage_mono
  intro σ
  by_cases hp : P σ <;> by_cases he : E σ <;> by_cases hf : F σ <;> simp [hp, he, hf]

/-- At reset density `c ≤ μ ≤ 1/2`, a distinguished set containing at least
one third of the resets is uniquely isolated with probability at least `c/6`. -/
theorem stratified_central_isolation {k b : ℕ} (hb : 0 < b)
    (R C : Finset (StratifiedSite k b)) (hCR : C ⊆ R)
    (hcentral : R.card ≤ 3 * C.card) (c : ℝ) (hc : c ≤ (R.card : ℝ) / b)
    (hmu : (R.card : ℝ) / b ≤ 1 / 2) :
    c / 6 ≤ stratifiedAverage (fun σ => if σ.IsolatesIn R C then 1 else 0) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcentral' : (R.card : ℝ) ≤ 3 * C.card := by exact_mod_cast hcentral
  have hcentralRatio : (R.card : ℝ) / b ≤ 3 * ((C.card : ℝ) / b) := by
    apply (div_le_iff₀ hb0).2
    have he : 3 * ((C.card : ℝ) / b) * b = 3 * C.card := by field_simp
    rwa [he]
  have hC0 : 0 ≤ (C.card : ℝ) / b := by positivity
  have hprod := mul_nonneg hC0 (show 0 ≤ (1 - (R.card : ℝ) / b) - 1 / 2 by linarith)
  have hp := stratified_isolatesIn_probability_lower hb R C hCR
  nlinarith

/-- Removing high-volume masks and a finder-error event preserves a fixed
central-isolation probability. The volume bound is the unconditional mean. -/
theorem stratified_central_low_volume {k b : ℕ} (hb : 0 < b)
    (R C : Finset (StratifiedSite k b)) (hCR : C ⊆ R)
    (hcentral : R.card ≤ 3 * C.card) (c : ℝ) (hc : c ≤ (R.card : ℝ) / b)
    (hmu : (R.card : ℝ) / b ≤ 1 / 2)
    (V : StratifiedMask k b → ℝ) (hV : ∀ σ, 0 ≤ V σ)
    (W ε : ℝ) (hW : 0 < W) (hmean : stratifiedAverage V / W ≤ ε)
    (E : StratifiedMask k b → Prop) [DecidablePred E]
    (herror : stratifiedAverage (fun σ => if E σ then (1 : ℝ) else 0) ≤ ε) :
    c / 6 - 2 * ε ≤ stratifiedAverage
      (fun σ => if σ.IsolatesIn R C ∧ V σ ≤ W ∧ ¬ E σ then 1 else 0) := by
  classical
  have hcentralProb := stratified_central_isolation hb R C hCR hcentral c hc hmu
  have htail := (stratified_markov V hV W hW).trans hmean
  have hsub := stratified_subtract_two_bad (fun σ => σ.IsolatesIn R C)
    (fun σ => W < V σ) E
  simp only [not_lt] at hsub
  linarith

end MonoidProduct.M2
