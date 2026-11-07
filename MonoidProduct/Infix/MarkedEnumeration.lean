import MonoidProduct.Infix.CappedQueryVerifiedSearch
import MonoidProduct.Infix.SeparatorStructure

/-!
# Capped adaptive enumeration of distinct twos

Each round uses the concrete physical marked-search preparation, excluding all
previously collected positions. A failed search stops the enumeration. The
Boolean output flag records that a search returned no result, not a claim that
no unrecorded mark exists. All quantum output error remains explicit.
-/

namespace MonoidProduct.Infix.MarkedEnumeration

open QuantumQueryComplexity CappedQueryStopped
open scoped BigOperators

set_option linter.unusedSectionVars false

/-- An accumulated set consists only of actual occurrences of `2`. -/
def ValidSet {n : ℕ} (x : Word n) (E : Finset (Fin n)) : Prop :=
  ∀ i ∈ E, x i = 2

/-- The number of still-unrecorded occurrences of `2`. -/
def remaining {n : ℕ} (x : Word n) (E : Finset (Fin n)) : ℕ :=
  markedCount (fun i => VerifiedSearch.Indexed.excludedTwos E i (x i))

/-- Remaining plus collected marks equals the whole count, for a valid accumulated set. -/
theorem remaining_add_card {n : ℕ} {x : Word n} {E : Finset (Fin n)}
    (hE : ValidSet x E) : remaining x E + E.card = twoCount x := by
  have hsub : E ⊆ Finset.univ.filter (fun i => x i = 2) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE i hi⟩
  have he : Finset.univ.filter (fun i => VerifiedSearch.Indexed.excludedTwos E i (x i) = true) =
      (Finset.univ.filter (fun i => x i = 2)) \ E := by
    ext i
    simp [VerifiedSearch.Indexed.excludedTwos, and_comm]
  unfold remaining markedCount twoCount
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Validity is preserved when a fresh verified mark is inserted. -/
theorem validSet_insert {n : ℕ} {x : Word n} {E : Finset (Fin n)} {i : Fin n}
    (hE : ValidSet x E) (hi : x i = 2) : ValidSet x (insert i E) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hi
  · exact hE j hj

/-- One concrete search round for a fresh occurrence of `2`. -/
noncomputable def step {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) :
    Preparation (Fin n) (Fin 3) (Option (Fin n)) :=
  CappedQueryVerifiedSearch.search hn (VerifiedSearch.Indexed.excludedTwos E)

/-- Every nonzero-probability returned position is new and really contains `2`. -/
theorem step_verified {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) (x : Word n) (i : Fin n)
    (hp : (step hn E).prob x (some i) ≠ 0) : x i = 2 ∧ i ∉ E := by
  have ht : VerifiedSearch.Indexed.excludedTwos E i (x i) = true := by
    by_contra h
    have hf : VerifiedSearch.Indexed.excludedTwos E i (x i) = false :=
      Bool.eq_false_of_not_eq_true h
    exact hp (CappedQueryVerifiedSearch.search_verified hn _ x i hf)
  exact (VerifiedSearch.Indexed.excludedTwos_valid E i (x i)).mp ht

/-- Each successful round is exactly uniform among the remaining marked positions. -/
theorem step_uniform {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) (x : Word n) (i : Fin n)
    (hi : x i = 2) (hnew : i ∉ E) :
    (remaining x E : ℝ) * (step hn E).prob x (some i) = 1 - (step hn E).prob x none := by
  exact CappedQueryVerifiedSearch.search_uniform hn _ x i
    ((VerifiedSearch.Indexed.excludedTwos_valid E i (x i)).mpr ⟨hi, hnew⟩)

/-- At most `k` further rounds, stopping as soon as a search returns none.
The output is the collected set and the no-return stopping flag. -/
noncomputable def collect {n : ℕ} (hn : 0 < n) :
    ℕ → Finset (Fin n) → Preparation (Fin n) (Fin 3) (Finset (Fin n) × Bool)
  | 0, E => Preparation.pure (E, false)
  | k + 1, E => (step hn E).bind fun o => match o with
      | none => Preparation.pure (E, true)
      | some i => collect hn k (insert i E)

/-- Actual output support: collected marks are distinct and real, size increases
by at most the round cap, and reaching the cap without failure adds exactly that many. -/
theorem collect_support {n : ℕ} (hn : 0 < n) (k : ℕ) (E : Finset (Fin n))
    (x : Word n) (hE : ValidSet x E) (F : Finset (Fin n)) (b : Bool)
    (hp : (collect hn k E).prob x (F, b) ≠ 0) :
    E ⊆ F ∧ ValidSet x F ∧ F.card ≤ E.card + k ∧ (b = false → F.card = E.card + k) := by
  induction k generalizing E F b with
  | zero =>
    change (Preparation.pure (E, false)).prob x (F, b) ≠ 0 at hp
    rw [Preparation.pure_prob] at hp
    have he : (E, false) = (F, b) := by
      by_contra he
      simp [he] at hp
    cases he
    exact ⟨Finset.Subset.refl _, hE, by omega, fun _ => by omega⟩
  | succ k ih =>
    change ((step hn E).bind _).prob x (F, b) ≠ 0 at hp
    rw [Preparation.bind_prob] at hp
    obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨hfirst, htail⟩ := mul_ne_zero_iff.mp ho
    cases o with
    | none =>
      change (Preparation.pure (E, true)).prob x (F, b) ≠ 0 at htail
      rw [Preparation.pure_prob] at htail
      have he : (E, true) = (F, b) := by
        by_contra he
        simp [he] at htail
      cases he
      exact ⟨Finset.Subset.refl _, hE, by omega, by simp⟩
    | some i =>
      obtain ⟨hi, hnew⟩ := step_verified hn E x i hfirst
      have hc := Finset.card_insert_of_notMem hnew
      obtain ⟨hsub, hvalid, hcard, hexact⟩ :=
        ih (insert i E) (validSet_insert hE hi) F b htail
      refine ⟨(Finset.subset_insert i E).trans hsub, hvalid, ?_, ?_⟩
      · omega
      · intro hb
        have := hexact hb
        omega

/-- Starting from empty, every output has at most `M` actual distinct twos. -/
theorem collect_empty_support {n : ℕ} (hn : 0 < n) (M : ℕ) (x : Word n)
    (F : Finset (Fin n)) (b : Bool) (hp : (collect hn M ∅).prob x (F, b) ≠ 0) :
    ValidSet x F ∧ F.card ≤ M ∧ (b = false → F.card = M) := by
  obtain ⟨_, hv, hc, he⟩ := collect_support hn M ∅ x (by simp [ValidSet]) F b hp
  simpa using And.intro hv (And.intro hc he)

/-- The step probabilities form a probability distribution. -/
theorem sum_step_prob {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) (x : Word n) :
    ∑ o, (step hn E).prob x o = 1 := by
  have h := (step hn E).gram_data.2.2.1 x
  simpa only [Preparation.labelKernel_diag] using h

/-- Uniform per-round expected-cost bound whenever at least `r` marks remain. -/
theorem step_cost_le {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) (x : Word n)
    (r : ℕ) (hr : r ≤ remaining x E) :
    (step hn E).cost x ≤ 4096 * Real.sqrt ((n : ℝ) / ((r : ℝ) + 1)) := by
  have h := CappedQueryVerifiedSearch.search_cost_le hn (VerifiedSearch.Indexed.excludedTwos E) x
  refine h.trans ?_
  change 4096 * Real.sqrt ((n : ℝ) / ((remaining x E : ℝ) + 1)) ≤ _
  gcongr

/-- Adaptive enumeration charges at most `k` searches at the worst remaining-mark
scale, provided `r` marks remain even after all `k` possible insertions. -/
theorem collect_cost_le {n : ℕ} (hn : 0 < n) (k : ℕ) (E : Finset (Fin n))
    (x : Word n) (hE : ValidSet x E) (r : ℕ) (hroom : E.card + k + r ≤ twoCount x) :
    (collect hn k E).cost x ≤ (4096 : ℝ) * k * Real.sqrt ((n : ℝ) / ((r : ℝ) + 1)) := by
  let B : ℝ := 4096 * Real.sqrt ((n : ℝ) / ((r : ℝ) + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have target (k : ℕ) : (4096 : ℝ) * k * Real.sqrt ((n : ℝ) / ((r : ℝ) + 1)) = k * B := by
    dsimp [B]; ring
  rw [target]
  induction k generalizing E with
  | zero => simp [collect, Preparation.pure]
  | succ k ih =>
    change ((step hn E).bind _).cost x ≤ _
    rw [Preparation.bind_cost]
    have hcount := remaining_add_card hE
    have hstep : (step hn E).cost x ≤ B := step_cost_le hn E x r (by omega)
    have hcont : (∑ o, (step hn E).prob x o *
        (match o with
         | none => Preparation.pure (E, true)
         | some i => collect hn k (insert i E)).cost x) ≤ (k : ℝ) * B := by
      calc
        _ ≤ ∑ o, (step hn E).prob x o * ((k : ℝ) * B) := by
          apply Finset.sum_le_sum
          intro o _
          cases o with
          | none =>
            change (step hn E).prob x none * 0 ≤ _
            exact mul_le_mul_of_nonneg_left (by positivity) ((step hn E).prob_nonneg x none)
          | some i =>
            by_cases hp : (step hn E).prob x (some i) = 0
            · simp [hp]
            · obtain ⟨hi, hnew⟩ := step_verified hn E x i hp
              have hc := Finset.card_insert_of_notMem hnew
              exact mul_le_mul_of_nonneg_left
                (ih (insert i E) (validSet_insert hE hi) (by omega))
                ((step hn E).prob_nonneg x (some i))
        _ = (k : ℝ) * B := by rw [← Finset.sum_mul, sum_step_prob, one_mul]
    push_cast
    linarith

/-- Starting from empty, `M` capped searches have expected cost at most
`4096 M sqrt(n/(m-M+1))` whenever `m ≥ M`. -/
theorem collect_empty_cost_le {n : ℕ} (hn : 0 < n) (M : ℕ) (x : Word n)
    (hM : M ≤ twoCount x) :
    (collect hn M ∅).cost x ≤
      (4096 : ℝ) * M * Real.sqrt ((n : ℝ) / ((twoCount x - M : ℕ) + 1 : ℝ)) := by
  exact collect_cost_le hn M ∅ x (by simp [ValidSet]) (twoCount x - M) (by simp; omega)

/-- Probability that enumeration stops because a marked search returned no result. -/
noncomputable def failureProbability {n : ℕ} (hn : 0 < n) (k : ℕ)
    (E : Finset (Fin n)) (x : Word n) : ℝ :=
  ∑ F, (collect hn k E).prob x (F, true)

/-- No search can fail when the enumeration requests zero rounds. -/
theorem failureProbability_zero {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) (x : Word n) :
    failureProbability hn 0 E x = 0 := by
  simp [failureProbability, collect, Preparation.pure_prob]

/-- Exact adaptive no-return probability recurrence. -/
theorem failureProbability_succ {n : ℕ} (hn : 0 < n) (k : ℕ)
    (E : Finset (Fin n)) (x : Word n) :
    failureProbability hn (k + 1) E x = (step hn E).prob x none +
      ∑ i, (step hn E).prob x (some i) * failureProbability hn k (insert i E) x := by
  change (∑ F, ((step hn E).bind _).prob x (F, true)) = _
  simp_rw [Preparation.bind_prob]
  rw [Finset.sum_comm, Fintype.sum_option]
  congr 1
  · simp [Preparation.pure_prob]
  · simp only [failureProbability, Finset.mul_sum]

/-- One search's no-return probability at a uniformly lower-bounded mark count. -/
theorem step_failure_le {n : ℕ} (hn : 0 < n) (E : Finset (Fin n)) (x : Word n)
    (r : ℕ) (hr : 0 < remaining x E) (hremain : r ≤ remaining x E) :
    (step hn E).prob x none ≤ 1 / (6561 * ((r : ℝ) + 1) ^ 2) := by
  have h := CappedQueryVerifiedSearch.search_failure hn
    (VerifiedSearch.Indexed.excludedTwos E) x hr
  refine h.trans ?_
  change 1 / (6561 * ((remaining x E : ℝ) + 1) ^ 2) ≤ _
  gcongr

/-- Union-bound failure estimate for capped adaptive enumeration. Unlike a
completeness assertion, this explicitly accounts for failed verified searches. -/
theorem collect_failure_le {n : ℕ} (hn : 0 < n) (k : ℕ) (E : Finset (Fin n))
    (x : Word n) (hE : ValidSet x E) (r : ℕ)
    (hroom : E.card + k + r ≤ twoCount x) :
    failureProbability hn k E x ≤ (k : ℝ) / (6561 * ((r : ℝ) + 1) ^ 2) := by
  let eps : ℝ := 1 / (6561 * ((r : ℝ) + 1) ^ 2)
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have target (k : ℕ) : (k : ℝ) / (6561 * ((r : ℝ) + 1) ^ 2) = k * eps := by
    dsimp [eps]; ring
  rw [target]
  induction k generalizing E with
  | zero => rw [failureProbability_zero]; simp
  | succ k ih =>
    rw [failureProbability_succ]
    have hcount := remaining_add_card hE
    have hfirst : (step hn E).prob x none ≤ eps := step_failure_le hn E x r (by omega) (by omega)
    have hcont : (∑ i, (step hn E).prob x (some i) *
        failureProbability hn k (insert i E) x) ≤ (k : ℝ) * eps := by
      calc
        _ ≤ ∑ i, (step hn E).prob x (some i) * ((k : ℝ) * eps) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hp : (step hn E).prob x (some i) = 0
          · simp [hp]
          · obtain ⟨hi, hnew⟩ := step_verified hn E x i hp
            have hc := Finset.card_insert_of_notMem hnew
            exact mul_le_mul_of_nonneg_left
              (ih (insert i E) (validSet_insert hE hi) (by omega))
              ((step hn E).prob_nonneg x (some i))
        _ ≤ (k : ℝ) * eps := by
          rw [← Finset.sum_mul]
          have hs := sum_step_prob hn E x
          rw [Fintype.sum_option] at hs
          have h0 := (step hn E).prob_nonneg x none
          have hle : ∑ i, (step hn E).prob x (some i) ≤ 1 := by linarith
          simpa using mul_le_mul_of_nonneg_right hle (mul_nonneg (Nat.cast_nonneg k) heps)
    push_cast
    linarith

/-- Starting from empty, the high-count low-branch probability is at most
`M/(6561 (m-M+1)^2)`. For `m ≥ 2M` this is a quadratic inverse-count tail. -/
theorem collect_empty_failure_le {n : ℕ} (hn : 0 < n) (M : ℕ) (x : Word n)
    (hM : M ≤ twoCount x) :
    failureProbability hn M ∅ x ≤
      (M : ℝ) / (6561 * (((twoCount x - M : ℕ) : ℝ) + 1) ^ 2) := by
  exact collect_failure_le hn M ∅ x (by simp [ValidSet]) (twoCount x - M) (by simp; omega)

/-- Enumeration always has the coarse `4096 k sqrt n` expected-cost bound,
including low-count inputs on which a search may exhaust all remaining marks. -/
theorem collect_cost_le_coarse {n : ℕ} (hn : 0 < n) (k : ℕ)
    (E : Finset (Fin n)) (x : Word n) :
    (collect hn k E).cost x ≤ (4096 : ℝ) * k * Real.sqrt n := by
  let B : ℝ := 4096 * Real.sqrt n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he (k : ℕ) : (4096 : ℝ) * k * Real.sqrt n = k * B := by dsimp [B]; ring
  rw [he]
  induction k generalizing E with
  | zero => simp [collect, Preparation.pure]
  | succ k ih =>
    change ((step hn E).bind _).cost x ≤ _
    rw [Preparation.bind_cost]
    have hs : (step hn E).cost x ≤ B := by
      simpa [B] using step_cost_le hn E x 0 (Nat.zero_le _)
    have ht : (∑ o, (step hn E).prob x o *
        (match o with
         | none => Preparation.pure (E, true)
         | some i => collect hn k (insert i E)).cost x) ≤ (k : ℝ) * B := by
      calc
        _ ≤ ∑ o, (step hn E).prob x o * ((k : ℝ) * B) := by
          apply Finset.sum_le_sum
          intro o _
          apply mul_le_mul_of_nonneg_left _ ((step hn E).prob_nonneg x o)
          cases o with
          | none => change (0 : ℝ) ≤ (k : ℝ) * B; positivity
          | some i => exact ih (insert i E)
        _ = (k : ℝ) * B := by rw [← Finset.sum_mul, sum_step_prob, one_mul]
    push_cast
    linarith

/-- A valid collected set cannot contain more twos than the input. -/
theorem validSet_card_le {n : ℕ} {x : Word n} {E : Finset (Fin n)}
    (hE : ValidSet x E) : E.card ≤ twoCount x := by
  have := remaining_add_card hE
  omega

/-- With fewer than `M` actual twos, the full-enumeration branch has zero probability. -/
theorem collect_empty_no_full_of_few {n : ℕ} (hn : 0 < n) (M : ℕ) (x : Word n)
    (hM : twoCount x < M) (F : Finset (Fin n)) :
    (collect hn M ∅).prob x (F, false) = 0 := by
  by_contra hp
  obtain ⟨hv, _, he⟩ := collect_empty_support hn M x F false hp
  have hc := validSet_card_le hv
  have := he rfl
  omega

/-- On high-count inputs, the low-branch probability has the convenient real
half-count bound `M/(6561 (m/2+1)^2)`. -/
theorem collect_high_failure_le {n : ℕ} (hn : 0 < n) (M : ℕ) (x : Word n)
    (hpos : 0 < M) (hM : 2 * M ≤ twoCount x) :
    failureProbability hn M ∅ x ≤
      (M : ℝ) / (6561 * ((twoCount x : ℝ) / 2 + 1) ^ 2) := by
  have hm : M ≤ twoCount x := by omega
  refine (collect_empty_failure_le hn M x (by omega)).trans ?_
  have hcast : 2 * (M : ℝ) ≤ (twoCount x : ℝ) := by exact_mod_cast hM
  have hhalf : (twoCount x : ℝ) / 2 ≤ ((twoCount x - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm]
    linarith
  gcongr

end MonoidProduct.Infix.MarkedEnumeration
