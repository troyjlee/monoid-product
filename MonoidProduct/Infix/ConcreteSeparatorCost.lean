import MonoidProduct.Infix.ConcreteSeparator
import MonoidProduct.Infix.SeparatorRanks
import MonoidProduct.Infix.SeparatorBudget

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Probability-weighted cost of the concrete separator

Every successor search and every returned-pair verifier is charged to the
canonical outgoing distance of its sampled pivot. The disjoint outgoing gaps
and exact uniformity then give the input-dependent square-root estimate.
-/
namespace MonoidProduct.Infix.ConcreteSeparator
open QuantumQueryComplexity CappedQueryStopped CappedQueryStopped.Preparation
open scoped BigOperators

/-- Expected charges through adaptive composition satisfy the conditional-law formula. -/
theorem bind_expectation {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (g : R → ℝ) :
    (∑ r, (P.bind Q).prob x r * g r) = ∑ o, P.prob x o * (∑ r, (Q o).prob x r * g r) := by
  simp_rw [bind_prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

/-- The canonical successor specification supplies the actual window-search hypotheses. -/
theorem canonical_first {n : ℕ} (x : Word n) (r : Fin n)
    (hs : SeparatorRanks.successor x r < n) :
    let k : Fin n := ⟨SeparatorRanks.successor x r, hs⟩
    r.val + 1 ≤ k.val ∧ VerifiedSearch.Indexed.nonzeroSymbol k (x k) = true ∧
      ∀ j : Fin n, r.val + 1 ≤ j.val → j < k →
        VerifiedSearch.Indexed.nonzeroSymbol j (x j) = false := by
  dsimp only
  refine ⟨by have := (SeparatorRanks.successor_spec x r).1; omega, ?_, ?_⟩
  · simp only [VerifiedSearch.Indexed.nonzeroSymbol, decide_eq_true_eq]
    exact (SeparatorRanks.successor_spec x r).2.2 hs
  · intro j hj hjk
    have hz := SeparatorRanks.zero_before_successor (x := x) (i := r) (q := j)
      (by change r.val < j.val; omega) hjk
    simp [VerifiedSearch.Indexed.nonzeroSymbol, hz]

/-- Every outgoing canonical distance is at least one. -/
theorem canonical_distance_pos {n : ℕ} (x : Word n) (r : Fin n) :
    0 < SeparatorRanks.distance x r := by
  have := (SeparatorRanks.successor_spec x r).1
  dsimp [SeparatorRanks.distance]
  omega

/-- Concrete successor work is bounded by its canonical outgoing root distance,
including the final marked pivot with no physical successor. -/
theorem successor_cost_canonical {n : ℕ} (x : Word n) (r : Fin n) :
    (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol (r.val + 1)
      (by omega)).cost x ≤ 56623116 * Real.sqrt (SeparatorRanks.distance x r : ℝ) := by
  by_cases hs : SeparatorRanks.successor x r < n
  · let k : Fin n := ⟨SeparatorRanks.successor x r, hs⟩
    obtain ⟨hstart, hmark, hfirst⟩ := canonical_first x r hs
    have h := SuccessorWindows.successor_cost_of_exists VerifiedSearch.Indexed.nonzeroSymbol
      (r.val + 1) (by omega) x k hstart hmark hfirst
    have he : k.val - (r.val + 1) + 1 = SeparatorRanks.distance x r := by
      have := (SeparatorRanks.successor_spec x r).1
      dsimp [k, SeparatorRanks.distance]
      omega
    rw [he] at h
    nlinarith [Real.sqrt_nonneg (SeparatorRanks.distance x r : ℝ)]
  · have hs' : SeparatorRanks.successor x r = n := by
      have := (SeparatorRanks.successor_spec x r).2.1
      omega
    have h := SuccessorWindows.successor_cost_of_empty VerifiedSearch.Indexed.nonzeroSymbol
      (r.val + 1) (by omega) x
    have he : n - (r.val + 1) + 1 = SeparatorRanks.distance x r := by
      dsimp [SeparatorRanks.distance]
      rw [hs']
      omega
    simpa only [he] using h

/-- Erroneous checked returns are included in the canonical root-distance reward. -/
theorem successor_reward_canonical {n : ℕ} (x : Word n) (r : Fin n) :
    SuccessorWindows.distanceReward (r.val + 1)
      (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol (r.val + 1)
        (by omega)) x ≤ 10 * Real.sqrt (SeparatorRanks.distance x r : ℝ) := by
  by_cases hs : SeparatorRanks.successor x r < n
  · let k : Fin n := ⟨SeparatorRanks.successor x r, hs⟩
    obtain ⟨hstart, hmark, hfirst⟩ := canonical_first x r hs
    have h := SuccessorWindows.successor_reward_of_exists VerifiedSearch.Indexed.nonzeroSymbol
      (r.val + 1) (by omega) x k hstart hmark hfirst
    have he : k.val - (r.val + 1) + 1 = SeparatorRanks.distance x r := by
      have := (SeparatorRanks.successor_spec x r).1
      dsimp [k, SeparatorRanks.distance]
      omega
    simpa only [he] using h
  · have hs' : SeparatorRanks.successor x r = n := by
      have := (SeparatorRanks.successor_spec x r).2.1
      omega
    rw [SuccessorWindows.successor_reward_empty]
    · positivity
    · intro j hj
      have hz := SeparatorRanks.zero_before_successor (x := x) (i := r) (q := j)
        (by change r.val < j.val; omega) (by rw [hs']; exact j.isLt)
      simp [VerifiedSearch.Indexed.nonzeroSymbol, hz]

/-- The exact symbol-read classification has its deterministic label's validity cost. -/
theorem classify_validityCost {n M : ℕ} (r k : Fin n) (x : Word n) :
    (∑ p, (classify r k).prob x p * validityCost M p) =
      validityCost M (classifyLabel r k (x k)) := by
  simp only [classify_prob, ite_mul, one_mul, zero_mul]
  simp

/-- A classified pair or split costs at most sixteen times its returned root width. -/
theorem classifyLabel_validityCost_le {n M : ℕ} (r k : Fin n) (a : Fin 3) :
    validityCost M (classifyLabel r k a) ≤
      16 * Real.sqrt ((k.val - (r.val + 1) + 2 : ℕ) : ℝ) := by
  unfold classifyLabel
  split_ifs with hrk ha2 ha1
  · dsimp [validityCost]
    have he : pairWidth r k = k.val - (r.val + 1) + 2 := by
      dsimp [pairWidth]
      change r.val < k.val at hrk
      omega
    rw [he]
  · dsimp [validityCost]
    have hs : 1 ≤ Real.sqrt ((k.val - (r.val + 1) + 2 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ k.val - (r.val + 1) + 2 by omega))
    linarith
  · dsimp [validityCost]; positivity
  · dsimp [validityCost]; positivity

/-- The full probability-weighted validity charge after one pivot is at most
`320√d`, where `d` is the pivot's true outgoing successor distance. -/
theorem afterPivot_validityCost {n M : ℕ} (r : Fin n) (x : Word n) :
    (∑ p, (afterPivot r).prob x p * validityCost M p) ≤
      320 * Real.sqrt (SeparatorRanks.distance x r : ℝ) := by
  rw [afterPivot, bind_expectation, Fintype.sum_option]
  have hf : (∑ p, (Preparation.pure (.FAIL : SeparatorLabel n)).prob x p * validityCost M p) = 0 := by
    simp [pure_prob, ite_mul, validityCost]
  rw [hf, mul_zero, zero_add]
  simp_rw [classify_validityCost]
  have hb : (∑ k, (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol
      (r.val + 1) (by omega)).prob x (some k) * validityCost M (classifyLabel r k (x k))) ≤
      16 * SuccessorWindows.pairReward (r.val + 1)
        (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol (r.val + 1)
          (by omega)) x := by
    unfold SuccessorWindows.pairReward
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := mul_le_mul_of_nonneg_left (classifyLabel_validityCost_le (M := M) r k (x k))
      ((SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol
        (r.val + 1) (by omega)).prob_nonneg x (some k))
    nlinarith
  have hp := SuccessorWindows.pairReward_le_twice (r.val + 1)
    (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol (r.val + 1) (by omega)) x
  have hd := successor_reward_canonical x r
  linarith

/-- The one additional physical classification query is absorbed into the same
root-distance cost, because every outgoing distance is at least one. -/
theorem afterPivot_cost_canonical {n : ℕ} (r : Fin n) (x : Word n) :
    (afterPivot r).cost x ≤ 56623117 * Real.sqrt (SeparatorRanks.distance x r : ℝ) := by
  have h := afterPivot_cost r x
  have hc := successor_cost_canonical x r
  have hs : 1 ≤ Real.sqrt (SeparatorRanks.distance x r : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast canonical_distance_pos x r)
  linarith

/-- Uniform physical pivot sampling has the disjoint-gap square-root expectation,
with failed pivot searches contributing no charge. -/
theorem pivot_root_average {n : ℕ} (hn : 0 < n) (x : Word n) (hm : 0 < twoCount x) :
    (∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) *
      Real.sqrt (SeparatorRanks.distance x r : ℝ)) ≤ Real.sqrt ((n : ℝ) / twoCount x) := by
  have hmR : (0 : ℝ) < twoCount x := by exact_mod_cast hm
  have hrem : MarkedEnumeration.remaining x ∅ = twoCount x := by
    simpa using MarkedEnumeration.remaining_add_card (x := x) (E := ∅) (by simp [MarkedEnumeration.ValidSet])
  have hpoint (r : Fin n) (hr : x r = 2) :
      (MarkedEnumeration.step hn ∅).prob x (some r) ≤ 1 / (twoCount x : ℝ) := by
    have h := MarkedEnumeration.step_uniform hn ∅ x r hr (by simp)
    rw [hrem] at h
    apply (le_div_iff₀ hmR).mpr
    have hp := (MarkedEnumeration.step hn ∅).prob_nonneg x none
    nlinarith
  have hzero (r : Fin n) (hr : x r ≠ 2) :
      (MarkedEnumeration.step hn ∅).prob x (some r) = 0 := by
    by_contra h
    exact hr (MarkedEnumeration.step_verified hn ∅ x r h).1
  calc
    _ = ∑ r ∈ SeparatorRanks.marks x, (MarkedEnumeration.step hn ∅).prob x (some r) *
        Real.sqrt (SeparatorRanks.distance x r : ℝ) := by
      rw [SeparatorRanks.marks, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : x r = 2
      · simp [hr]
      · simp [hr, hzero r hr]
    _ ≤ ∑ r ∈ SeparatorRanks.marks x, (1 / (twoCount x : ℝ)) *
        Real.sqrt (SeparatorRanks.distance x r : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_right (hpoint r (Finset.mem_filter.mp hr).2) (Real.sqrt_nonneg _)
    _ = (∑ r ∈ SeparatorRanks.marks x, Real.sqrt (SeparatorRanks.distance x r : ℝ)) /
        twoCount x := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := SeparatorRanks.uniform_sqrt_distance_le x hm

/-- Replacing a positive marked count by count-plus-one loses at most a factor two. -/
theorem positive_count_scale {n : ℕ} (x : Word n) (hm : 0 < twoCount x) :
    Real.sqrt ((n : ℝ) / twoCount x) ≤
      2 * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  have hmR : (1 : ℝ) ≤ twoCount x := by exact_mod_cast hm
  exact SeparatorBudget.sqrt_ratio_le (Nat.cast_nonneg n) (by positivity)
    (by positivity) (by norm_num) (by nlinarith)

/-- The high branch has an explicit input-dependent square-root expected cost. -/
theorem high_cost_le {n : ℕ} (hn : 0 < n) (x : Word n) (hm : 0 < twoCount x) :
    (high hn).cost x ≤ 113250330 * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  have hrem : MarkedEnumeration.remaining x ∅ = twoCount x := by
    simpa using MarkedEnumeration.remaining_add_card (x := x) (E := ∅) (by simp [MarkedEnumeration.ValidSet])
  have hstep := MarkedEnumeration.step_cost_le hn ∅ x (twoCount x) (by rw [hrem])
  have hsum : (∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) * (afterPivot r).cost x) ≤
      56623117 * Real.sqrt ((n : ℝ) / twoCount x) := by
    calc
      _ ≤ ∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) *
          (56623117 * Real.sqrt (SeparatorRanks.distance x r : ℝ)) := by
        apply Finset.sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left (afterPivot_cost_canonical r x)
          ((MarkedEnumeration.step hn ∅).prob_nonneg x (some r))
      _ = 56623117 * ∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) *
          Real.sqrt (SeparatorRanks.distance x r : ℝ) := by rw [Finset.mul_sum]; congr 1; funext r; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pivot_root_average hn x hm) (by norm_num)
  rw [high_cost]
  have hs := positive_count_scale x hm
  linarith

/-- Exact pivot averaging bounds the full high-branch validity charge. -/
theorem high_validityCost_le {n : ℕ} (hn : 0 < n) (x : Word n) (hm : 0 < twoCount x) :
    (∑ p, (high hn).prob x p * validityCost 128 p) ≤
      640 * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  rw [high, bind_expectation, Fintype.sum_option]
  have hf : (∑ p, (Preparation.pure (.FAIL : SeparatorLabel n)).prob x p * validityCost 128 p) = 0 := by
    simp [pure_prob, ite_mul, validityCost]
  rw [hf, mul_zero, zero_add]
  have hsum : (∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) *
      (∑ p, (afterPivot r).prob x p * validityCost 128 p)) ≤
      320 * Real.sqrt ((n : ℝ) / twoCount x) := by
    calc
      _ ≤ ∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) *
          (320 * Real.sqrt (SeparatorRanks.distance x r : ℝ)) := by
        apply Finset.sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left (afterPivot_validityCost r x)
          ((MarkedEnumeration.step hn ∅).prob_nonneg x (some r))
      _ = 320 * ∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) *
          Real.sqrt (SeparatorRanks.distance x r : ℝ) := by rw [Finset.mul_sum]; congr 1; funext r; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pivot_root_average hn x hm) (by norm_num)
  linarith [positive_count_scale x hm]

/-- The full preparation cost is enumeration plus the exact low/high mixture. -/
theorem procedure_cost_mixture {n : ℕ} (hn : 0 < n) (x : Word n) :
    (procedure hn).cost x = (MarkedEnumeration.collect hn 128 ∅).cost x +
      MarkedEnumeration.failureProbability hn 128 ∅ x *
        (lowPreparation (M := 128) (by omega)).cost x +
      (1 - MarkedEnumeration.failureProbability hn 128 ∅ x) * (high hn).cost x := by
  rw [procedure, bind_cost]
  have he : (∑ o, (MarkedEnumeration.collect hn 128 ∅).prob x o *
      (if o.2 then lowPreparation (M := 128) (by omega) else high hn).cost x) =
      MarkedEnumeration.failureProbability hn 128 ∅ x *
        (lowPreparation (M := 128) (by omega)).cost x +
      (1 - MarkedEnumeration.failureProbability hn 128 ∅ x) * (high hn).cost x := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      ite_false, ite_true, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h := enumeration_partition hn x
    unfold MarkedEnumeration.failureProbability at h ⊢
    have hf : (∑ E, (MarkedEnumeration.collect hn 128 ∅).prob x (E, false)) =
        1 - ∑ E, (MarkedEnumeration.collect hn 128 ∅).prob x (E, true) := by linarith
    rw [hf]
  rw [he]
  ring

/-- The validity expectation follows the same exact low/high mixture. -/
theorem procedure_validityCost_mixture {n : ℕ} (hn : 0 < n) (x : Word n) :
    (∑ p, (procedure hn).prob x p * validityCost 128 p) =
      MarkedEnumeration.failureProbability hn 128 ∅ x *
        (∑ p, (lowPreparation (M := 128) (by omega)).prob x p * validityCost 128 p) +
      (1 - MarkedEnumeration.failureProbability hn 128 ∅ x) *
        (∑ p, (high hn).prob x p * validityCost 128 p) := by
  simp_rw [procedure_mixture, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Explicit universal budget for the actual separator, including all erroneous
returned-label verification charges. The constant is intentionally not optimized. -/
theorem procedure_budget {n : ℕ} (hn : 0 < n) (x : Word n) :
    2 * (procedure hn).cost x + ∑ p, (procedure hn).prob x p * validityCost 128 p ≤
      10000000000 * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  let e := MarkedEnumeration.failureProbability hn 128 ∅ x
  let scale := Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1))
  have he0 : 0 ≤ e := SeparatorBudget.failureProbability_nonneg hn 128 ∅ x
  have he1 : e ≤ 1 := SeparatorBudget.failureProbability_le_one hn 128 ∅ x
  have hs : 0 ≤ scale := Real.sqrt_nonneg _
  have henum : 2 * (MarkedEnumeration.collect hn 128 ∅).cost x ≤ 135266304 * scale := by
    have h := SeparatorBudget.enumeration_cost_le hn 128 x
    change (MarkedEnumeration.collect hn 128 ∅).cost x ≤ (4096 : ℝ) * 128 * (128 + 1) * scale at h
    linarith
  have hlowcost : (lowPreparation (M := 128) (by omega)).cost x ≤
      1056768 * Real.sqrt (n : ℝ) := by
    have h := lowPreparation_cost hn (M := 128) (by omega) x
    norm_num [lowConstant] at h
    exact h
  have hlowvalid : (∑ p, (lowPreparation (M := 128) (by omega)).prob x p * validityCost 128 p) ≤
      144 * Real.sqrt (n : ℝ) := by
    have h := lowPreparation_validityCost (M := 128) (by omega) x
    norm_num at h
    exact h
  have hlow : e * (2 * (lowPreparation (M := 128) (by omega)).cost x +
      ∑ p, (lowPreparation (M := 128) (by omega)).prob x p * validityCost 128 p) ≤
      1082204160 * scale := by
    have hb : 2 * (lowPreparation (M := 128) (by omega)).cost x +
        (∑ p, (lowPreparation (M := 128) (by omega)).prob x p * validityCost 128 p) ≤
        2113680 * Real.sqrt (n : ℝ) := by linarith
    have hh := mul_le_mul_of_nonneg_left hb he0
    have hp := SeparatorBudget.low_branch_scaled_cost_le hn 128 (by omega) x
    change e * Real.sqrt (n : ℝ) ≤ (4 : ℝ) * 128 * scale at hp
    nlinarith
  have hhigh : (1 - e) * (2 * (high hn).cost x +
      ∑ p, (high hn).prob x p * validityCost 128 p) ≤ 226501300 * scale := by
    by_cases hm : twoCount x < 128
    · have he : e = 1 := enumeration_failure_of_few hn x hm
      rw [he]
      simp only [sub_self, zero_mul]
      positivity
    · have hmpos : 0 < twoCount x := by omega
      have hc := high_cost_le hn x hmpos
      have hv := high_validityCost_le hn x hmpos
      change (high hn).cost x ≤ 113250330 * scale at hc
      change (∑ p, (high hn).prob x p * validityCost 128 p) ≤ 640 * scale at hv
      have hb : 2 * (high hn).cost x + (∑ p, (high hn).prob x p * validityCost 128 p) ≤
          226501300 * scale := by linarith
      have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he1)
      have hm := mul_nonneg he0 hs
      nlinarith
  rw [procedure_cost_mixture, procedure_validityCost_mixture]
  change 2 * ((MarkedEnumeration.collect hn 128 ∅).cost x +
      e * (lowPreparation (M := 128) (by omega)).cost x + (1 - e) * (high hn).cost x) +
    (e * (∑ p, (lowPreparation (M := 128) (by omega)).prob x p * validityCost 128 p) +
      (1 - e) * (∑ p, (high hn).prob x p * validityCost 128 p)) ≤ 10000000000 * scale
  nlinarith

end MonoidProduct.Infix.ConcreteSeparator


