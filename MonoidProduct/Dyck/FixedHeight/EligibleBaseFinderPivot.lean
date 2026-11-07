import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderSuccessor

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Capped physical pivot checks and all-output local validity costs -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 QuantumQueryComplexity MonoidProduct.Infix
open CappedQueryStopped CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- One public eligible pivot is followed by one whole-window minimum call,
then two exact endpoint queries. Noneligible public pivots fail without querying. -/
noncomputable def cappedAfterPivot {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  if i.val ∈ eligible J S.starts then
    (wholeWindowMinimum (cappedSuccessorWindow J W i.val)
      (cappedSuccessorWindow_hi J hhi W i.val) t).bind fun o =>
        match o with
        | none => Preparation.pure .fail
        | some j => classifyPreparation i j
  else Preparation.pure .fail

/-- Exact canonical comparison output for the publicly capped pivot check. -/
noncomputable def cappedAfterPivotSpec {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (i : Fin n) (x : M2Word n) : EligibleLabel n :=
  if i.val ∈ eligible J S.starts then
    match wholeWindowMinimumSpec (cappedSuccessorWindow J W i.val)
      (cappedSuccessorWindow_hi J hhi W i.val) x with
    | none => .fail
    | some j => classifyEligible i j (x i) (x j)
  else .fail

/-- Every input, promised or not, has the canonical capped-window output with
exponentially high probability. This does not assert adjacency of error outputs. -/
theorem cappedAfterPivot_correct {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) (x : M2Word n) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (cappedAfterPivot J S hhi W t i).prob x (cappedAfterPivotSpec J S hhi W i x) := by
  unfold cappedAfterPivot cappedAfterPivotSpec
  split_ifs with hi
  · let H := cappedSuccessorWindow J W i.val
    let hh := cappedSuccessorWindow_hi J hhi W i.val
    let Q : Option (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
      fun o => match o with | none => Preparation.pure .fail | some j => classifyPreparation i j
    have hQ : (1 : ℝ) - (0 : ℝ) ≤ (Q (wholeWindowMinimumSpec H hh x)).prob x
        (match wholeWindowMinimumSpec H hh x with
        | none => .fail | some j => classifyEligible i j (x i) (x j)) := by
      cases wholeWindowMinimumSpec H hh x <;> simp [Q, pure_prob, classifyPreparation_prob]
    have h := bind_correct_of_label (wholeWindowMinimum H hh t) Q x
      (wholeWindowMinimumSpec H hh x)
      (match wholeWindowMinimumSpec H hh x with
      | none => EligibleLabel.fail | some j => classifyEligible i j (x i) (x j))
      (by norm_num : (0 : ℝ) ≤ 0)
      (wholeWindowMinimum_correct H hh t x) hQ
    simpa only [sub_zero] using h
  · rw [pure_prob]
    simp only [ite_true]
    have h : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    linarith

/-- Both the query cost and its underlying whole-window public cap are independent
of outgoing gaps in the actual input, including on erroneous earlier paths. -/
theorem cappedAfterPivot_cost {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) (x : M2Word n) :
    (cappedAfterPivot J S hhi W t i).cost x ≤
      2 + (t + 1 : ℕ) * (4718593 * Real.sqrt ((min J.length W : ℕ) : ℝ)) := by
  unfold cappedAfterPivot
  split_ifs with hi
  · have hlen := (cappedSuccessorWindow_bounds (W := W) (Finset.mem_inter.mp hi).2).1
    have hc := wholeWindowMinimum_cap (cappedSuccessorWindow J W i.val) t
    have hs := Real.sqrt_le_sqrt (show
      ((cappedSuccessorWindow J W i.val).length : ℝ) ≤ ((min J.length W : ℕ) : ℝ) by exact_mod_cast hlen)
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (t + 1 : ℕ) * (4718593 : ℝ) by positivity)
    have hp := bind_cost_le
      (wholeWindowMinimum (cappedSuccessorWindow J W i.val)
        (cappedSuccessorWindow_hi J hhi W i.val) t)
      (fun o => match o with | none => Preparation.pure .fail | some j => classifyPreparation i j)
      x (le_refl _) (D := 2) (by
        intro o
        cases o
        · change (0 : ℝ) ≤ 2; norm_num
        · rw [classifyPreparation_cost])
    rw [wholeWindowMinimum_cost_eq] at hp
    nlinarith
  · change (0 : ℝ) ≤ _
    positivity

/-- Every emitted pair has physically queried equal-sign endpoints, an eligible
start, and both public node/span bounds, even if the successor call was incorrect. -/
theorem cappedAfterPivot_pair_support {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i a b : Fin n) (sign : Bool) (x : M2Word n)
    (hp : 0 < (cappedAfterPivot J S hhi W t i).prob x (.pair a b sign)) :
    a = i ∧ a.val ∈ eligible J S.starts ∧ b.val ∈ J.positions ∧
      a < b ∧ x a = some sign ∧ x b = some sign ∧ b.val - a.val + 1 ≤ W := by
  unfold cappedAfterPivot at hp
  split_ifs at hp with hi
  · obtain ⟨o, ho, hclass⟩ := bind_support
      (wholeWindowMinimum (cappedSuccessorWindow J W i.val)
        (cappedSuccessorWindow_hi J hhi W i.val) t)
      (fun o => match o with
        | none => Preparation.pure EligibleLabel.fail | some j => classifyPreparation i j)
      x (EligibleLabel.pair a b sign) hp
    cases o with
    | none => simp [pure_prob] at hclass
    | some j =>
      have hj := wholeWindowMinimum_verified _ _ t x j ho
      have hb := (cappedSuccessorWindow_bounds (W := W) (Finset.mem_inter.mp hi).2).2 j.val hj.1
      rw [classifyPreparation_prob] at hclass
      have he : classifyEligible i j (x i) (x j) = .pair a b sign := by
        split_ifs at hclass with he
        · exact he
        · norm_num at hclass
      have hij : i < j := hb.1
      simp only [classifyEligible, hij, ite_true] at he
      cases hx : x i <;> cases hy : x j <;> simp only [hx, hy] at he
      · cases he
      · cases he
      · cases he
      · split_ifs at he with hs
        · cases he
          subst hs
          exact ⟨rfl, hi, hb.2.1, hij, hx, hy, hb.2.2⟩
  · simp [pure_prob] at hp

open Classical in
/-- Every possible emitted pair has an exact physical gap-validity dual whose
cost fits the public cap; correctness of the reported successor is not assumed. -/
theorem hasDual_cappedPairValid {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (i j : Fin n) (sign : Bool)
    (hi : i.val ∈ eligible J S.starts) (hj : j.val ∈ J.positions)
    (hij : i < j) (hspan : j.val - i.val + 1 ≤ W) :
    HasDual (fun x : M2Word n => decide ((EligibleLabel.pair i j sign).LocalValid J S.starts 0 x))
      (16 * Real.sqrt ((min J.length W : ℕ) : ℝ)) := by
  classical
  have hd := hasDual_signedGap i j hij sign sign
  have he : (fun x : M2Word n => decide (SignedGap x i j sign sign)) =
      (fun x => decide ((EligibleLabel.pair i j sign).LocalValid J S.starts 0 x)) := by
    funext x
    apply Bool.decide_congr
    simp only [EligibleLabel.LocalValid, hi, hj, true_and]
    exact signedGap_iff_consecutive x i j sign sign
  rw [he] at hd
  apply hd.mono
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have hi' := (mem_eligible.mp hi).2
  have hj' := mem_positions.mp hj
  have hw : pairWidth i j ≤ min J.length W := by
    dsimp [pairWidth, Window.length]
    change i.val < j.val at hij
    omega
  exact_mod_cast hw

end MonoidProduct.FixedHeight.CarrierBase
