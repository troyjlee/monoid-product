import MonoidProduct.Dyck.M2.EligibleLowCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Low-count separator outputs with explicit witnesses

The low branch retains a signed same-sign pair rather than only a decision
bit. Its canonical comparison output is used solely for the mathematical
success proof; the implementation runs actual physical successor queries.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- The exact classification of a pivot's genuine successor, or failure at the
physical sentinel. This is a proof specification, not oracle advice. -/
noncomputable def canonicalEligibleLabel {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) : EligibleLabel n :=
  if h : nextCoordinate x i < n then
    classifyEligible i ⟨nextCoordinate x i, h⟩ (x i) (x ⟨nextCoordinate x i, h⟩)
  else .fail

/-- Actual physical successor classification agrees with its specification
with error at most `1/6561`. -/
theorem eligibleAfterPivot_correct {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    1 - (1 / 6561 : ℝ) ≤ (eligibleAfterPivot i).prob x (canonicalEligibleLabel x i) := by
  have hs := nextCoordinate_spec x i
  by_cases hn : nextCoordinate x i < n
  · let j : Fin n := ⟨nextCoordinate x i, hn⟩
    have hP := physicalSuccessor_correct i j x rfl
    simp only [canonicalEligibleLabel, dif_pos hn]
    rw [eligibleAfterPivot, bind_prob]
    have ht := Finset.single_le_sum (s := Finset.univ)
      (f := fun o : Option (Fin n) => (physicalSuccessor i).prob x o *
        (match o with
        | none => Preparation.pure (EligibleLabel.fail (n := n))
        | some t => classifyPreparation i t).prob x
          (classifyEligible i j (x i) (x j)))
      (fun o _ => mul_nonneg ((physicalSuccessor i).prob_nonneg x o)
        ((match o with
        | none => Preparation.pure (EligibleLabel.fail (n := n))
        | some t => classifyPreparation i t).prob_nonneg x _))
      (Finset.mem_univ (some j))
    simp only [classifyPreparation_prob, ite_true, mul_one] at ht
    exact hP.trans ht
  · have he : nextCoordinate x i = n := by omega
    have hP : 1 - (0 : ℝ) ≤ (physicalSuccessor i).prob x none := by
      rw [physicalSuccessor_empty i x he]; norm_num
    have hQ : 1 - (0 : ℝ) ≤ (Preparation.pure (EligibleLabel.fail (n := n))).prob x .fail := by
      simp [pure_prob]
    have h := bind_correct_of_label (physicalSuccessor i)
      (fun a => match a with | none => Preparation.pure .fail | some j => classifyPreparation i j)
      x none .fail (by norm_num : (0 : ℝ) ≤ 0) hP hQ
    simp only [canonicalEligibleLabel, dif_neg hn, sub_zero] at h ⊢
    change 1 ≤ (eligibleAfterPivot i).prob x .fail at h
    linarith

/-- The canonical first reset in a finite checked list, or ZERO if none exists. -/
noncomputable def canonicalLowLabel {n : ℕ} (x : Fin n → LazyLetter) :
    List (Fin n) → EligibleLabel n
  | [] => .zero
  | i :: xs => if (canonicalEligibleLabel x i).isPair then canonicalEligibleLabel x i
      else canonicalLowLabel x xs

/-- Actual bounded list checking, stopping at the first reported signed pair. -/
noncomputable def lowPairList {n : ℕ} : List (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n)
  | [] => Preparation.pure .zero
  | i :: xs => (eligibleAfterPivot i).bind fun o =>
      if o.isPair then Preparation.pure o else lowPairList xs

/-- The low pair list produces its exact canonical output except on the union
of at most one successor error per listed coordinate. -/
theorem lowPairList_correct {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter) :
    1 - (xs.length : ℝ) / 6561 ≤ (lowPairList xs).prob x (canonicalLowLabel x xs) := by
  induction xs with
  | nil => simp [lowPairList, canonicalLowLabel, pure_prob]
  | cons i xs ih =>
    let o := canonicalEligibleLabel x i
    let Q : EligibleLabel n → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
      fun a => if a.isPair then Preparation.pure a else lowPairList xs
    have hQ : 1 - (xs.length : ℝ) / 6561 ≤ (Q o).prob x (canonicalLowLabel x (i :: xs)) := by
      by_cases ho : o.isPair = true
      · simp only [Q, canonicalLowLabel, show (canonicalEligibleLabel x i).isPair = true from ho,
          ho, if_true, pure_prob, o, if_pos rfl]
        have hn : (0 : ℝ) ≤ xs.length := Nat.cast_nonneg _
        linarith
      · have hf : o.isPair = false := Bool.eq_false_of_not_eq_true ho
        simpa [Q, canonicalLowLabel,
          show (canonicalEligibleLabel x i).isPair = false from hf, hf] using ih
    have h := bind_correct_of_label (eligibleAfterPivot i) Q x o (canonicalLowLabel x (i :: xs))
      (by positivity : (0 : ℝ) ≤ xs.length / 6561) (eligibleAfterPivot_correct i x) hQ
    change _ ≤ ((eligibleAfterPivot i).bind Q).prob x (canonicalLowLabel x (i :: xs))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every low-list output has the deterministic all-checks cost cap; premature
reported pairs only shorten the branch. -/
theorem lowPairList_cost_volume {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter)
    (V : ℕ) (hV : ∀ i ∈ xs, successorDistance x i ≤ V) :
    (lowPairList xs).cost x ≤ (xs.length : ℝ) * (56623116 * Real.sqrt (V : ℝ) + 2) := by
  induction xs with
  | nil => simp [lowPairList, Preparation.pure]
  | cons i xs ih =>
    have hc := (eligibleAfterPivot_cost i x).trans (show
        56623116 * Real.sqrt (successorDistance x i : ℝ) + 2 ≤
        56623116 * Real.sqrt (V : ℝ) + 2 by
      gcongr
      exact_mod_cast hV i (by simp))
    have ht := ih (fun j hj => hV j (by simp [hj]))
    have h := bind_cost_le (D := (xs.length : ℝ) * (56623116 * Real.sqrt (V : ℝ) + 2))
      (eligibleAfterPivot i)
      (fun o => if o.isPair then Preparation.pure o else lowPairList xs) x hc (by
        intro o
        split_ifs
        · change (0 : ℝ) ≤ _; positivity
        · exact ht)
    change ((eligibleAfterPivot i).bind
      (fun o => if o.isPair then Preparation.pure o else lowPairList xs)).cost x ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- The complete finite eligible separator: low pair checking after an early
no-return event, otherwise a fresh independent high-branch pivot. -/
noncomputable def eligibleSeparator {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (eligibleCollect hk e 128).bind fun o =>
    if o.2 then lowPairList (o.1.toList.map e) else eligibleHigh hk e

end MonoidProduct.M2
