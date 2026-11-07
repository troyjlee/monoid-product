import MonoidProduct.Dyck.M2.EligiblePivotGeometry
import MonoidProduct.Infix.ConcreteSeparatorProgress

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual constant progress probability of the physical eligible separator

The fresh pivot is exactly uniform over active eligible coordinates. Its
physical successor routine has error at most `1/6561`, and central rank
geometry is applied only to the actual canonical successor.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.Infix.ConcreteSeparatorProgress
open scoped BigOperators Classical

/-- The eligible-separator progress event includes exact local validity. -/
def EligibleGood {n : ℕ} (J : Window) (S : Finset ℕ) (x : M2Word n)
    (p : EligibleLabel n) : Prop := p.LocalValid J S 128 x ∧ EligibleProgress J S x p

noncomputable instance {n : ℕ} (J : Window) (S : Finset ℕ) (x : M2Word n)
    (p : EligibleLabel n) : Decidable (EligibleGood J S x p) := Classical.propDecidable _

/-- At least half of successful uniform pivot mass lies at central active eligible ranks. -/
theorem eligibleStep_central_mass {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : M2Word n) (hs : 0 < activeListCount e x) :
    (1 - (eligibleStep hk e ∅).prob x none) / 2 ≤
      ∑ q ∈ SeparatorRanks.centralMarks (activeWord e x), (eligibleStep hk e ∅).prob x (some q) := by
  have hrem : MarkedEnumeration.remaining (activeWord e x) ∅ = activeListCount e x := by
    have h := MarkedEnumeration.remaining_add_card (x := activeWord e x) (E := ∅)
      (by simp [MarkedEnumeration.ValidSet])
    simpa only [Finset.card_empty, Nat.add_zero, activeListCount] using h
  apply SeparatorRanks.central_mass_le (activeWord e x)
    (fun q => (eligibleStep hk e ∅).prob x (some q)) ((eligibleStep hk e ∅).prob x none)
    hs ((eligibleStep hk e ∅).prob_le_one x none)
  intro q hq
  have h := eligibleStep_uniform hk e ∅ x q ((activeCode_mark _).mp hq) (by simp)
  simpa only [hrem, activeListCount] using h

/-- With at least one active eligible coordinate, verified search fails with probability at most `1/6561`. -/
theorem eligibleStep_failure_small {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : M2Word n) (hs : 0 < activeListCount e x) :
    (eligibleStep hk e ∅).prob x none ≤ 1 / 6561 := by
  have hrem : MarkedEnumeration.remaining (activeWord e x) ∅ = activeListCount e x := by
    have h := MarkedEnumeration.remaining_add_card (x := activeWord e x) (E := ∅)
      (by simp [MarkedEnumeration.ValidSet])
    simpa only [Finset.card_empty, Nat.add_zero, activeListCount] using h
  have h := MarkedEnumeration.step_failure_le hk ∅ (activeWord e x) 0
    (by rw [hrem]; exact hs) (Nat.zero_le _)
  simpa only [eligibleStep_prob, Nat.cast_zero, zero_add, one_pow, mul_one] using h

/-- Every central active pivot yields valid balanced-or-terminal mass at least `1-1/6561`. -/
theorem eligibleAfterPivot_central_good {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) (hs : 128 ≤ activeListCount e x) {q : Fin k}
    (hq : q ∈ SeparatorRanks.centralMarks (activeWord e x)) :
    1 - (1 / 6561 : ℝ) ≤ eventMass (eligibleAfterPivot (e q)) x
      (EligibleGood (hostWindow n) (listMask e) x) := by
  exact (eligibleAfterPivot_correct (e q) x).trans
    (prob_le_eventMass (eligibleAfterPivot (e q)) x
      (EligibleGood (hostWindow n) (listMask e) x) (canonicalEligibleLabel x (e q))
      (central_canonical_eligible_good e he x hs hq))

/-- The actual high branch has at least one-third exactly valid progress probability. -/
theorem eligibleHigh_good_mass {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) (hs : 128 ≤ activeListCount e x) :
    (1 / 3 : ℝ) ≤ eventMass (eligibleHigh hk e) x
      (EligibleGood (hostWindow n) (listMask e) x) := by
  let P := eligibleStep hk e ∅
  let Good := EligibleGood (hostWindow n) (listMask e) x
  have hnone : P.prob x none ≤ 1 / 6561 := eligibleStep_failure_small hk e x (by omega)
  have hcentral := eligibleStep_central_mass hk e x (by omega)
  have hfail : eventMass (Preparation.pure (EligibleLabel.fail (n := n))) x Good = 0 := by
    rw [eventMass_pure]
    simp [Good, EligibleGood, EligibleLabel.LocalValid]
  rw [eligibleHigh, eventMass_bind, Fintype.sum_option, hfail, mul_zero, zero_add]
  have hsum : (1 - (1 / 6561 : ℝ)) *
      (∑ q ∈ SeparatorRanks.centralMarks (activeWord e x), P.prob x (some q)) ≤
      ∑ q, P.prob x (some q) * eventMass (eligibleAfterPivot (e q)) x Good := by
    calc
      _ = ∑ q ∈ SeparatorRanks.centralMarks (activeWord e x),
          P.prob x (some q) * (1 - (1 / 6561 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ ∑ q ∈ SeparatorRanks.centralMarks (activeWord e x),
          P.prob x (some q) * eventMass (eligibleAfterPivot (e q)) x Good :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (eligibleAfterPivot_central_good e he x hs hq) (P.prob_nonneg x _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun q _ _ => mul_nonneg (P.prob_nonneg x _) (eventMass_nonneg _ _ _))
  dsimp only [P, Good] at *
  nlinarith

/-- The 128-round enumeration reaches its high branch with probability at least `1-128/6561`
on every high-count input, including the threshold itself. -/
theorem eligibleCollect_high_mass {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : M2Word n) (hs : 128 ≤ activeListCount e x) :
    (∑ F, (eligibleCollect hk e 128).prob x (F, true)) ≤ 128 / 6561 := by
  have h := MarkedEnumeration.collect_failure_le hk 128 ∅ (activeWord e x)
    (by simp [MarkedEnumeration.ValidSet]) 0 (by simpa only [activeListCount, Finset.card_empty, zero_add, Nat.add_zero] using hs)
  change (∑ F, (eligibleCollect hk e 128).prob x (F, true)) ≤ _ at h
  norm_num at h ⊢
  exact h

/-- The complete actual eligible separator has at least one-quarter valid progress mass
on every input with at least 128 active eligible coordinates. -/
theorem eligibleSeparator_good_mass {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : StrictMono e) (x : M2Word n) (hs : 128 ≤ activeListCount e x) :
    (1 / 4 : ℝ) ≤ eventMass (eligibleSeparator hk e) x
      (EligibleGood (hostWindow n) (listMask e) x) := by
  let E := eligibleCollect hk e 128
  let Good := EligibleGood (hostWindow n) (listMask e) x
  have hearly := eligibleCollect_high_mass hk e x hs
  have hnorm := E.sum_prob x
  rw [Fintype.sum_prod_type] at hnorm
  simp only [Fintype.sum_bool] at hnorm
  rw [Finset.sum_add_distrib] at hnorm
  have hhigh := eligibleHigh_good_mass hk e he x hs
  rw [eligibleSeparator, eventMass_bind, Fintype.sum_prod_type]
  have hsum : (∑ F, E.prob x (F, false) * (1 / 3 : ℝ)) ≤
      ∑ F, ∑ b : Bool, E.prob x (F, b) * eventMass
        (if b then lowPairList (F.toList.map e) else eligibleHigh hk e) x Good := by
    apply Finset.sum_le_sum
    intro F _
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have ha := mul_le_mul_of_nonneg_left hhigh (E.prob_nonneg x (F, false))
    have hb := mul_nonneg (E.prob_nonneg x (F, true))
      (eventMass_nonneg (lowPairList (F.toList.map e)) x Good)
    linarith
  rw [← Finset.sum_mul] at hsum
  dsimp only [E, Good] at *
  linarith

/-- The same operational progress theorem in the root preparation's host-validity convention. -/
theorem eligibleSeparator_host_progress {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : StrictMono e) (x : M2Word n) (hs : 128 ≤ activeListCount e x) :
    (1 / 4 : ℝ) ≤ ∑ p, if p.Valid (listMask e) 128 x ∧
      EligibleProgress (hostWindow n) (listMask e) x p then
        (eligibleSeparator hk e).prob x p else 0 := by
  have h := eligibleSeparator_good_mass hk e he x hs
  unfold eventMass at h
  have heq : (∑ p, if p.Valid (listMask e) 128 x ∧
      EligibleProgress (hostWindow n) (listMask e) x p then
        (eligibleSeparator hk e).prob x p else 0) =
      ∑ p, if EligibleGood (hostWindow n) (listMask e) x p then
        (eligibleSeparator hk e).prob x p else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hv : p.Valid (listMask e) 128 x ∧
        EligibleProgress (hostWindow n) (listMask e) x p
    · have hg : EligibleGood (hostWindow n) (listMask e) x p :=
        ⟨(EligibleLabel.valid_iff_local_host _ _ _ _).mp hv.1, hv.2⟩
      simp only [ite_eq_left hv, ite_eq_left hg]
    · have hg : ¬EligibleGood (hostWindow n) (listMask e) x p := by
        intro hg
        exact hv ⟨(EligibleLabel.valid_iff_local_host _ _ _ _).mpr hg.1, hg.2⟩
      simp only [ite_eq_right hv, ite_eq_right hg]
  rw [heq]
  exact h

end MonoidProduct.M2
