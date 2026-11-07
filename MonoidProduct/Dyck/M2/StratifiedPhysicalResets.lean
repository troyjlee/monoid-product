import MonoidProduct.Dyck.M2.StratifiedPhysical
import MonoidProduct.Dyck.M2.EligibleListResetCount
import MonoidProduct.Dyck.M2.ResetGeometryReindex

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact physical reset counts under independent stratified masks

Each reset start is a genuine physical source position. Multiple starts in
one block are retained in the finite set; at most one can be selected by that
block's mask. No reset-rank oracle is used by these identities.
-/
namespace MonoidProduct.M2
open scoped BigOperators

/-- Actual physical reset starts represented by block and offset. -/
noncomputable def physicalResetSites {k b : ℕ} (x : Fin (k * b) → LazyLetter) :
    Finset (StratifiedSite k b) :=
  Finset.univ.filter fun q => resetAt x (finProdFinEquiv q) = true

/-- The identity coordinate list is the entire physical host mask. -/
theorem listMask_id (n : ℕ) : listMask (id : Fin n → Fin n) = Finset.range n := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr i.isLt
  · intro ht
    exact Finset.mem_image.mpr ⟨⟨t, Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩

/-- Full physical reset count is the exact indicator sum over all source starts. -/
theorem resetCount_eq_sum {n : ℕ} (x : Fin n → LazyLetter) :
    (resetCount x : ℝ) = ∑ i, if resetAt x i = true then (1 : ℝ) else 0 := by
  have h := eligibleResetCount_list_sum (id : Fin n → Fin n) Function.injective_id x
  simpa only [id_eq, listMask_id, resetCount] using h

/-- The finite block-coordinate reset set has exactly the actual physical count. -/
theorem physicalResetSites_card {k b : ℕ} (x : Fin (k * b) → LazyLetter) :
    (physicalResetSites x).card = resetCount x := by
  have h : ((physicalResetSites x).card : ℝ) = (resetCount x : ℝ) := by
    rw [resetCount_eq_sum]
    simp only [physicalResetSites, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    exact Equiv.sum_comp finProdFinEquiv (fun i => if resetAt x i = true then (1 : ℝ) else 0)
  exact_mod_cast h

/-- Stratified finite-site counting equals physical eligible-reset counting exactly. -/
theorem stratifiedResetCount_physical {k b : ℕ} (x : Fin (k * b) → LazyLetter)
    (σ : StratifiedMask k b) :
    stratifiedResetCount (physicalResetSites x) σ =
      eligibleResetCount (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
  have h : (stratifiedResetCount (physicalResetSites x) σ : ℝ) =
      (eligibleResetCount (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by
    rw [stratifiedResetCount_eq_sum]
    change _ = (eligibleResetCount (extendWord x) (hostWindow (k * b)) (listMask (stratifiedEmb σ)) : ℝ)
    rw [eligibleResetCount_list_sum _ (stratifiedEmb_strictMono σ).injective]
    simp only [physicalResetSites, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have he (j : Fin b) :
        (if resetAt x (finProdFinEquiv (i, j)) = true then
          if σ.Selects (i, j) then (1 : ℝ) else 0 else 0) =
        if σ i = j then (if resetAt x (stratifiedEmb σ i) = true then (1 : ℝ) else 0) else 0 := by
      by_cases hj : σ i = j
      · subst j
        have hsel : σ.Selects (i, σ i) := rfl
        simp only [hsel, ite_true]
        rfl
      · have hsel : ¬σ.Selects (i, j) := hj
        simp only [hsel, hj, ite_false, ite_self]
    simp_rw [he]
    simp
  exact_mod_cast h

/-- The average actual eligible reset count is exactly `m/b`. -/
theorem stratifiedPhysicalResetCount_average {k b : ℕ} (hb : 0 < b)
    (x : Fin (k * b) → LazyLetter) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      (eligibleResetCount (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) =
      (resetCount x : ℝ) / b := by
  simp_rw [← stratifiedResetCount_physical]
  simpa only [physicalResetSites_card] using stratified_average_resetCount hb (physicalResetSites x)

/-- A sufficient unconditional lower tail for actual physical eligible-reset counts. -/
theorem stratifiedPhysicalResetCount_lower_tail {k b : ℕ} (hb : 0 < b)
    (x : Fin (k * b) → LazyLetter) (hm : 0 < resetCount x) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      if (eligibleResetCount (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) <
        ((resetCount x : ℝ) / b) / 2 then 1 else 0) ≤ 4 / ((resetCount x : ℝ) / b) := by
  simp_rw [← stratifiedResetCount_physical]
  simpa only [physicalResetSites_card] using stratified_reset_lower_tail hb (physicalResetSites x)
    (by simpa only [physicalResetSites_card] using hm)

end MonoidProduct.M2
