import MonoidProduct.Dyck.FixedHeight.GeneralEligibleNative

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralZero
open MonoidProduct.M2 CarrierBase QuantumQueryComplexity MonoidProduct.Infix
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Eligible physical coordinates in a finite input word. -/
noncomputable def sites (n : ℕ) (J : Window) (S : PublicMask) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val ∈ eligible J S.starts

/-- Active eligible physical coordinates, with identities retained in the oracle. -/
noncomputable def active {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) : Finset (Fin n) :=
  (sites n J S).filter fun i => x i ≠ none

/-- Literal finite coordinates count exactly the eligible level-zero events. -/
theorem active_card {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (x : M2Word n) :
    (active J S x).card = liftCount 0 J S x := by
  rw [liftCount, eventCount_zero]
  unfold activeEligibleCount
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [active, sites, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mem_eligibleActive.mpr ⟨hi.1, by simpa only [extendWord_fin] using hi.2⟩
  · intro i hi j hj hij
    exact Fin.ext hij
  · intro i hi
    obtain ⟨hi, hx⟩ := mem_eligibleActive.mp hi
    have hn : i < n := (mem_eligible.mp hi).2.2.trans_le hhi
    refine ⟨⟨i, hn⟩, ?_, rfl⟩
    simp only [active, sites, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi, by simpa only [← extendWord_fin x (⟨i,hn⟩ : Fin n)] using hx⟩

/-- Eligible finite positions never exceed the public carrier count. -/
theorem sites_card_le (n : ℕ) (J : Window) (S : PublicMask) :
    (sites n J S).card ≤ carrierSize J S := by
  apply (Finset.card_le_card_of_injOn (f := fun i : Fin n => i.val) ?_ ?_).trans (startsSize_le J S)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj hij
    exact Fin.ext hij

/-- Public fourth-root scaling balances positive and negative OR loads. -/
noncomputable def scale (J : Window) (S : PublicMask) : ℝ :=
  Real.sqrt (Real.sqrt (carrierSize J S : ℝ))

/-- One scalar coordinate per original query; positive inputs spread evenly
over all active eligible sites, while negative inputs use reciprocal scaling. -/
noncomputable abbrev family (n : ℕ) (J : Window) (S : PublicMask) : EligibleLiftFamily n 0 J S where
  dim := Unit
  fintypeDim := inferInstance
  vec x i _ := if eventPredicate 0 J S x then
    if i ∈ active J S x then scale J S / (active J S x).card else 0
  else if i ∈ sites n J S then (scale J S)⁻¹ else 0

/-- The physical OR family satisfies exact opposite-output filtered constraints. -/
theorem family_feasible (n : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) :
    (family n J S).Feasible := by
  intro x y hx hy
  have hr : 0 < (active J S x).card := by
    rw [active_card J S hhi]
    exact eventPredicate_true.mp hx
  have hy0 : active J S y = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [active_card J S hhi]
    exact eventPredicate_false.mp hy
  have hk : 0 < carrierSize J S := by
    exact hr.trans_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans (sites_card_le n J S))
  have hs : scale J S ≠ 0 := by unfold scale; positivity
  have hrR : ((active J S x).card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hterm (i : Fin n) :
      (if x i = y i then 0 else ∑ a, (family n J S).vec x i a * (family n J S).vec y i a) =
      if i ∈ active J S x then (1:ℝ) / (active J S x).card else 0 := by
    by_cases hi : i ∈ active J S x
    · have hsite := (Finset.mem_filter.mp hi).1
      have hxi := (Finset.mem_filter.mp hi).2
      have hyi : y i = none := by
        by_contra h
        have hh : i ∈ active J S y := Finset.mem_filter.mpr ⟨hsite,h⟩
        rw [hy0] at hh
        exact Finset.notMem_empty _ hh
      have hxy : x i ≠ y i := by simpa only [hyi] using hxi
      simp [hxy, family, hx, hy, hi, hsite, Finset.card_univ, Fintype.card_unique]
      field_simp
    · simp [family, hx, hy, hi]
  change filteredSum _ _ x y = 1
  unfold filteredSum
  simp_rw [hterm]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel hrR

/-- Exact negative load of the same family. -/
theorem family_negative_load {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (hx : eventPredicate 0 J S x = false) :
    (family n J S).load x = (sites n J S).card * (scale J S)⁻¹^2 := by
  simp [EligibleLiftFamily.load, family, hx, ← sq, ← Finset.sum_filter, Finset.card_univ, Fintype.card_unique]


/-- Exact positive load, retaining its inverse multiplicity saving. -/
theorem family_positive_load {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (hx : eventPredicate 0 J S x = true) :
    (family n J S).load x = (active J S x).card *
      (scale J S / (active J S x).card)^2 := by
  simp [EligibleLiftFamily.load, family, hx, ← sq, ← Finset.sum_filter, Finset.card_univ, Fintype.card_unique]


/-- Negative inputs have load at most the square root of the public carrier size. -/
theorem family_negative_bound {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (hx : eventPredicate 0 J S x = false) :
    (family n J S).load x ≤ Real.sqrt (carrierSize J S : ℝ) := by
  rw [family_negative_load J S x hx, inv_pow]
  have hscale : scale J S ^ 2 = Real.sqrt (carrierSize J S : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [hscale]
  by_cases hk : carrierSize J S = 0
  · simp [hk]
  · have hp : 0 < Real.sqrt (carrierSize J S : ℝ) := by positivity
    apply (mul_inv_le_iff₀ hp).mpr
    have hc : ((sites n J S).card:ℝ) ≤ carrierSize J S := by
      exact_mod_cast sites_card_le n J S
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (carrierSize J S))]

/-- The same positive-input vectors save a full inverse active multiplicity. -/
theorem family_positive_bound {n b : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hb : 0 < b) (x : M2Word n) (hx : eventPredicate 0 J S x = true) :
    (family n J S).load x ≤ Real.sqrt ((b:ℝ) * carrierSize J S) *
      multiplicityEnvelope 1 (liftCount 0 J S x) := by
  have hr : 0 < (active J S x).card := by
    rw [active_card J S hhi]
    exact eventPredicate_true.mp hx
  have hrR : ((active J S x).card:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have he : ((active J S x).card:ℝ) *
      (scale J S / (active J S x).card)^2 = scale J S ^ 2 / (active J S x).card := by
    field_simp
  rw [family_positive_load J S x hx, he]
  have hscale : scale J S ^ 2 = Real.sqrt (carrierSize J S : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [hscale, active_card J S hhi]
  simp only [multiplicityEnvelope, Real.rpow_neg_one, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [Nat.cast_nonneg (α := ℝ) (carrierSize J S)]

/-- A direct physical OR witness at level zero, with absolute coefficients one
and inverse-multiplicity exponent one. Only positivity of the public scale is used. -/
noncomputable def witness (G D : ℕ) : GeneralEligibleWitness 0 G D where
  negative := fun _ => 1
  positive := fun _ => 1
  exponent := 1
  negative_pos := fun _ => by norm_num
  positive_pos := fun _ => by norm_num
  exponent_nonneg := by norm_num
  witness := fun n _ J S _ _ => family n J S
  feasible := fun n _ J S hhi _ => family_feasible n J S hhi
  negative_load := by
    intro n b J S hhi hD x hx
    simpa [liftVolume, lowerEventVolume] using family_negative_bound J S x hx
  positive_load := by
    intro n b J S hhi hD x hx
    simpa only [one_mul] using family_positive_bound J S hhi hD.scale_pos x hx

/-- The direct level-zero physical witness supplies actual native detectors. -/
noncomputable def native (G D : ℕ) : GeneralNativeDetector 0 G D := (witness G D).toNative

end MonoidProduct.FixedHeight.GeneralZero
