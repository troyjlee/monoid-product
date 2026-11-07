import MonoidProduct.Dyck.FixedHeight.EligibleBaseConstruction
import MonoidProduct.Dyck.FixedHeight.EligibleBaseVolume

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Unconditional carrier-preserving level-one eligible dual

The public carrier supplies all reciprocal scales and density bounds; arbitrary
subsets supply eligibility. The original physical word is never masked, so an
ineligible active letter still blocks a claimed successor. The same exact family
satisfies both input-dependent load estimates.
-/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 Matrix QuantumQueryComplexity MonoidProduct.Infix

/-- Concrete physical eligible preparation lifts to a larger public carrier merely
by monotonicity of its load budget. No density or recursive dual is assumed here. -/
theorem exists_carrierWindowGramData {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hk : 0 < eligibleSize J S.starts) :
    Nonempty (EligibleSeparatorGramData n J S 128 8000000000000 (1 / 4)) := by
  obtain ⟨D⟩ := M2.exists_eligibleWindowGramData J S.starts hhi hk
  refine ⟨{
    mass := D.mass
    prep := D.prep
    mass_psd := D.mass_psd
    prep_psd := D.prep_psd
    normalized := D.normalized
    supported := D.supported
    prep_factor := D.prep_factor
    prep_load := ?_
    no_small_split := D.no_small_split
    progress := D.progress
  }⟩
  intro side x
  apply (D.prep_load side x).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsize : (eligibleSize J S.starts : ℝ) ≤ carrierSize J S := by
    exact_mod_cast startsSize_le J S
  exact add_le_add hsize le_rfl

/-- The strengthened level-one base has an actual finite physical-query family,
with carrier-dependent scales and eligibility-dependent activity and volume. -/
theorem exists_concreteEligibleProfileFamily (n b : ℕ) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) :
    ∃ F : EligibleFamily n J S, F.Feasible ∧
      F.Profile b 64040000000000003 32000000000000001 := by
  apply exists_eligibleProfileFamily_of_separatorData n b 128 J S
    8000000000000 (1 / 4) 64040000000000003 32000000000000001
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hD
  intro H hH hk
  exact exists_carrierWindowGramData H S (hH.2.trans hhi) hk

/-- One exact physical-query dual simultaneously has negative load
`K sqrt(k + V₀)` and positive load `K sqrt(b k) / sqrt(r₁)`, for arbitrary
eligible starts inside the fixed carrier. Here `V₀` uses half-open outgoing gaps. -/
theorem exists_volumeSensitiveFamily :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S →
      ∃ F : EligibleFamily n J S, F.Feasible ∧
        (∀ x, eligiblePredicate J S x = false →
          F.load x ≤ K * Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S)) ∧
        (∀ x, eligiblePredicate J S x = true →
          F.load x ≤ K * Real.sqrt ((b : ℝ) * carrierSize J S) /
            Real.sqrt (localResetCount x J S : ℝ)) := by
  refine ⟨64040000000000003, by norm_num, ?_⟩
  intro n b J S hhi hD
  obtain ⟨F, hF, hneg, hpos⟩ := exists_concreteEligibleProfileFamily n b J S hhi hD
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (separatorProfile_le 64040000000000003 32000000000000001
        (by norm_num) (localActiveCount x J S))
      (Real.sqrt_nonneg ((carrierSize J S : ℝ) + localVolume x J S))
    exact (hneg x hx).trans (by convert h using 1; ring)
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (eligiblePositiveProfile_le 64040000000000003 32000000000000001
        (localActiveCount x J S) (localResetCount x J S) (by norm_num))
      (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S))
    exact (hpos x hx).trans (by convert h using 1; ring)

/-- The unconditional base in the source's closed-successor volume convention.
The same family satisfies both bounds; replacing half-open volume by closed volume
requires no enlargement of the universal constant. Upper carrier density is not needed. -/
theorem exists_closedVolumeSensitiveFamily :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S →
      ∃ F : EligibleFamily n J S, F.Feasible ∧
        (∀ x, eligiblePredicate J S x = false →
          F.load x ≤ K * Real.sqrt ((carrierSize J S : ℝ) +
            closedVolume (extendWord x) J S.starts)) ∧
        (∀ x, eligiblePredicate J S x = true →
          F.load x ≤ K * Real.sqrt ((b : ℝ) * carrierSize J S) /
            Real.sqrt (localResetCount x J S : ℝ)) := by
  obtain ⟨K, hK, h⟩ := exists_volumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD
  obtain ⟨F, hF, hn, hp⟩ := h n b J S hhi hD
  refine ⟨F, hF, ?_, hp⟩
  intro x hx
  apply (hn x hx).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  exact_mod_cast volume_le_closedVolume (extendWord x) J S.starts

/-- Compatibility form of the unconditional base using the existing physical
eligible-family type. The public carrier controls costs but does not mask input letters. -/
theorem exists_closedVolumeSensitivePhysicalFamily :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S →
      ∃ F : M2.EligibleFamily n J S.starts, F.Feasible ∧
        (∀ x, M2.eligiblePredicate J S.starts x = false →
          F.load x ≤ K * Real.sqrt ((carrierSize J S : ℝ) +
            closedVolume (extendWord x) J S.starts)) ∧
        (∀ x, M2.eligiblePredicate J S.starts x = true →
          F.load x ≤ K * Real.sqrt ((b : ℝ) * carrierSize J S) /
            Real.sqrt (M2.localResetCount x J S.starts : ℝ)) := by
  obtain ⟨K, hK, h⟩ := exists_closedVolumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD
  obtain ⟨F, hF, hn, hp⟩ := h n b J S hhi hD
  exact ⟨F.toPhysical, F.toPhysical_feasible hF, hn, hp⟩

end MonoidProduct.FixedHeight.CarrierBase
