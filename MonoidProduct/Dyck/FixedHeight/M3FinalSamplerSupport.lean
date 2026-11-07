import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerPhysical
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderSupport
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public all-history support and cost for final fresh hull sampling -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleTwoPhysicalStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Exact averaged native output probability for the fresh physical hull sampler. -/
theorem m3FinalSampledHulls_prob {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : Word n) (e : Option (SourceHull n)) :
    (m3FinalSampledHulls p hJ t).prob x e =
      stratifiedAverage (fun σ => (m3FinalHullBranch p hJ t σ).prob x e) := by
  classical
  have h := m3FinalSampledHulls_event p hJ t x (fun o => o=e)
  have hevent (Q : Preparation (Fin n) LazyLetter (Option (SourceHull n))) :
      prepEventMass Q x (fun o => o=e) = Q.prob x e := by
    unfold prepEventMass
    rw [Finset.sum_eq_single e]
    · simp
    · intro o _ ho
      simp [ho]
    · simp
  simpa only [hevent] using h

/-- Every supported signed hull obeys the public physical-span cap, even when
its event claim is false or the selected volume promise fails. -/
theorem m3FinalSampledHulls_span {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : Word n) (e : SourceHull n)
    (he : 0 < (m3FinalSampledHulls p hJ t).prob x (some e)) :
    eventHullWidth e.1 e.2.1 ≤ min p.J.length (m3FinalHullAllowance p) := by
  classical
  by_contra hn
  have hz (σ : p.Seed) : (m3FinalHullBranch p hJ t σ).prob x (some e) = 0 := by
    apply le_antisymm ?_ ((m3FinalHullBranch p hJ t σ).prob_nonneg x _)
    apply le_of_not_gt
    intro hp
    exact hn (EligibleTwoFinder.physicalFinder_span eligibleTwoNativeFamily p.B
      (m3FinalHullAllowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t x e hp)
  rw [m3FinalSampledHulls_prob] at he
  simp only [hz,stratifiedAverage_const p.thinning_pos] at he
  exact (lt_irrefl 0) he

/-- Every selected carrier is bounded by the original public allowance. -/
theorem m3FinalSelected_size_le {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) ≤ m3FinalHullAllowance p :=
  (p.selected_size_le σ).trans (Nat.le_add_right _ _)

/-- The actual fresh sampler obeys the all-input physical fourth-root finder cap. -/
theorem m3FinalSampledHulls_cost {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : Word n) : (m3FinalSampledHulls p hJ t).cost x ≤
      32*EligibleTwoFinder.physicalLocalConstant eligibleTwoNativeFamily p.B*((t:ℝ)+64)*
        finderRoot p.J.length (m3FinalHullAllowance p) := by
  change (m3FinalSampledHullHistory p hJ t).cost x ≤ _
  rw [m3FinalSampledHullHistory,stratifiedPreparation_cost]
  apply (stratifiedAverage_mono (fun σ : p.Seed =>
    EligibleTwoFinder.physicalFinder_cost eligibleTwoNativeFamily p.B (m3FinalHullAllowance p)
      p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) (m3FinalSelected_size_le p σ) t x)).trans_eq
  exact stratifiedAverage_const p.thinning_pos _

/-- Native finder work and exact total hull validity retain the same fourth-root
physical allowance, with no conditioning on successful seeds. -/
theorem m3FinalSampledHulls_charge {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (M t : ℕ) (x : Word n) :
    preparationCharge (m3FinalHulls (m3FinalSampledHulls p hJ t)) x (m3FinalValidityCost M) ≤
      64*EligibleTwoFinder.physicalLocalConstant eligibleTwoNativeFamily p.B*((t:ℝ)+64)*
        finderRoot p.J.length (m3FinalHullAllowance p)+
          eventTwoValidityConstant*Real.sqrt (min p.J.length (m3FinalHullAllowance p):ℝ) := by
  have hc := m3FinalSampledHulls_cost p hJ t x
  have hv := m3FinalHulls_charge_le (m3FinalSampledHulls p hJ t) M
    (min p.J.length (m3FinalHullAllowance p)) x (m3FinalSampledHulls_span p hJ t x)
  simp only [Nat.cast_min] at hv
  linarith

end MonoidProduct.FixedHeight
