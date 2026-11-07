import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerCharge
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerIsolation
import MonoidProduct.Dyck.FixedHeight.GeneralFinderSupport

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable
variable {q G Δ : ℕ}

/-- Strip only the recorded mask from the real fresh isolation preparation. -/
noncomputable def sampledProductHulls
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  (preparation B F p hJ t).relabel Prod.snd

/-- The measured output law is the real stratified average of finder laws. -/
theorem sampledProductHulls_prob
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ)
    (x : Word n) (e : Option (SourceHull n)) :
    (sampledProductHulls B F p hJ t).prob x e =
      stratifiedAverage (fun σ => (branch B F p hJ t σ).prob x e) := by
  have hevent {O : Type} [Fintype O] [DecidableEq O]
      (P : Preparation (Fin n) LazyLetter O) (v : O) :
      prepEventMass P x (fun o => o=v) = P.prob x v := by
    unfold prepEventMass
    rw [Finset.sum_eq_single v]
    · simp
    · intro o _ ho
      simp [ho]
    · simp
  rw [← hevent]
  rw [sampledProductHulls, prepEventMass_relabel, preparation_event]
  simp only [hevent]

/-- Every supported measured hull obeys both physical-host and public-volume
span caps, even if the sampled event claim is false. -/
theorem sampledProductHulls_span
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ)
    (x : Word n) (e : SourceHull n)
    (he : 0 < (sampledProductHulls B F p hJ t).prob x (some e)) :
    eventHullWidth e.1 e.2.1 ≤ min p.J.length (allowance p) := by
  by_contra hn
  have hz (σ : p.Seed) : (branch B F p hJ t σ).prob x (some e) = 0 := by
    apply le_antisymm ?_ ((branch B F p hJ t σ).prob_nonneg x _)
    apply le_of_not_gt
    intro hp
    have hs := GeneralFinder.extremal_supported_span B F q le_rfl false p.scale (allowance p)
      p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t x e hp
    apply hn
    apply le_min
    · have hlo := hs.1.1
      have hhi := hs.1.2
      dsimp [eventHullWidth, Window.length, SourceHull.event] at *
      omega
    · exact hs.2.2.2
  rw [sampledProductHulls_prob] at he
  simp only [hz, stratifiedAverage_const p.thinning_pos] at he
  exact (lt_irrefl 0) he

/-- Actual all-history finder work retains every lower-height coefficient and
its exact physical fourth-root allowance. -/
theorem sampledProductHulls_cost
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n) :
    (sampledProductHulls B F p hJ t).cost x ≤
      GeneralFinder.workCoefficient B F p.scale q le_rfl * ((t:ℝ)+64) *
        finderRoot p.J.length (allowance p) := by
  change (preparation B F p hJ t).cost x ≤ _
  rw [GeneralIsolation.preparation_cost]
  apply (stratifiedAverage_mono (fun σ : p.Seed =>
    GeneralFinder.extremal_cost B F q le_rfl false p.scale (allowance p)
      p.J (p.selected σ) hJ p.hi_le (p.selected_density σ)
      (selected_size_le_allowance p σ) t x)).trans_eq
  exact stratifiedAverage_const p.thinning_pos _

/-- Native isolation and total signed-hull validity preserve the physical
fourth-root finder and square-root span estimates on all measurement histories. -/
theorem sampledProductHulls_charge (D : LowerProductDual q)
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (M t : ℕ) (x : Word n) :
    preparationCharge (productHulls (q:=q) (sampledProductHulls B F p hJ t)) x
      (finalValidityCost (B q le_rfl) D M) ≤
      2 * GeneralFinder.workCoefficient B F p.scale q le_rfl * ((t:ℝ)+64) *
        finderRoot p.J.length (allowance p) +
      eventValidityConstant D * Real.sqrt (min p.J.length (allowance p):ℝ) := by
  have hc := sampledProductHulls_cost B F p hJ t x
  have hv := productHulls_charge_le (B q le_rfl) D
    (sampledProductHulls B F p hJ t) M (min p.J.length (allowance p)) x
    (sampledProductHulls_span B F p hJ t x)
  simp only [Nat.cast_min] at hv
  nlinarith

end MonoidProduct.FixedHeight.GeneralTerminal
