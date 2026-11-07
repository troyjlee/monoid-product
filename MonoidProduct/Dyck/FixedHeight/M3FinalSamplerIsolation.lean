import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerPhysical
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalSound
import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolationProbability

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual central level-two isolation in the final M₃ sampler

The fresh mask acts on physical positions. Its unique event is found by the
actual arbitrary-carrier physical finder. The only discarded mass is the
unconditional selected-volume tail and the native finder's proved error.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleTwoPhysicalStage EligibleOneIsolation
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Original level-two event starts, before drawing the fresh physical mask. -/
noncomputable def m3FinalSources {n : ℕ} (p : Parameters n) (x : Word n) : Finset ℕ :=
  eligibleEventStarts (extendWord x) p.J (denseMask p.J).starts 2

/-- Every target event starts on the original dense physical carrier. -/
theorem m3FinalSources_subset {n : ℕ} (p : Parameters n) (x : Word n) :
    m3FinalSources p x ⊆ (denseMask p.J).carrier :=
  fun _ h => (denseMask p.J).subset (Finset.mem_inter.mp h).2

/-- The final hull allowance is positive and includes every selected carrier. -/
theorem m3FinalHullAllowance_pos {n : ℕ} (p : Parameters n) : 0 < m3FinalHullAllowance p := by
  have := p.volumeBudget_pos
  unfold m3FinalHullAllowance
  omega

/-- A measured signed level-two hull starts in the specified original central set. -/
def M3HullIn {n : ℕ} (J : Window) (C : Finset ℕ) (x : Word n) : Option (SourceHull n) → Prop
  | none => False
  | some e => IsEvent (extendWord x) 2 e.event ∧ e.event.Within J ∧ e.event.start ∈ C

/-- Unique physical isolation and the actual selected-volume event force the
canonical native finder to return the isolated signed event with high probability. -/
theorem m3FinalHullBranch_isolated {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (σ : p.Seed) (x : Word n) (C : Finset ℕ) (hCR : C ⊆ m3FinalSources p x)
    (hiso : IsolatesIn p.thinning_pos σ (m3FinalSources p x) C)
    (hV : liftVolume 2 p.J (p.selected σ) x ≤ m3FinalHullAllowance p) :
    1-EligibleTwoFinder.physicalError t ≤
      prepEventMass (m3FinalHullBranch p hJ t σ) x (M3HullIn p.J C x) := by
  obtain ⟨a,haC,haSel,hunique⟩ := hiso
  have haR := hCR haC
  have haThin : a ∈ eligibleEventStarts (extendWord x) p.J (p.selected σ).starts 2 := by
    rw [Parameters.selected,eligibleEventStarts_thin]
    exact Finset.mem_inter.mpr ⟨haR,haSel⟩
  have hp : eventPredicate 2 p.J (p.selected σ) x = true := by
    rw [eventPredicate_true]
    exact Finset.card_pos.mpr ⟨a,haThin⟩
  obtain ⟨e,he⟩ := EligibleTwoFinder.physicalFinderSpec_positive p.B (m3FinalHullAllowance p)
    p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) x hV hp
  obtain ⟨hev,heJ,heS⟩ := EligibleTwoFinder.physicalFinderSpec_some_valid p.B
    (m3FinalHullAllowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) x hV e he
  have heR : e.event.start ∈ m3FinalSources p x := mem_eligibleEventStarts.mpr
    ⟨(Finset.mem_inter.mp heS).1,e.event,hev,rfl,heJ⟩
  have hcentral : e.event.start ∈ C := by
    have hs := hunique e.event.start heR (Finset.mem_inter.mp heS).2
    simpa only [hs] using haC
  have hgood := EligibleTwoFinder.physicalFinder_correct eligibleTwoNativeFamily p.B
    (m3FinalHullAllowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t x hV
  rw [he] at hgood
  exact hgood.trans (prepEventMass_ge_label _ _ _ (some e) ⟨hev,heJ,hcentral⟩)

/-- Central unique isolation loses only the unconditional U₂/B volume tail and
the real native finder error. No successful seed or hidden event oracle is supplied. -/
theorem m3FinalSampledHulls_isolation_probability {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n)
    (C : Finset ℕ) (hCR : C ⊆ m3FinalSources p x)
    (hcentral : (m3FinalSources p x).card ≤ 3*C.card)
    (c : ℝ) (hc : c ≤ (m3FinalSources p x).card/(p.B:ℝ))
    (hmu : (m3FinalSources p x).card/(p.B:ℝ) ≤ 1/2) :
    c/6-((liftVolume 2 p.J (denseMask p.J) x:ℝ)/p.B)/m3FinalHullAllowance p-
      EligibleTwoFinder.physicalError t ≤
      prepEventMass (m3FinalSampledHulls p hJ t) x (M3HullIn p.J C x) := by
  have hA : (0:ℝ) < m3FinalHullAllowance p := by exact_mod_cast m3FinalHullAllowance_pos p
  have he : 0 ≤ EligibleTwoFinder.physicalError t := by unfold EligibleTwoFinder.physicalError; positivity
  have hi := central_isolation_probability p.thinning_pos (m3FinalSources_subset p x)
    hCR hcentral c hc hmu
  have hp := stratifiedAverage_mono (fun σ : p.Seed => show
      (if IsolatesIn p.thinning_pos σ (m3FinalSources p x) C then (1:ℝ) else 0)-
        (1/(m3FinalHullAllowance p:ℝ))*(liftVolume 2 p.J (p.selected σ) x:ℝ)-
          EligibleTwoFinder.physicalError t ≤
        prepEventMass (m3FinalHullBranch p hJ t σ) x (M3HullIn p.J C x) from by
    have hv0 : 0 ≤ (1/(m3FinalHullAllowance p:ℝ))*(liftVolume 2 p.J (p.selected σ) x:ℝ) := by positivity
    have hp0 := (prepEventMass_bounds (m3FinalHullBranch p hJ t σ) x (M3HullIn p.J C x)).1
    by_cases hiso : IsolatesIn p.thinning_pos σ (m3FinalSources p x) C
    · rw [if_pos hiso]
      by_cases hv : liftVolume 2 p.J (p.selected σ) x ≤ m3FinalHullAllowance p
      · have h := m3FinalHullBranch_isolated p hJ t σ x C hCR hiso hv
        linarith
      · have hWr : (m3FinalHullAllowance p:ℝ) ≤ liftVolume 2 p.J (p.selected σ) x := by
          exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hv))
        have hdiv : (1:ℝ) ≤ (1/(m3FinalHullAllowance p:ℝ))*(liftVolume 2 p.J (p.selected σ) x:ℝ) := by
          simpa only [one_div_mul_eq_div] using (one_le_div hA).mpr hWr
        linarith
    · rw [if_neg hiso]
      linarith)
  rw [stratifiedAverage_sub,stratifiedAverage_sub,stratifiedAverage_mul,
    stratifiedAverage_const p.thinning_pos] at hp
  have hmean : stratifiedAverage (fun σ : p.Seed => (liftVolume 2 p.J (p.selected σ) x:ℝ)) =
      liftVolume 2 p.J (denseMask p.J) x/(p.B:ℝ) := lowerEventVolume_average _ _ _ p.thinning_pos _
  rw [hmean] at hp
  rw [m3FinalSampledHulls_event]
  have heq : (1/(m3FinalHullAllowance p:ℝ))*(liftVolume 2 p.J (denseMask p.J) x/(p.B:ℝ)) =
      ((liftVolume 2 p.J (denseMask p.J) x:ℝ)/p.B)/m3FinalHullAllowance p := by ring
  rw [heq] at hp
  linarith

end MonoidProduct.FixedHeight
