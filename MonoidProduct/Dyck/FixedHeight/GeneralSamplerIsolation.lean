import MonoidProduct.Dyck.FixedHeight.GeneralSamplerScaleAccuracy
import MonoidProduct.Dyck.FixedHeight.GeneralFinderSemantic
import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysicalCorrect
import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysicalCost
import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolationProbability

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh isolation for every physical event height -/
namespace MonoidProduct.FixedHeight.GeneralIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G D n : ℕ}

/-- The public cap includes all selected addresses and the higher-volume budget. -/
def allowance (p : Parameters G D n) : ℕ := p.sizeCap + p.volumeBudget

theorem allowance_pos (p : Parameters G D n) : 0 < allowance p := by
  have := p.volumeBudget_pos
  unfold allowance
  omega

theorem selected_size_le_allowance (p : Parameters G D n) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) ≤ allowance p :=
  (p.selected_size_le σ).trans (Nat.le_add_right _ _)

/-- The literal original event starts appear only in the analysis. -/
noncomputable def sources (q : ℕ) (p : Parameters G D n) (x : Word n) : Finset ℕ :=
  eligibleEventStarts (extendWord x) p.J p.S.starts q

theorem sources_subset (q : ℕ) (p : Parameters G D n) (x : Word n) :
    sources q p x ⊆ p.S.carrier := fun _ h => p.S.subset (Finset.mem_inter.mp h).2

theorem sources_card (q : ℕ) (p : Parameters G D n) (x : Word n) :
    (sources q p x).card = liftCount q p.J p.S x := rfl

/-- Every branch runs the already constructed physical finder, never a hidden
index or rank oracle. All lower products are explicit induction inputs. -/
noncomputable def branch (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (σ : p.Seed) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  GeneralFinder.extremal B F q le_rfl false p.scale (allowance p) p.J (p.selected σ)
    hJ p.hi_le (p.selected_density σ) t

/-- The actual selected mask is retained for subsequent capped successor work. -/
noncomputable def preparation (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) :
    Preparation (Fin n) LazyLetter (p.Seed × Option (SourceHull n)) :=
  stratifiedPreparation p.thinning_pos
    (fun σ => (branch B F p hJ t σ).relabel (fun v => (σ, v)))

theorem preparation_event (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n)
    (E : p.Seed × Option (SourceHull n) → Prop) :
    prepEventMass (preparation B F p hJ t) x E = stratifiedAverage
      (fun σ => prepEventMass (branch B F p hJ t σ) x (fun v => E (σ, v))) := by
  rw [preparation, stratifiedPreparation_event]
  simp_rw [prepEventMass_relabel]

theorem preparation_cost (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n) :
    (preparation B F p hJ t).cost x =
      stratifiedAverage (fun σ => (branch B F p hJ t σ).cost x) := by
  rw [preparation, stratifiedPreparation_cost]
  rfl

/-- Good histories retain the actual higher-volume allowance as well as the
signed eligible source, ready for its START-based successor search. -/
def GoodPivot (q : ℕ) (p : Parameters G D n) (C : Finset ℕ) (x : Word n)
    (o : p.Seed × Option (SourceHull n)) : Prop :=
  IsolatesIn p.thinning_pos o.1 (sources q p x) C ∧
    liftVolume (q + 1) p.J (p.selected o.1) x ≤ allowance p ∧
      ∃ e, o.2 = some e ∧ GeneralFinder.EligibleHull q p.J (p.selected o.1) x e.event ∧
        e.event.start ∈ C

/-- On each uniquely isolated low-volume mask, the actual measured finder
returns that central signed event with its proved canonical success probability. -/
theorem branch_good (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (σ : p.Seed)
    (x : Word n) (C : Finset ℕ) (hCR : C ⊆ sources q p x)
    (hiso : IsolatesIn p.thinning_pos σ (sources q p x) C)
    (hV : liftVolume (q + 1) p.J (p.selected σ) x ≤ allowance p) :
    1 - GeneralFinder.errorCoefficient (D + 2) q * (1 / 4 : ℝ)^t ≤
      prepEventMass (branch B F p hJ t σ) x (fun v => GoodPivot q p C x (σ, v)) := by
  obtain ⟨a, haC, haSel, hunique⟩ := hiso
  have haR := hCR haC
  have haThin : a ∈ eligibleEventStarts (extendWord x) p.J (p.selected σ).starts q := by
    rw [Parameters.selected, eligibleEventStarts_thin]
    exact Finset.mem_inter.mpr ⟨haR, haSel⟩
  obtain ⟨haE, e, he, hea, heJ⟩ := mem_eligibleEventStarts.mp haThin
  have hv : liftVolume q p.J (p.selected σ) x ≤ allowance p :=
    (GeneralFinder.liftVolume_mono_level (Nat.le_succ q) _ _ x).trans hV
  have hkw := selected_size_le_allowance p σ
  have hh : GeneralFinder.EligibleHull q p.J (p.selected σ) x e :=
    ⟨he, heJ, hea ▸ haE⟩
  obtain ⟨z, hz, _⟩ := GeneralFinder.extremalSpec_covers q false p.scale (allowance p)
    p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) x hv hkw e hh
  have hvalid := GeneralFinder.extremalSpec_some_valid q false p.scale (allowance p)
    p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) x z hz
  have hzR : z.event.start ∈ sources q p x := mem_eligibleEventStarts.mpr
    ⟨(Finset.mem_inter.mp hvalid.2.2).1, z.event, hvalid.1, rfl, hvalid.2.1⟩
  have hcentral : z.event.start ∈ C := by
    have hs := hunique z.event.start hzR (Finset.mem_inter.mp hvalid.2.2).2
    simpa only [hs] using haC
  have hgood := GeneralFinder.extremal_correct B F q le_rfl false p.scale (allowance p)
    p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t x hv
  rw [hz] at hgood
  apply hgood.trans
  exact prepEventMass_ge_label _ _ _ (some z) ⟨⟨a,haC,haSel,hunique⟩,hV,z,rfl,hvalid,hcentral⟩

/-- Every input and all erroneous masks obey the same actual fourth-root cap. -/
theorem preparation_cost_cap (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n) :
    (preparation B F p hJ t).cost x ≤
      GeneralFinder.workCoefficient B F p.scale q le_rfl * ((t : ℝ) + 64) *
        finderRoot p.J.length (allowance p) := by
  rw [preparation_cost]
  apply (stratifiedAverage_mono (fun σ => GeneralFinder.extremal_cost B F q le_rfl false
    p.scale (allowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ)
    (selected_size_le_allowance p σ) t x)).trans_eq
  exact stratifiedAverage_const p.thinning_pos _

end MonoidProduct.FixedHeight.GeneralIsolation
