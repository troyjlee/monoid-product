import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbabilityCost
import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual source isolation followed by the true physical level-one successor -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- Finish one recorded pivot history with the real whole-window successor.
Only the initial scale-zero branch may produce EMPTY; exhausted schedules fail. -/
noncomputable def finishHistory {n : ℕ} (p : Parameters n) (N : ℕ) :
    PivotOutput p N → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)
  | none => Preparation.pure .fail
  | some none => Preparation.pure .empty
  | some (some h) => match h.2.2 with
    | .pair i j b => eventOneSuccessor p.J ((stronger p h.1.val).selected h.2.1)
        p.hi_le (allowance (stronger p h.1.val)) 20 (i, j, b)
    | _ => Preparation.pure .fail

/-- A fully constructed raw level-two eligible sampler. Scale tests, stronger
masks, source finding, and the successor all query the original physical word. -/
noncomputable def sampler {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) : Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  (pivotSampler p hJ D).bind (finishHistory p (p.scaleDepth D))

/-- A valid nonempty lift whose source has central rank among the original
eligible sources. This specification is never used to direct a query. -/
noncomputable def CentralLift {n : ℕ} (p : Parameters n) (x : M2Word n)
    (o : EligibleLiftOutput n) : Prop :=
  o.Valid 1 p.J p.S x ∧ match o with
    | .pair e _ | .split e _ | .endEvent e => e.event.start ∈ centralStarts (sources p x)
    | _ => False

/-- Every good recorded isolation history has a true original-eligibility
central lift with at least half probability after its fresh successor call. -/
theorem finishHistory_good {n : ℕ} (p : Parameters n) (N : ℕ) (x : M2Word n)
    (h : PivotOutput p N) (hh : GoodHistory p N x h) :
    (1 / 2 : ℝ) ≤ prepEventMass (finishHistory p N h) x (CentralLift p x) := by
  rcases h with _ | (_ | ⟨i, σ, v⟩)
  · exact hh.elim
  · exact hh.elim
  · change GoodPivot (stronger p i.val) (centralStarts (sources p x)) x (σ, v) at hh
    obtain ⟨_, hV, hv⟩ := hh
    cases v with
    | split a b => exact hv.elim
    | zero => exact hv.elim
    | fail => exact hv.elim
    | pair a b sign =>
      obtain ⟨hcentral, hv⟩ := hv
      let e : SourceHull n := (a, b, sign)
      let q := stronger p i.val
      have he : IsEvent (extendWord x) 1 e.event :=
        isEvent_one_iff.mpr ⟨hv.2.2.1, by simpa only [e, SourceHull.event, extendWord_fin] using hv.2.2.2.1,
          by simpa only [e, SourceHull.event, extendWord_fin] using hv.2.2.2.2⟩
      have heJ : e.event.Within p.J :=
        ⟨(mem_eligible.mp hv.1).2.1, (mem_positions.mp hv.2.1).2⟩
      have heE : e.event.start ∈ (q.selected σ).starts := (mem_eligible.mp hv.1).1
      have hsub : (q.selected σ).starts ⊆ p.S.starts := Finset.inter_subset_left
      let z := eventOneSuccessorSpec p.J (q.selected σ) p.hi_le (allowance q) e x
      have hz : z.Valid 1 p.J p.S x := eventOneSuccessorSpec_valid_original
        p.J (q.selected σ) p.S p.hi_le (allowance q) e x hsub he heJ heE hV
      have hgood : CentralLift p x z := by
        refine ⟨hz, ?_⟩
        rcases eventOneSuccessorSpec_source p.J (q.selected σ) p.hi_le (allowance q) e x with
          hzfail | hzend | ⟨f, hzpair | hzsplit⟩
        · change z = .fail at hzfail
          rw [hzfail] at hz
          exact hz.elim
        · change z = .endEvent e at hzend
          rw [hzend]
          exact hcentral
        · change z = .pair e f at hzpair
          rw [hzpair]
          exact hcentral
        · change z = .split e f at hzsplit
          rw [hzsplit]
          exact hcentral
      have hacc := eventOneSuccessor_correct p.J (q.selected σ) p.hi_le (allowance q) 20 e x
      have hp := prepEventMass_ge_label
        (eventOneSuccessor p.J (q.selected σ) p.hi_le (allowance q) 20 e) x (CentralLift p x) z hgood
      change (1 / 2 : ℝ) ≤ prepEventMass
        (eventOneSuccessor p.J (q.selected σ) p.hi_le (allowance q) 20 e) x (CentralLift p x)
      norm_num at hacc
      linarith

/-- The concrete raw level-two sampler has fixed central valid-output mass on
`U₂≤W`, with no sampler or query-cost assumption remaining. -/
theorem sampler_central_probability {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    (1 / 10000000 : ℝ) ≤ prepEventMass (sampler p hJ D) x (CentralLift p x) := by
  have hp := pivotSampler_good p hJ hD hcap ha hC he x hm hV
  have h := prepEventMass_bind_lower_on (pivotSampler p hJ D) (finishHistory p (p.scaleDepth D)) x
    (GoodHistory p (p.scaleDepth D) x) (CentralLift p x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun h hh => finishHistory_good p _ x h hh)
  exact (show (1 / 10000000 : ℝ) ≤ (1 / 2) * prepEventMass (pivotSampler p hJ D) x
    (GoodHistory p (p.scaleDepth D) x) by linarith).trans h

end MonoidProduct.FixedHeight.EligibleOneIsolation
