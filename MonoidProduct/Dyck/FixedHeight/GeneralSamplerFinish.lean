import MonoidProduct.Dyck.FixedHeight.GeneralSamplerIsolation
import MonoidProduct.Dyck.FixedHeight.GeneralFinderSuccessor
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbabilityProgress

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual source-to-successor continuation at arbitrary event height

Every recorded mask is retained. Successor queries begin after the source
START, classify a same-sign pair, opposite-sign split, or true host END, and
retain their original-eligibility semantics. No rank is used as an oracle.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Canonical all-height successors retain their exact original source hull. -/
theorem generalSuccessorSpec_source (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : Word n) :
    generalSuccessorSpec q J S hhi W e x = .fail ∨
    generalSuccessorSpec q J S hhi W e x = .endEvent e ∨
    ∃ f, generalSuccessorSpec q J S hhi W e x = .pair e f ∨
      generalSuccessorSpec q J S hhi W e x = .split e f := by
  unfold generalSuccessorSpec
  split_ifs
  · exact classifyEventOneSuccessor_source J S W e _
  · exact Or.inl rfl

/-- Selected-mask successors remain valid for the original eligible starts;
physical adjacency, overlapping hulls, and actual host END are unchanged. -/
theorem generalSuccessorSpec_valid_original {q n : ℕ} (J : Window) (S T : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : Word n)
    (hST : S.starts ⊆ T.starts) (he : IsEvent (extendWord x) q e.event)
    (heJ : e.event.Within J) (heE : e.event.start ∈ S.starts)
    (hV : lowerEventVolume (extendWord x) J S.starts (q+1) ≤ W) :
    (generalSuccessorSpec q J S hhi W e x).Valid q J T x := by
  apply (generalSuccessorSpec_valid J S hhi W e x he heJ heE hV).mono_starts hST
  rcases generalSuccessorSpec_source q J S hhi W e x with h | h | ⟨f,h | h⟩ <;>
    rw [h] <;> simp

namespace GeneralFinish
open GeneralSamplerStage GeneralIsolation
open EligibleOneIsolation (centralStarts centralStarts_rank)
variable {q G D n : ℕ}

/-- True nonempty lift with a central physical source among the original starts. -/
noncomputable def CentralLift (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask)
    (x : Word n) (o : EligibleLiftOutput n) : Prop :=
  o.Valid q J S x ∧ match o with
    | .pair e _ | .split e _ | .endEvent e =>
      e.event.start ∈ centralStarts (eligibleEventStarts (extendWord x) J S.starts q)
    | _ => False

/-- Finish the actual recorded pivot with its selected mask and public cap.
Absent pivots fail; they never assert original-eligibility EMPTY. -/
noncomputable def finishPivot (B : NativeBlockFamily q) (p : Parameters G D n) :
    p.Seed × Option (SourceHull n) → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)
  | (_, none) => Preparation.pure .fail
  | (σ, some e) => generalSuccessor B p.J (p.selected σ) p.hi_le (allowance p) 20 e

/-- Actual fresh isolation followed by its capped physical successor. -/
noncomputable def preparation (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (D+2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  (GeneralIsolation.preparation B F p hJ t).bind (finishPivot (B q le_rfl) p)

/-- Every genuine central pivot has at least half probability of a central,
originally eligible, valid pair/split/END after the actual fresh successor. -/
theorem finishPivot_good (B : NativeBlockFamily q) (p : Parameters G D n) (x : Word n)
    (o : p.Seed × Option (SourceHull n))
    (ho : GoodPivot q p (centralStarts (sources q p x)) x o) :
    (1/2:ℝ) ≤ prepEventMass (finishPivot B p o) x (CentralLift q p.J p.S x) := by
  obtain ⟨σ,v⟩ := o
  obtain ⟨_,hV,e,hve,hv,hcentral⟩ := ho
  change v = some e at hve
  subst v
  let z := generalSuccessorSpec q p.J (p.selected σ) p.hi_le (allowance p) e x
  have hz : z.Valid q p.J p.S x := generalSuccessorSpec_valid_original p.J
    (p.selected σ) p.S p.hi_le (allowance p) e x Finset.inter_subset_left
    hv.1 hv.2.1 hv.2.2 hV
  have hgood : CentralLift q p.J p.S x z := by
    refine ⟨hz,?_⟩
    rcases generalSuccessorSpec_source q p.J (p.selected σ) p.hi_le (allowance p) e x with
      hfail | hend | ⟨f,hpair | hsplit⟩
    · change z = .fail at hfail
      rw [hfail] at hz
      exact hz.elim
    · change z = .endEvent e at hend
      rw [hend]
      exact hcentral
    · change z = .pair e f at hpair
      rw [hpair]
      exact hcentral
    · change z = .split e f at hsplit
      rw [hsplit]
      exact hcentral
  have hacc := generalSuccessor_correct B p.J (p.selected σ) p.hi_le (allowance p) 20 e x
  have hp := prepEventMass_ge_label
    (generalSuccessor B p.J (p.selected σ) p.hi_le (allowance p) 20 e) x
    (CentralLift q p.J p.S x) z hgood
  change (1/2:ℝ) ≤ prepEventMass
    (generalSuccessor B p.J (p.selected σ) p.hi_le (allowance p) 20 e) x _
  norm_num at hacc
  linarith

/-- The actual successor bind retains at least half of the actual central
isolation mass, uniformly at every event height. -/
theorem preparation_central_mass (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (D+2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n) :
    (1/2:ℝ) * prepEventMass (GeneralIsolation.preparation B F p hJ t) x
      (GoodPivot q p (centralStarts (sources q p x)) x) ≤
      prepEventMass (preparation B F p hJ t) x (CentralLift q p.J p.S x) :=
  prepEventMass_bind_lower_on _ _ _ _ _ (by norm_num)
    (fun o ho => finishPivot_good (B q le_rfl) p x o ho)

/-- Every erroneous as well as correct pivot obeys the same public continuation
cost; no central-rank or low-volume event is assumed in this bound. -/
theorem finishPivot_cost (B : NativeBlockFamily q) (p : Parameters G D n) (x : Word n)
    (o : p.Seed × Option (SourceHull n)) :
    (finishPivot B p o).cost x ≤
      generalEventSearchConstant B * 36 * finderRoot p.J.length (allowance p) := by
  obtain ⟨σ,v⟩ := o
  cases v with
  | none =>
    change (0:ℝ) ≤ _
    exact mul_nonneg (by positivity [generalEventSearchConstant_pos B]) (finderRoot_nonneg _ _)
  | some e =>
    have hc := generalSuccessor_fourthRoot_cost B p.J (p.selected σ) p.hi_le (allowance p) 20 e x
    norm_num at hc
    exact hc

end GeneralFinish
end MonoidProduct.FixedHeight
