import MonoidProduct.Dyck.FixedHeight.CarrierThinningDensity
import MonoidProduct.Dyck.FixedHeight.CarrierThinningProbability
import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetectorEvents
import MonoidProduct.Dyck.M2.EligibleThresholdDetectorMixture

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual fresh public-carrier detector stages

Each nonempty selected carrier runs the native descending dyadic detector
constructed from the proved level-one asymmetric dual. Empty selected carriers
return NO without queries. A finite fresh uniform seed mixture retains the
actual stopped expected costs and all error paths.
-/

namespace MonoidProduct.FixedHeight.CarrierDetectorStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- One uniform coefficient and actual native detector systems for all
public physical carriers. The construction below proves this type inhabited. -/
structure DetectorFamily where
  coefficient : ℝ
  coefficient_ge_one : 1 ≤ coefficient
  system : ∀ (n b : ℕ) (J : Window) (S : PublicMask),
    J.hi ≤ n → CarrierBase.EligibleDensity b J S → 0 < carrierSize J S →
      ∀ W e a : ℕ, CarrierBase.EligibleDyadicSystem n b J S coefficient W e a

/-- The family exists by the fully proved level-one dual and native circuit extraction. -/
theorem exists_detectorFamily : Nonempty DetectorFamily := by
  classical
  obtain ⟨K, hK, hsys⟩ := exists_concreteEligibleDyadicSystems
  exact ⟨⟨K, hK, fun n b J S hhi hD hk W e a => (hsys n b J S hhi hD hk W e a).some⟩⟩

/-- A fixed family of actual native systems, with no detector-existence premise. -/
noncomputable def concreteFamily : DetectorFamily := exists_detectorFamily.some

/-- Public stage parameters. Neither an event count nor a successful random
seed is supplied to this record. Only the original carrier controls the scale. -/
structure Parameters (n : ℕ) where
  J : Window
  S : PublicMask
  b : ℕ
  B : ℕ
  C : ℕ
  W : ℕ
  e : ℕ
  a : ℕ
  hi_le : J.hi ≤ n
  density : CarrierBase.EligibleDensity b J S
  thinning_pos : 0 < B

/-- Original public carrier count inside this stage's host, excluding outside addresses. -/
def Parameters.k {n : ℕ} (p : Parameters n) : ℕ := carrierSize p.J p.S

/-- Public deterministic bound on every selected local carrier size. -/
def Parameters.sizeCap {n : ℕ} (p : Parameters n) : ℕ := p.k / p.B + 2

/-- The inherited selected-carrier density scale. -/
def Parameters.scale {n : ℕ} (p : Parameters n) : ℕ := 3 * p.b * p.B

/-- A positive integer ceiling of the intended thinned negative-volume budget.
The extra one handles rounding and the zero-budget case uniformly. -/
def Parameters.volumeBudget {n : ℕ} (p : Parameters n) : ℕ := p.C * (p.k + p.W) / p.B + 1

/-- A public random seed is indexed only by the original sorted carrier list. -/
abbrev Parameters.Seed {n : ℕ} (p : Parameters n) := CarrierThinning.Mask p.S.carrier p.B

/-- The selected carrier, with original eligibility intersected rather than substituted. -/
noncomputable def Parameters.selected {n : ℕ} (p : Parameters n) (σ : p.Seed) : PublicMask :=
  thin p.S p.thinning_pos σ

/-- Every selected carrier has a positive inherited physical density scale. -/
theorem Parameters.scale_pos {n : ℕ} (p : Parameters n) : 0 < p.scale := by
  have := p.density.1
  have := p.thinning_pos
  dsimp [Parameters.scale]
  positivity

/-- Every selected carrier satisfies the required lower density without any
assumption on its selected eligible-start density. -/
theorem Parameters.selected_density {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    CarrierBase.EligibleDensity p.scale p.J (p.selected σ) :=
  eligibleDensity_thin p.density p.thinning_pos σ

/-- The selected local size obeys the same input-independent cap for every seed. -/
theorem Parameters.selected_size_le {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) ≤ p.sizeCap :=
  selected_local_card_le p.S.carrier p.thinning_pos σ p.J

/-- The stage's negative budget is positive, including the empty original host. -/
theorem Parameters.volumeBudget_pos {n : ℕ} (p : Parameters n) : 0 < p.volumeBudget := by
  exact Nat.succ_pos _

/-- One selected nonempty carrier's actual native dyadic detector system. -/
noncomputable def maskSystem (F : DetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed)
    (hk : 0 < carrierSize p.J (p.selected σ)) :
    CarrierBase.EligibleDyadicSystem n p.scale p.J (p.selected σ) F.coefficient
      p.volumeBudget p.e p.a :=
  F.system n p.scale p.J (p.selected σ) p.hi_le (p.selected_density σ) hk
    p.volumeBudget p.e p.a

/-- One actual seed branch; an empty public carrier returns NO at zero query cost. -/
noncomputable def maskPreparation (F : DetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  if hk : 0 < carrierSize p.J (p.selected σ) then (maskSystem F p σ hk).preparation
  else Preparation.never

/-- The branch's native capped procedure, including the zero-query empty-carrier branch. -/
noncomputable def maskNative (F : DetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    OTrial (Fin n) LazyLetter Unit :=
  if hk : 0 < carrierSize p.J (p.selected σ) then (maskSystem F p σ hk).native
  else OTrial.never

/-- The retained-history branch has exactly the actual native circuit's output law. -/
theorem maskPreparation_prob_native (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) (o : Option Unit) :
    (maskPreparation F p σ).prob x o = (maskNative F p σ).pr x o := by
  unfold maskPreparation maskNative
  split
  · exact CarrierBase.EligibleDyadicSystem.preparation_prob _ _ _
  · cases o <;> simp [Preparation.never_prob, OTrial.pr_never_none, OTrial.pr_never_some]

/-- A fresh independent classical public mask followed by its actual physical detector. -/
noncomputable def preparation (F : DetectorFamily) {n : ℕ} (p : Parameters n) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  stratifiedPreparationMixture p.thinning_pos (maskPreparation F p)

/-- The stage with the fixed constructed native detector family. -/
noncomputable def concretePreparation {n : ℕ} (p : Parameters n) :
    Preparation (Fin n) LazyLetter (Option Unit) := preparation concreteFamily p

/-- Exact unconditional fresh-seed output law, retaining all erroneous masks. -/
theorem preparation_prob (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (x : M2Word n) (o : Option Unit) :
    (preparation F p).prob x o =
      stratifiedAverage (fun σ : p.Seed => (maskPreparation F p σ).prob x o) :=
  stratifiedPreparationMixture_prob _ _ _ _

/-- Exact unconditional fresh-seed stopped expected query cost. -/
theorem preparation_cost (F : DetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (preparation F p).cost x =
      stratifiedAverage (fun σ : p.Seed => (maskPreparation F p σ).cost x) :=
  stratifiedPreparationMixture_cost _ _ _

/-- The schedule coefficient is monotone in public carrier size. -/
theorem scheduleConstant_mono {K : ℝ} (hK : 0 ≤ K) (b W e a : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    eligibleScheduleConstant K b k W e a ≤ eligibleScheduleConstant K b l W e a := by
  unfold eligibleScheduleConstant eligibleDetectorScale
  gcongr

/-- A single public schedule coefficient bounds all seed branches. -/
noncomputable def scheduleBound (F : DetectorFamily) {n : ℕ} (p : Parameters n) : ℝ :=
  eligibleScheduleConstant F.coefficient p.scale p.sizeCap p.volumeBudget p.e p.a

/-- A single public deterministic native query-cap bound for the fresh stage. -/
noncomputable def capBound (F : DetectorFamily) {n : ℕ} (p : Parameters n) : ℝ :=
  scheduleBound F p / (1 - thresholdRatio) ^ 2

/-- Every public schedule coefficient is nonnegative. -/
theorem scheduleBound_nonneg (F : DetectorFamily) {n : ℕ} (p : Parameters n) :
    0 ≤ scheduleBound F p := by
  unfold scheduleBound eligibleScheduleConstant eligibleDetectorScale
  positivity

/-- Every public cap is nonnegative. -/
theorem capBound_nonneg (F : DetectorFamily) {n : ℕ} (p : Parameters n) : 0 ≤ capBound F p := by
  exact div_nonneg (scheduleBound_nonneg F p) (sq_nonneg _)

/-- Every native seed branch obeys the same deterministic finite public cap,
including off-promise words and empty selected carriers. -/
theorem maskNative_cap (F : DetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    ((maskNative F p σ).q : ℝ) ≤ capBound F p := by
  unfold maskNative
  split_ifs with hk
  · exact ((maskSystem F p σ hk).native_cap F.coefficient_ge_one p.scale_pos hk).trans
      (div_le_div_of_nonneg_right (scheduleConstant_mono (by linarith [F.coefficient_ge_one])
        _ _ _ _ (p.selected_size_le σ)) (sq_nonneg _))
  · simpa only [OTrial.never, Nat.cast_zero] using capBound_nonneg F p

/-- Every stopped seed branch obeys the public cap on every input. -/
theorem maskPreparation_cost_cap (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) : (maskPreparation F p σ).cost x ≤ capBound F p := by
  unfold maskPreparation
  split_ifs with hk
  · exact ((maskSystem F p σ hk).preparation_cost_cap F.coefficient_ge_one p.scale_pos hk x).trans
      (div_le_div_of_nonneg_right (scheduleConstant_mono (by linarith [F.coefficient_ge_one])
        _ _ _ _ (p.selected_size_le σ)) (sq_nonneg _))
  · exact capBound_nonneg F p

/-- The actual fresh-mask mixture inherits its all-input expected-cost cap. -/
theorem preparation_cost_cap (F : DetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (preparation F p).cost x ≤ capBound F p := by
  rw [preparation_cost]
  exact (stratifiedAverage_mono (fun σ => maskPreparation_cost_cap F p σ x)).trans_eq
    (stratifiedAverage_const p.thinning_pos _)

end MonoidProduct.FixedHeight.CarrierDetectorStage
