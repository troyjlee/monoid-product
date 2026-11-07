import MonoidProduct.Dyck.FixedHeight.EligibleTwoDetector
import MonoidProduct.Dyck.FixedHeight.DensePhysicalThinning
import MonoidProduct.Dyck.FixedHeight.CarrierThinningProbability
import MonoidProduct.Dyck.M2.EligibleThresholdDetectorMixture

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh physical-mask stages for level-two event detection -/
namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Public stage parameters. Neither an event count nor a successful random
seed is supplied to this record. Only the original carrier controls the scale. -/
structure Parameters (n : ℕ) where
  J : Window
  B : ℕ
  C : ℕ
  W : ℕ
  e : ℕ
  a : ℕ
  hi_le : J.hi ≤ n
  thinning_pos : 0 < B

/-- Original public carrier count inside this stage's host, excluding outside addresses. -/
def Parameters.k {n : ℕ} (p : Parameters n) : ℕ := p.J.length

/-- Public deterministic bound on every selected local carrier size. -/
def Parameters.sizeCap {n : ℕ} (p : Parameters n) : ℕ := p.k / p.B + 2

/-- The inherited selected-carrier density scale. -/
def Parameters.scale {n : ℕ} (p : Parameters n) : ℕ := p.B

/-- A positive integer ceiling of the intended thinned negative-volume budget.
The extra one handles rounding and the zero-budget case uniformly. -/
def Parameters.volumeBudget {n : ℕ} (p : Parameters n) : ℕ := p.C * (p.k + p.W) / p.B + 1

/-- A public random seed is indexed only by the original sorted carrier list. -/
abbrev Parameters.Seed {n : ℕ} (p : Parameters n) := CarrierThinning.Mask (denseMask p.J).carrier p.B

/-- The selected carrier, with original eligibility intersected rather than substituted. -/
noncomputable def Parameters.selected {n : ℕ} (p : Parameters n) (σ : p.Seed) : PublicMask :=
  thin (denseMask p.J) p.thinning_pos σ

/-- Selected physical masks have positive block scale. -/
theorem Parameters.scale_pos {n : ℕ} (p : Parameters n) : 0 < p.scale := p.thinning_pos

/-- Both density bounds hold for every actual random physical mask. -/
theorem Parameters.selected_density {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    CarrierDensity p.scale p.J (p.selected σ) :=
  densePhysicalThinning_density p.J p.thinning_pos σ

/-- The selected local size obeys the same input-independent cap for every seed. -/
theorem Parameters.selected_size_le {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) ≤ p.sizeCap :=
  by
    have h := selected_local_card_le (denseMask p.J).carrier p.thinning_pos σ p.J
    change carrierSize p.J (p.selected σ) ≤ carrierSize p.J (denseMask p.J) / p.B + 2 at h
    rw [carrierSize_denseMask ⟨le_rfl, le_rfl⟩] at h
    exact h

/-- The stage's negative budget is positive, including the empty original host. -/
theorem Parameters.volumeBudget_pos {n : ℕ} (p : Parameters n) : 0 < p.volumeBudget := by
  exact Nat.succ_pos _

/-- One selected nonempty carrier's actual native dyadic detector system. -/
noncomputable def maskSystem (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed)
    (hk : 0 < carrierSize p.J (p.selected σ)) :
    EligibleLiftDyadicSystem n 2 p.scale p.J (p.selected σ)
      (eligibleTwoNegative F.coefficient p.scale) (eligibleTwoPositive F.coefficient p.scale) (1 / 8)
      p.volumeBudget p.e p.a :=
  F.system n p.scale p.J (p.selected σ) p.hi_le (p.selected_density σ) hk
    p.volumeBudget p.e p.a

/-- One actual seed branch; an empty public carrier returns NO at zero query cost. -/
noncomputable def maskPreparation (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  if hk : 0 < carrierSize p.J (p.selected σ) then (maskSystem F p σ hk).preparation
  else Preparation.never

/-- The branch's native capped procedure, including the zero-query empty-carrier branch. -/
noncomputable def maskNative (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    OTrial (Fin n) LazyLetter Unit :=
  if hk : 0 < carrierSize p.J (p.selected σ) then (maskSystem F p σ hk).native
  else OTrial.never

/-- The retained-history branch has exactly the actual native circuit's output law. -/
theorem maskPreparation_prob_native (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) (o : Option Unit) :
    (maskPreparation F p σ).prob x o = (maskNative F p σ).pr x o := by
  unfold maskPreparation maskNative
  split
  · exact EligibleLiftDyadicSystem.preparation_prob _ _ _
  · cases o <;> simp [Preparation.never_prob, OTrial.pr_never_none, OTrial.pr_never_some]

/-- A fresh independent classical public mask followed by its actual physical detector. -/
noncomputable def preparation (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  stratifiedPreparationMixture p.thinning_pos (maskPreparation F p)

/-- The stage with the fixed constructed native detector family. -/
noncomputable def concretePreparation {n : ℕ} (p : Parameters n) :
    Preparation (Fin n) LazyLetter (Option Unit) := preparation concreteEligibleTwoDetectorFamily p

/-- Exact unconditional fresh-seed output law, retaining all erroneous masks. -/
theorem preparation_prob (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (x : M2Word n) (o : Option Unit) :
    (preparation F p).prob x o =
      stratifiedAverage (fun σ : p.Seed => (maskPreparation F p σ).prob x o) :=
  stratifiedPreparationMixture_prob _ _ _ _

/-- Exact unconditional fresh-seed stopped expected query cost. -/
theorem preparation_cost (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (preparation F p).cost x =
      stratifiedAverage (fun σ : p.Seed => (maskPreparation F p σ).cost x) :=
  stratifiedPreparationMixture_cost _ _ _

/-- The schedule coefficient grows monotonically with public carrier size. -/
theorem scheduleConstant_mono {N P : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P)
    (b W e a : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    liftScheduleConstant N P b k W e a ≤ liftScheduleConstant N P b l W e a := by
  unfold liftScheduleConstant liftDetectorScale
  gcongr

/-- A single public schedule coefficient bounds all seed branches. -/
noncomputable def scheduleBound (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) : ℝ :=
  liftScheduleConstant (eligibleTwoNegative F.coefficient p.scale)
    (eligibleTwoPositive F.coefficient p.scale) p.scale p.sizeCap p.volumeBudget p.e p.a

/-- A single public deterministic native query-cap bound for the fresh stage. -/
noncomputable def capBound (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) : ℝ :=
  scheduleBound F p / (1 - liftThresholdRatio (1 / 8)) ^ 2

/-- Every public schedule coefficient is nonnegative. -/
theorem scheduleBound_nonneg (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) :
    0 ≤ scheduleBound F p := by
  unfold scheduleBound liftScheduleConstant liftDetectorScale
  positivity

/-- Every public cap is nonnegative. -/
theorem capBound_nonneg (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) : 0 ≤ capBound F p := by
  exact div_nonneg (scheduleBound_nonneg F p) (sq_nonneg _)

/-- Every native seed branch obeys the same deterministic finite public cap,
including off-promise words and empty selected carriers. -/
theorem maskNative_cap (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    ((maskNative F p σ).q : ℝ) ≤ capBound F p := by
  unfold maskNative
  split_ifs with hk
  · exact ((maskSystem F p σ hk).native_cap (eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).1
        (eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).2
        (by norm_num) (by norm_num) p.scale_pos hk).trans
      (div_le_div_of_nonneg_right (scheduleConstant_mono
        (by linarith [(eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).1])
        (by linarith [(eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).2])
        _ _ _ _ (p.selected_size_le σ)) (sq_nonneg _))
  · simpa only [OTrial.never, Nat.cast_zero] using capBound_nonneg F p

/-- Every stopped seed branch obeys the public cap on every input. -/
theorem maskPreparation_cost_cap (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) : (maskPreparation F p σ).cost x ≤ capBound F p := by
  unfold maskPreparation
  split_ifs with hk
  · exact ((maskSystem F p σ hk).preparation_cost_cap (eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).1
        (eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).2
        (by norm_num) (by norm_num) p.scale_pos hk x).trans
      (div_le_div_of_nonneg_right (scheduleConstant_mono
        (by linarith [(eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).1])
        (by linarith [(eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).2])
        _ _ _ _ (p.selected_size_le σ)) (sq_nonneg _))
  · exact capBound_nonneg F p

/-- The actual fresh-mask mixture inherits its all-input expected-cost cap. -/
theorem preparation_cost_cap (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (preparation F p).cost x ≤ capBound F p := by
  rw [preparation_cost]
  exact (stratifiedAverage_mono (fun σ => maskPreparation_cost_cap F p σ x)).trans_eq
    (stratifiedAverage_const p.thinning_pos _)

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
