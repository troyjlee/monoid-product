import MonoidProduct.Dyck.FixedHeight.GeneralEligibleNative
import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorCount
import MonoidProduct.Dyck.FixedHeight.DensePhysicalThinning
import MonoidProduct.Dyck.FixedHeight.CarrierThinningProbability
import MonoidProduct.Dyck.M2.EligibleThresholdDetectorMixture

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh public-carrier detector stages at arbitrary event level -/
namespace MonoidProduct.FixedHeight.GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A same-family exact dual with the quantitative normalizations needed by
its actual descending native schedules. This is an induction datum, not an axiom. -/
structure DetectorFamily (q G D : ℕ) extends GeneralEligibleWitness q G D where
  negative_one_le : ∀ b, 0 < b → 1 ≤ negative b
  positive_one_le : ∀ b, 0 < b → 1 ≤ positive b
  exponent_pos : 0 < exponent
  exponent_half_le : exponent ≤ 1/2

/-- Actual threshold systems extracted from the identical physical dual. -/
noncomputable def DetectorFamily.system {q G D : ℕ} (F : DetectorFamily q G D)
    (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (hk : 0 < carrierSize J S) (W e a : ℕ) :
    EligibleLiftDyadicSystem n q b J S (F.negative b) (F.positive b) F.exponent W e a :=
  (exists_eligibleLiftDyadicSystem (F.witness n b J S hhi hD)
    (F.feasible n b J S hhi hD) (F.negative b) (F.positive b) F.exponent
    (F.negative_pos b) (F.positive_pos b) F.exponent_nonneg hD.scale_pos hk
    (F.negative_load n b J S hhi hD) (F.positive_load n b J S hhi hD) W e a).some

variable {q G D : ℕ}

/-- Public stage parameters. Neither an event count nor a successful random
seed is supplied to this record. Only the original carrier controls the scale. -/
structure Parameters (G D n : ℕ) where
  S : PublicMask
  b : ℕ
  J : Window
  B : ℕ
  C : ℕ
  W : ℕ
  e : ℕ
  a : ℕ
  hi_le : J.hi ≤ n
  density : GeneralCarrier G D b J S
  thinning_pos : 0 < B

/-- Original public carrier count inside this stage's host, excluding outside addresses. -/
def Parameters.k {n : ℕ} (p : Parameters G D n) : ℕ := carrierSize p.J p.S

/-- Public deterministic bound on every selected local carrier size. -/
def Parameters.sizeCap {n : ℕ} (p : Parameters G D n) : ℕ := p.k / p.B + 2

/-- The inherited selected-carrier density scale. -/
def Parameters.scale {n : ℕ} (p : Parameters G D n) : ℕ := p.b*p.B

/-- A positive integer ceiling of the intended thinned negative-volume budget.
The extra one handles rounding and the zero-budget case uniformly. -/
def Parameters.volumeBudget {n : ℕ} (p : Parameters G D n) : ℕ := p.C * (p.k + p.W) / p.B + 1

/-- A public random seed is indexed only by the original sorted carrier list. -/
abbrev Parameters.Seed {n : ℕ} (p : Parameters G D n) := CarrierThinning.Mask p.S.carrier p.B

/-- The selected carrier, with original eligibility intersected rather than substituted. -/
noncomputable def Parameters.selected {n : ℕ} (p : Parameters G D n) (σ : p.Seed) : PublicMask :=
  thin p.S p.thinning_pos σ

/-- Selected physical masks have positive block scale. -/
theorem Parameters.scale_pos {n : ℕ} (p : Parameters G D n) : 0 < p.scale := Nat.mul_pos p.density.scale_pos p.thinning_pos

/-- Both density bounds hold for every actual random physical mask. -/
theorem Parameters.selected_density {n : ℕ} (p : Parameters G D n) (σ : p.Seed) :
    GeneralCarrier (4*G) (D+2) p.scale p.J (p.selected σ) :=
  p.density.thin p.thinning_pos σ

/-- The selected local size obeys the same input-independent cap for every seed. -/
theorem Parameters.selected_size_le {n : ℕ} (p : Parameters G D n) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) ≤ p.sizeCap :=
  selected_local_card_le p.S.carrier p.thinning_pos σ p.J

/-- The stage's negative budget is positive, including the empty original host. -/
theorem Parameters.volumeBudget_pos {n : ℕ} (p : Parameters G D n) : 0 < p.volumeBudget := by
  exact Nat.succ_pos _

/-- One selected nonempty carrier's actual native dyadic detector system. -/
noncomputable def maskSystem (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) (σ : p.Seed)
    (hk : 0 < carrierSize p.J (p.selected σ)) :
    EligibleLiftDyadicSystem n q p.scale p.J (p.selected σ)
      (F.negative p.scale) (F.positive p.scale) F.exponent
      p.volumeBudget p.e p.a :=
  F.system n p.scale p.J (p.selected σ) p.hi_le (p.selected_density σ) hk
    p.volumeBudget p.e p.a

/-- One actual seed branch; an empty public carrier returns NO at zero query cost. -/
noncomputable def maskPreparation (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) (σ : p.Seed) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  if hk : 0 < carrierSize p.J (p.selected σ) then (maskSystem F p σ hk).preparation
  else Preparation.never

/-- The branch's native capped procedure, including the zero-query empty-carrier branch. -/
noncomputable def maskNative (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) (σ : p.Seed) :
    OTrial (Fin n) LazyLetter Unit :=
  if hk : 0 < carrierSize p.J (p.selected σ) then (maskSystem F p σ hk).native
  else OTrial.never

/-- The retained-history branch has exactly the actual native circuit's output law. -/
theorem maskPreparation_prob_native (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n)
    (σ : p.Seed) (x : M2Word n) (o : Option Unit) :
    (maskPreparation F p σ).prob x o = (maskNative F p σ).pr x o := by
  unfold maskPreparation maskNative
  split
  · exact EligibleLiftDyadicSystem.preparation_prob _ _ _
  · cases o <;> simp [Preparation.never_prob, OTrial.pr_never_none, OTrial.pr_never_some]

/-- A fresh independent classical public mask followed by its actual physical detector. -/
noncomputable def preparation (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  stratifiedPreparationMixture p.thinning_pos (maskPreparation F p)

/-- Exact unconditional fresh-seed output law, retaining all erroneous masks. -/
theorem preparation_prob (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n)
    (x : M2Word n) (o : Option Unit) :
    (preparation F p).prob x o =
      stratifiedAverage (fun σ : p.Seed => (maskPreparation F p σ).prob x o) :=
  stratifiedPreparationMixture_prob _ _ _ _

/-- Exact unconditional fresh-seed stopped expected query cost. -/
theorem preparation_cost (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) (x : M2Word n) :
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
noncomputable def scheduleBound (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) : ℝ :=
  liftScheduleConstant (F.negative p.scale)
    (F.positive p.scale) p.scale p.sizeCap p.volumeBudget p.e p.a

/-- A single public deterministic native query-cap bound for the fresh stage. -/
noncomputable def capBound (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) : ℝ :=
  scheduleBound F p / (1 - liftThresholdRatio F.exponent) ^ 2

/-- Every public schedule coefficient is nonnegative. -/
theorem scheduleBound_nonneg (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) :
    0 ≤ scheduleBound F p := by
  unfold scheduleBound liftScheduleConstant liftDetectorScale
  positivity

/-- Every public cap is nonnegative. -/
theorem capBound_nonneg (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) : 0 ≤ capBound F p := by
  exact div_nonneg (scheduleBound_nonneg F p) (sq_nonneg _)

/-- Every native seed branch obeys the same deterministic finite public cap,
including off-promise words and empty selected carriers. -/
theorem maskNative_cap (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) (σ : p.Seed) :
    ((maskNative F p σ).q : ℝ) ≤ capBound F p := by
  unfold maskNative
  split_ifs with hk
  · exact ((maskSystem F p σ hk).native_cap (F.negative_one_le p.scale p.scale_pos)
        (F.positive_one_le p.scale p.scale_pos)
        F.exponent_pos F.exponent_half_le p.scale_pos hk).trans
      (div_le_div_of_nonneg_right (scheduleConstant_mono
        (by linarith [(F.negative_one_le p.scale p.scale_pos)])
        (by linarith [(F.positive_one_le p.scale p.scale_pos)])
        _ _ _ _ (p.selected_size_le σ)) (sq_nonneg _))
  · simpa only [OTrial.never, Nat.cast_zero] using capBound_nonneg F p

/-- Every stopped seed branch obeys the public cap on every input. -/
theorem maskPreparation_cost_cap (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n)
    (σ : p.Seed) (x : M2Word n) : (maskPreparation F p σ).cost x ≤ capBound F p := by
  unfold maskPreparation
  split_ifs with hk
  · exact ((maskSystem F p σ hk).preparation_cost_cap (F.negative_one_le p.scale p.scale_pos)
        (F.positive_one_le p.scale p.scale_pos)
        F.exponent_pos F.exponent_half_le p.scale_pos hk x).trans
      (div_le_div_of_nonneg_right (scheduleConstant_mono
        (by linarith [(F.negative_one_le p.scale p.scale_pos)])
        (by linarith [(F.positive_one_le p.scale p.scale_pos)])
        _ _ _ _ (p.selected_size_le σ)) (sq_nonneg _))
  · exact capBound_nonneg F p

/-- The actual fresh-mask mixture inherits its all-input expected-cost cap. -/
theorem preparation_cost_cap (F : DetectorFamily q (4*G) (D+2)) {n : ℕ} (p : Parameters G D n) (x : M2Word n) :
    (preparation F p).cost x ≤ capBound F p := by
  rw [preparation_cost]
  exact (stratifiedAverage_mono (fun σ => maskPreparation_cost_cap F p σ x)).trans_eq
    (stratifiedAverage_const p.thinning_pos _)

end MonoidProduct.FixedHeight.GeneralSamplerStage
