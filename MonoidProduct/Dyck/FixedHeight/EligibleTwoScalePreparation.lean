import MonoidProduct.Dyck.FixedHeight.EligibleTwoPhysicalStageEnvelope
import MonoidProduct.Dyck.M2.FirstNoPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual finite first-NO scale preparation on a public carrier

Fresh thinning factors are `1,2,4,...`; the first factor-one branch is retained.
The bounded public schedule includes the first dyadic factor strictly beyond
`D*k`, where `k` is the original host carrier count. Every constituent detector
and every mixture has already been constructed from the proved level-two physical dual.
-/

namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Replace only the public thinning factor by `2^j`, retaining the same
physical host, carrier, eligibility, and original volume budget. -/
def Parameters.atScale {n : ℕ} (p : Parameters n) (j : ℕ) : Parameters n :=
  { p with B := 2 ^ j, thinning_pos := Nat.two_pow_pos j }

/-- A finite list of actual fresh stages, stopping on the first NO.
The final label `t` denotes exhaustion, rather than an invented successful stop. -/
noncomputable def scalePreparation (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Fin (t + 1)) :=
  firstNoPreparation t (fun i => preparation F (p.atScale i.val))

/-- The public depth includes the first dyadic factor beyond `D*k`. -/
def Parameters.scaleDepth {n : ℕ} (p : Parameters n) (D : ℕ) : ℕ := Nat.log 2 (D * p.k) + 2

/-- The final tested factor is strictly beyond the prescribed public multiple of `k`. -/
theorem Parameters.lastScale_gt {n : ℕ} (p : Parameters n) (D : ℕ) :
    D * p.k < 2 ^ (p.scaleDepth D - 1) := by
  simpa [Parameters.scaleDepth] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D * p.k)

/-- The last tested factor overshoots the public cap by at most a factor two
when the original local carrier and the requested multiplier are nonempty. -/
theorem Parameters.lastScale_le {n : ℕ} (p : Parameters n) (D : ℕ)
    (hD : 0 < D) (hk : 0 < p.k) : 2 ^ (p.scaleDepth D - 1) ≤ 2 * (D * p.k) := by
  have h := Nat.pow_log_le_self 2 (Nat.mul_pos hD hk).ne'
  have hm := Nat.mul_le_mul_left 2 h
  simpa [Parameters.scaleDepth, pow_succ, Nat.mul_comm] using hm

/-- The actual finitely capped public scale estimator. -/
noncomputable def boundedScalePreparation (F : EligibleTwoDetectorFamily) {n : ℕ}
    (p : Parameters n) (D : ℕ) : Preparation (Fin n) LazyLetter (Fin (p.scaleDepth D + 1)) :=
  scalePreparation F p (p.scaleDepth D)

/-- The finite estimator's all-input cap is the sum of its actual public stage caps. -/
theorem scalePreparation_cost_cap (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (t : ℕ) (x : M2Word n) :
    (scalePreparation F p t).cost x ≤ ∑ i : Fin t, capBound F (p.atScale i.val) := by
  apply (firstNoPreparation_cost_le t _ x).trans
  exact Finset.sum_le_sum (fun i _ => preparation_cost_cap F (p.atScale i.val) x)

/-- The first stopping branch is exactly the real factor-one detector's NO law. -/
theorem scalePreparation_prob_zero (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (t : ℕ) (x : M2Word n) :
    (scalePreparation F p (t + 1)).prob x 0 = (preparation F (p.atScale 0)).prob x none :=
  firstNoPreparation_prob_zero _ _

/-- Factor-one carrier thinning retains every original eligible start exactly. -/
theorem Parameters.atScale_zero_starts {n : ℕ} (p : Parameters n)
    (σ : (p.atScale 0).Seed) : ((p.atScale 0).selected σ).starts = (denseMask p.J).starts := by
  dsimp only [Parameters.Seed, Parameters.atScale, pow_zero] at σ
  change (thin (denseMask p.J) (by decide : 0 < 1) σ).starts = (denseMask p.J).starts
  ext i
  rw [mem_thin_starts]
  constructor
  · exact And.left
  · intro hi
    exact ⟨hi, Subsingleton.elim _ _⟩

/-- Consequently the factor-one branch has the original physical event count
on every seed, with no Chebyshev exceptional event. -/
theorem Parameters.atScale_zero_count {n : ℕ} (p : Parameters n)
    (σ : (p.atScale 0).Seed) (x : M2Word n) :
    liftCount 2 p.J ((p.atScale 0).selected σ) x =
      liftCount 2 p.J (denseMask p.J) x := by
  change eventCount (extendWord x) p.J ((p.atScale 0).selected σ).starts 2 =
    eventCount (extendWord x) p.J (denseMask p.J).starts 2
  rw [p.atScale_zero_starts σ]

/-- The actual factor-one branch has the stronger native positive-count error,
without the inappropriate `4/s` random-mask penalty. -/
theorem first_stage_no (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hs : 0 < liftCount 2 p.J (denseMask p.J) x) :
    (preparation F (p.atScale 0)).prob x none ≤
      (2 : ℝ) ^ p.a * eligibleTargetError p.e p.a (liftCount 2 p.J (denseMask p.J) x) := by
  rw [preparation_prob]
  have hp : ∀ σ : (p.atScale 0).Seed,
      (maskPreparation F (p.atScale 0) σ).prob x none ≤
        eligibleTargetError p.e p.a (2 ^ Nat.log 2 (liftCount 2 p.J (denseMask p.J) x)) := by
    intro σ
    apply maskPreparation_positive_failure F (p.atScale 0) σ x
    change 2 ^ Nat.log 2 (liftCount 2 p.J (denseMask p.J) x) ≤
      liftCount 2 p.J ((p.atScale 0).selected σ) x
    rw [p.atScale_zero_count]
    exact Nat.pow_log_le_self 2 hs.ne'
  have h := (stratifiedAverage_mono hp).trans_eq
    (stratifiedAverage_const (p.atScale 0).thinning_pos _)
  exact h.trans (CarrierBase.eligibleTargetError_log_le p.e p.a _)

/-- The first-NO branch inherits the native polynomial positive-count error. -/
theorem scalePreparation_first_no (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (t : ℕ) (x : M2Word n) (hs : 0 < liftCount 2 p.J (denseMask p.J) x) :
    (scalePreparation F p (t + 1)).prob x 0 ≤
      (2 : ℝ) ^ p.a * eligibleTargetError p.e p.a (liftCount 2 p.J (denseMask p.J) x) := by
  rw [scalePreparation_prob_zero]
  exact first_stage_no F p x hs

/-- Any early stopping label pays only the corresponding fresh stage's NO tail. -/
theorem scalePreparation_stop_le (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (t : ℕ) (x : M2Word n) (ha : 0 < p.a) (i : Fin t)
    (hμ : 2 ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / (2 ^ i.val : ℕ)) :
    (scalePreparation F p t).prob x i.castSucc ≤
      8 / ((liftCount 2 p.J (denseMask p.J) x : ℝ) / (2 ^ i.val : ℕ)) :=
  (firstNoPreparation_stop_le t _ x i).trans
    (preparation_no_envelope F (p.atScale i.val) ha x hμ)

/-- Early-stop probabilities obey the real finite first-NO union bound. -/
theorem scalePreparation_early_le (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (t r : ℕ) (hr : r ≤ t) (x : M2Word n) :
    prepEventMass (scalePreparation F p t) x (fun i => i.val < r) ≤
      ∑ i : Fin t, if i.val < r then (preparation F (p.atScale i.val)).prob x none else 0 :=
  firstNoPreparation_early_le t r hr _ x

/-- A late tail of fresh masks stops geometrically on the original volume
promise; the stages are actual constructed preparations, not oracle assumptions. -/
theorem scale_tail_exhausted (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 0 < p.C) (hkW : 0 < p.k + p.W) (s t : ℕ)
    (x : M2Word n) (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W)
    {q : ℝ} (hq : 0 ≤ q)
    (hd : ∀ i : Fin t, (liftCount 2 p.J (denseMask p.J) x : ℝ) / (2 ^ (s + i.val) : ℕ) +
      1 / (p.C : ℝ) + 2 * (1 / 2 : ℝ) ^ p.e ≤ q) :
    (firstNoPreparation t (fun i => preparation F (p.atScale (s + i.val)))).prob x (Fin.last t) ≤
      q ^ t := by
  apply firstNoPreparation_exhausted_le t _ x hq
  intro i
  exact (preparation_yes_of_volume F (p.atScale (s + i.val)) ha hC hkW x hV).trans (hd i)

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
