import MonoidProduct.Dyck.FixedHeight.GeneralSamplerStage
import MonoidProduct.Dyck.FixedHeight.EligibleBase
import MonoidProduct.Dyck.FixedHeight.EventBaseVolume

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional level-one witnesses with explicit public spacing losses -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase

/-- The old carrier base and the first hierarchy predicate are definitionally
compatible after the proved physical-event count identity. -/
theorem eventPredicate_one_eq {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) :
    eventPredicate 1 J S x = CarrierBase.eligiblePredicate J S x := by
  simp only [eventPredicate, eventCount_one]
  rfl

/-- The identical vectors give a hierarchy family, preserving every input load. -/
def CarrierBase.EligibleFamily.toLevelOne {n : ℕ} {J : Window} {S : PublicMask}
    (F : CarrierBase.EligibleFamily n J S) : EligibleLiftFamily n 1 J S :=
  ⟨F.dim,F.fintypeDim,F.vec⟩

@[simp] theorem CarrierBase.EligibleFamily.toLevelOne_load {n : ℕ} {J : Window}
    {S : PublicMask} (F : CarrierBase.EligibleFamily n J S) (x : M2Word n) :
    F.toLevelOne.load x = F.load x := rfl

/-- This is a change of interface, not a second optimized dual. -/
theorem CarrierBase.EligibleFamily.toLevelOne_feasible {n : ℕ} {J : Window}
    {S : PublicMask} (F : CarrierBase.EligibleFamily n J S) (hF : F.Feasible) :
    F.toLevelOne.Feasible := by
  intro x y hx hy
  exact hF x y ((eventPredicate_one_eq J S x) ▸ hx)
    ((eventPredicate_one_eq J S y) ▸ hy)

/-- Half multiplicity is exactly reciprocal square-root multiplicity. -/
theorem multiplicityEnvelope_half (r : ℕ) :
    multiplicityEnvelope (1/2) r = (Real.sqrt (r:ℝ))⁻¹ := by
  rw [multiplicityEnvelope,Real.rpow_neg (Nat.cast_nonneg r),Real.sqrt_eq_rpow]

/-- The explicit public lower-spacing allowance costs at most G in the root
scale. This generous loss is independent of the input and upper density. -/
theorem general_base_sqrt_scale {G b k : ℕ} (hG : 0 < G) :
    Real.sqrt (((G*b:ℕ):ℝ)*k) ≤ (G:ℝ)*Real.sqrt ((b:ℝ)*k) := by
  have hg : (1:ℝ) ≤ G := by exact_mod_cast hG
  have hs : Real.sqrt (G:ℝ) ≤ G := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith
  rw [Nat.cast_mul, mul_assoc,Real.sqrt_mul (Nat.cast_nonneg G)]
  exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)

/-- One absolute base coefficient works for every explicit spacing class.
Both output sides use the very same physical vectors. No higher product,
event finder, or conditional lifting interface is assumed. -/
theorem exists_generalEligibleBase :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ G D : ℕ, 0 < G →
      ∃ F : GeneralEligibleWitness 1 G D,
        F.negative = (fun _ => K*G) ∧ F.positive = (fun _ => K*G) ∧
          F.exponent = 1/2 := by
  obtain ⟨K,hK,h⟩ := CarrierBase.exists_closedVolumeSensitiveFamily
  refine ⟨K,hK,?_⟩
  intro G D hG
  have hKG : 0 < K*(G:ℝ) := mul_pos (by linarith) (by exact_mod_cast hG)
  have hex (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
      (hD : GeneralCarrier G D b J S) := h n (G*b) J S hhi (hD.eligibleDensity hG)
  choose F hF hn hp using hex
  refine ⟨{ negative := fun _ => K*G
            positive := fun _ => K*G
            exponent := 1/2
            negative_pos := fun _ => hKG
            positive_pos := fun _ => hKG
            exponent_nonneg := by norm_num
            witness := fun n b J S hhi hD => (F n b J S hhi hD).toLevelOne
            feasible := fun n b J S hhi hD =>
              (F n b J S hhi hD).toLevelOne_feasible (hF n b J S hhi hD)
            negative_load := ?_
            positive_load := ?_ },rfl,rfl,rfl⟩
  · intro n b J S hhi hD x hx
    have hx' := (eventPredicate_one_eq J S x) ▸ hx
    have hh := hn n b J S hhi hD x hx'
    rw [CarrierBase.EligibleFamily.toLevelOne_load]
    have hKg : K ≤ K*(G:ℝ) := by
      have hg : (1:ℝ) ≤ G := by exact_mod_cast hG
      nlinarith
    apply hh.trans
    simp only [liftVolume,lowerEventVolume_one]
    exact mul_le_mul_of_nonneg_right hKg (Real.sqrt_nonneg _)
  · intro n b J S hhi hD x hx
    have hx' := (eventPredicate_one_eq J S x) ▸ hx
    have hh := hp n b J S hhi hD x hx'
    rw [CarrierBase.EligibleFamily.toLevelOne_load]
    apply hh.trans
    rw [multiplicityEnvelope_half]
    simp only [liftCount,eventCount_one]
    have hs := general_base_sqrt_scale (b:=b) (k:=carrierSize J S) hG
    have hm := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ K)
    have hd := div_le_div_of_nonneg_right hm (Real.sqrt_nonneg (CarrierBase.localResetCount x J S:ℝ))
    convert hd using 1 <;> ring

/-- The unconditional first-level dual also populates the normalized actual
native-stage factory, with a single absolute coefficient before spacing loss. -/
theorem exists_generalBaseDetector :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ G D : ℕ, 0 < G →
      ∃ F : GeneralSamplerStage.DetectorFamily 1 G D,
        F.negative = (fun _ => K * G) ∧ F.positive = (fun _ => K * G) ∧
          F.exponent = 1 / 2 := by
  obtain ⟨K, hK, h⟩ := exists_generalEligibleBase
  refine ⟨K, hK, ?_⟩
  intro G D hG
  obtain ⟨F, hn, hp, he⟩ := h G D hG
  have hKG : 1 ≤ K * (G : ℝ) := by
    have hg : (1 : ℝ) ≤ G := by exact_mod_cast hG
    nlinarith
  refine ⟨{ toGeneralEligibleWitness := F
            negative_one_le := ?_
            positive_one_le := ?_
            exponent_pos := ?_
            exponent_half_le := ?_ }, hn, hp, he⟩
  · intro b _
    simpa only [hn] using hKG
  · intro b _
    simpa only [hp] using hKG
  · rw [he]
    norm_num
  · rw [he]

end MonoidProduct.FixedHeight
