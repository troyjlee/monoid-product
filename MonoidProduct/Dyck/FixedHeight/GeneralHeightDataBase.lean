import MonoidProduct.Dyck.FixedHeight.GeneralHeightData

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional initialization and coefficient enlargement for height data -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralTerminal

/-- Enlarging the common coefficient retains every physical product and block,
and enlarges the bounds of each identical exact eligible witness. -/
noncomputable def HeightData.enlarge {h t : ℕ} {H K : ℝ} (P : HeightData h t H)
    (hHK : H ≤ K) : HeightData h t K where
  coefficient_one := P.coefficient_one.trans hHK
  product := P.product
  product_bound r hr := (P.product_bound r hr).trans hHK
  block := P.block
  block_bound r hr := (P.block_bound r hr).trans hHK
  eligible r h1 hr := (P.eligible r h1 hr).enlarge (heightNegative K r) (heightPositive K r)
    (fun b => by rw [P.negative]; exact (heightProfiles_coefficient_mono hHK r b).1)
    (fun b => by rw [P.positive]; exact (heightProfiles_coefficient_mono hHK r b).2)
  negative _ _ _ := rfl
  positive _ _ _ := rfl
  exponent := P.exponent

/-- The two low physical products used before the first height lift. -/
noncomputable def lowProduct (r : ℕ) (hr : r ≤ 1) : LowerProductDual r := by
  match r with
  | 0 => exact productBaseZero
  | 1 => exact productBaseOne
  | r + 2 => omega

/-- A common absolute coefficient for both lower products and their actual
native block implementations; its only free input is the absolute E₁ base. -/
noncomputable def heightBaseConstant (K : ℝ) : ℝ :=
  1 + K + productBaseZero.coefficient + productBaseOne.coefficient +
    (NativeBlockFamily.ofDual productBaseZero).coefficient +
    (NativeBlockFamily.ofDual productBaseOne).coefficient

theorem heightBaseConstant_bounds {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ heightBaseConstant K ∧ K ≤ heightBaseConstant K ∧
    (∀ r hr, (lowProduct r hr).coefficient ≤ heightBaseConstant K) ∧
    ∀ r hr, (NativeBlockFamily.ofDual (lowProduct r hr)).coefficient ≤
      heightBaseConstant K := by
  have h0 := productBaseZero.nonneg
  have h1 := productBaseOne.nonneg
  have hB0 := (NativeBlockFamily.ofDual productBaseZero).nonneg
  have hB1 := (NativeBlockFamily.ofDual productBaseOne).nonneg
  unfold heightBaseConstant
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => change productBaseZero.coefficient ≤ _; linarith
    | 1 => change productBaseOne.coefficient ≤ _; linarith
    | r + 2 => omega
  · intro r hr
    match r with
    | 0 => change (NativeBlockFamily.ofDual productBaseZero).coefficient ≤ _; linarith
    | 1 => change (NativeBlockFamily.ofDual productBaseOne).coefficient ≤ _; linarith
    | r + 2 => omega

/-- The complete base of the simultaneous induction is actual and unconditional.
Only the explicit public lower-spacing tier depends on the chosen horizon. -/
theorem exists_heightData_base : ∃ A : ℝ, 1 ≤ A ∧ ∀ h : ℕ,
    Nonempty (HeightData h 1 (A * carrierTierLower h 1)) := by
  obtain ⟨K, hK, hbase⟩ := exists_generalBaseDetector
  let A := heightBaseConstant K
  obtain ⟨hA, hKA, hpA, hbA⟩ := heightBaseConstant_bounds hK
  refine ⟨A, hA, ?_⟩
  intro h
  let G := carrierTierLower h 1
  let D := carrierTierUpper h 1
  let H : ℝ := A * G
  have hG : 0 < G := lt_of_lt_of_le (by decide) (carrierTierLower_ge h 1)
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hAH : A ≤ H := by dsimp [H]; nlinarith
  have hH : 1 ≤ H := hA.trans hAH
  obtain ⟨E, hN, hP, hε⟩ := hbase G D hG
  have hn (b : ℕ) : E.negative b ≤ heightNegative H 1 b := by
    rw [hN]
    simp only [heightNegative, heightTheta, heightLogDegree]
    norm_num
    exact mul_le_mul_of_nonneg_right hKA (Nat.cast_nonneg _)
  have hp (b : ℕ) : E.positive b ≤ heightPositive H 1 b := by
    rw [hP]
    simp only [heightPositive, heightLogDegree]
    norm_num
    exact mul_le_mul_of_nonneg_right hKA (Nat.cast_nonneg _)
  let F := E.enlarge (heightNegative H 1) (heightPositive H 1) hn hp
  let family (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ 1) :
      DetectorFamily r (carrierTierLower h r) (carrierTierUpper h r) := by
    have he : r = 1 := by omega
    subst r
    exact F
  refine ⟨{
    coefficient_one := hH
    product := lowProduct
    product_bound := fun r hr => (hpA r hr).trans hAH
    block := fun r hr => NativeBlockFamily.ofDual (lowProduct r hr)
    block_bound := fun r hr => (hbA r hr).trans hAH
    eligible := family
    negative := ?_
    positive := ?_
    exponent := ?_ }⟩
  · intro r h1 hr
    have he : r = 1 := by omega
    subst r
    rfl
  · intro r h1 hr
    have he : r = 1 := by omega
    subst r
    rfl
  · intro r h1 hr
    have he : r = 1 := by omega
    subst r
    change E.exponent = heightDelta 1
    rw [hε]
    norm_num [heightDelta]

end MonoidProduct.FixedHeight
