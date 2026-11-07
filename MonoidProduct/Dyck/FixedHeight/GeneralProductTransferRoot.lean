import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerChargeIntegrationComplete
import MonoidProduct.Dyck.FixedHeight.GeneralCarrierTiers
import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchNative

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable
variable {q G Δ : ℕ}

/-- Public dense root parameters use only length and height, never the input. -/
def productRootParameters (q G Δ n : ℕ) (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) : Parameters G Δ n where
  S := denseMask (hostWindow n)
  b := 1
  J := hostWindow n
  B := 1
  C := 64
  W := (q+2)^2*n
  e := 8
  a := 8
  hi_le := le_rfl
  density := (denseMask_generalCarrier (hostWindow n)).mono hG hΔ
  thinning_pos := by decide

/-- Dense root carrier size is exactly the original physical input length. -/
theorem productRootParameters_size (q G Δ n : ℕ) (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) :
    (productRootParameters q G Δ n hG hΔ).k = n := by
  change carrierSize (hostWindow n) (denseMask (hostWindow n)) = n
  rw [carrierSize_denseMask ⟨le_rfl,le_rfl⟩]
  rfl

/-- The stronger higher-event volume promise is proved globally with a quadratic
height coefficient, including all physical words and zero length. -/
theorem productRootParameters_volume (q G Δ n : ℕ) (hG : 16 ≤ G) (hΔ : 16 ≤ Δ)
    (x : Word n) :
    liftVolume (q+1) (productRootParameters q G Δ n hG hΔ).J
      (productRootParameters q G Δ n hG hΔ).S x ≤ (productRootParameters q G Δ n hG hΔ).W := by
  change (∑ r ∈ Finset.range (q+1), eventVolume (extendWord x) (hostWindow n)
    (denseMask (hostWindow n)).starts r) ≤ (q+2)^2*n
  calc
    _ ≤ ∑ _r ∈ Finset.range (q+1), (q+2)*n := by
      apply Finset.sum_le_sum
      intro r hr
      have hb := eventVolume_le_length (extendWord x) (hostWindow n)
        (denseMask (hostWindow n)).starts r
      have hr' := Finset.mem_range.mp hr
      exact hb.trans (Nat.mul_le_mul_right n (by omega))
    _ ≤ _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; nlinarith

/-- Uniform root separator data from exact lower-height product and eligible
families. Geometry, all-input volume, validity, success and raw charge are proved. -/
theorem exists_rootSeparator_from_lower (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d) :
    ∀ n, 0 < n → Nonempty (GeneralBoundary.SeparatorGramData (k:=q+1) (finiteEventCount q) n 512
      (samplerNu t/2) (denseProductChargeCoefficient q G Δ t d ((q+2)^2)*H/(1/5000000)) (1/5000000)) := by
  intro n hnpos
  let p := productRootParameters q G Δ n hG hΔ
  have hk : 0 < p.k := by rw [productRootParameters_size]; exact hnpos
  exact exists_separatorGramData_dense hq D A B F p (by change 0 ≤ n; omega) hk
    512 t d ((q+2)^2) le_rfl ht hd rfl (productRootParameters_size q G Δ n hG hΔ)
    rfl rfl rfl rfl H hH hD (heightTheta_nonneg ht) hδ hnegative hpositive hB hn hp
    (by decide) rfl rfl (productRootParameters_volume q G Δ n hG hΔ)

/-- Actual finite native arbitrary-monoid circuits from lower-height induction
data only, with every root sampler and bounded-potential premise discharged. -/
theorem exists_nativeProduct_from_lower (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d) :
    ∀ n, ∃ Aout : GeneralBoundary.NativeProductCircuit (q+1) n,
      Aout.Correct (1/3) ∧ (Aout.queries:ℝ) ≤
        (8192*(1+12*(q+2:ℝ)^2*atomicWidth (q+1)*
          productBoundaryBudget (denseProductChargeCoefficient q G Δ t d ((q+2)^2)*H) (samplerNu t/2)))*
          Real.sqrt (n:ℝ) := by
  apply exists_nativeProduct_of_fixed_separator
    (denseProductChargeCoefficient q G Δ t d ((q+2)^2)*H) (samplerNu t/2)
    (mul_nonneg (denseProductChargeCoefficient_nonneg _ _ _ _ _ _) (by linarith))
    (by positivity [samplerNu_pos t])
  exact exists_rootSeparator_from_lower hq D A B F hG hΔ t d ht hd H hH hD hδ
    hnegative hpositive hB hn hp

/-- Retained exact full-product dual from the actual root construction,
with explicit linear lower-height coefficient for continuing induction. -/
theorem product_hasDual_from_lower (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d) :
    ∀ n, HasDual (orderedProd : (Fin n → DyckNF (q+1)) → DyckNF (q+1))
      ((12*(q+2:ℝ)^2*atomicWidth (q+1)*
        productBoundaryBudget (denseProductChargeCoefficient q G Δ t d ((q+2)^2)*H) (samplerNu t/2))*
        Real.sqrt (n:ℝ)) := by
  apply product_hasDual_of_fixed_separator
    (denseProductChargeCoefficient q G Δ t d ((q+2)^2)*H) (samplerNu t/2)
    (mul_nonneg (denseProductChargeCoefficient_nonneg _ _ _ _ _ _) (by linarith))
    (by positivity [samplerNu_pos t])
  exact exists_rootSeparator_from_lower hq D A B F hG hΔ t d ht hd H hH hD hδ
    hnegative hpositive hB hn hp

/-- Explicit multiplier of the retained full-product dual; the prior height
constant appears only linearly outside this definition. -/
noncomputable def productStepCoefficient (q G Δ t d : ℕ) : ℝ :=
  12*(q+2:ℝ)^2*atomicWidth (q+1)*
    productBoundaryBudget (denseProductChargeCoefficient q G Δ t d ((q+2)^2)) (samplerNu t/2)

/-- The complete physical root construction has a visibly linear exact-dual
induction coefficient, ready for the cubic-height scalar recurrence. -/
theorem product_hasDual_from_lower_linear (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d) :
    ∀ n, HasDual (orderedProd : (Fin n → DyckNF (q+1)) → DyckNF (q+1))
      ((productStepCoefficient q G Δ t d*H)*Real.sqrt (n:ℝ)) := by
  intro n
  have hh := product_hasDual_from_lower hq D A B F hG hΔ t d ht hd H hH hD hδ
    hnegative hpositive hB hn hp n
  convert hh using 1 <;> (try unfold productStepCoefficient productBoundaryBudget) <;> ring

/-- The explicit exact-dual multiplier is nonnegative at every finite height. -/
theorem productStepCoefficient_nonneg (q G Δ t d : ℕ) :
    0 ≤ productStepCoefficient q G Δ t d := by
  unfold productStepCoefficient productBoundaryBudget
  positivity [denseProductChargeCoefficient_nonneg q G Δ t d ((q+2)^2),samplerNu_pos t]

/-- One multiplier funds both the retained physical product dual and every
amplified native physical block used in the next height. -/
noncomputable def productResourceStepCoefficient (q G Δ t d : ℕ) : ℝ :=
  65536*(1+2*productStepCoefficient q G Δ t d)

/-- Exact full products supply real lower-product and native-block resources
with a single linear coefficient, including the physical query simulation. -/
theorem exists_productResources_of_dual {k : ℕ} (K H : ℝ) (hK : 0 ≤ K) (hH : 1 ≤ H)
    (hprod : ∀ n, HasDual (orderedProd : (Fin n → DyckNF k) → DyckNF k)
      ((K*H)*Real.sqrt (n:ℝ))) :
    ∃ D : LowerProductDual k, ∃ B : NativeBlockFamily k,
      D.coefficient ≤ (65536*(1+2*K))*H ∧ B.coefficient ≤ (65536*(1+2*K))*H := by
  let D := LowerProductDual.of_product (K*H) (by positivity) hprod
  let B := NativeBlockFamily.ofDual D
  refine ⟨D,B,?_,?_⟩
  · change 2*(K*H) ≤ _
    nlinarith [mul_nonneg hK (show 0 ≤ H by linarith)]
  · change 8*8192*(1+2*(K*H)) ≤ _
    nlinarith

/-- The constructed product root packages both resources needed at the next
height, with no oracle beyond the supplied lower-height induction data. -/
theorem exists_productResources_from_lower (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d) :
    ∃ Dnext : LowerProductDual (q+1), ∃ Bnext : NativeBlockFamily (q+1),
      Dnext.coefficient ≤ productResourceStepCoefficient q G Δ t d*H ∧
      Bnext.coefficient ≤ productResourceStepCoefficient q G Δ t d*H := by
  exact exists_productResources_of_dual (productStepCoefficient q G Δ t d) H
    (productStepCoefficient_nonneg q G Δ t d) hH
    (product_hasDual_from_lower_linear hq D A B F hG hΔ t d ht hd H hH hD hδ
      hnegative hpositive hB hn hp)

/-- Literal native circuit extraction also has an explicit linear multiplier
in the prior height coefficient, without dropping the extraction overhead. -/
theorem exists_nativeProduct_from_lower_linear (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (hG : 16 ≤ G) (hΔ : 16 ≤ Δ) (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d) :
    ∀ n, ∃ Aout : GeneralBoundary.NativeProductCircuit (q+1) n,
      Aout.Correct (1/3) ∧ (Aout.queries:ℝ) ≤
        (8192*(1+productStepCoefficient q G Δ t d))*H*Real.sqrt (n:ℝ) := by
  intro n
  obtain ⟨Aout,hA,hcap⟩ := exists_nativeProduct_from_lower hq D A B F hG hΔ t d ht hd
    H hH hD hδ hnegative hpositive hB hn hp n
  refine ⟨Aout,hA,hcap.trans ?_⟩
  rw [productBoundaryBudget_mul]
  have hh : 8192*(1+productStepCoefficient q G Δ t d*H) ≤
      (8192*(1+productStepCoefficient q G Δ t d))*H := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (n:ℝ))
  convert hm using 1 <;> (try unfold productStepCoefficient) <;> ring

end MonoidProduct.FixedHeight.GeneralTerminal
