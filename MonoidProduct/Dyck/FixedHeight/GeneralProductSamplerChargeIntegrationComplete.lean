import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerChargeIntegrationDense
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerPivotProfile
import MonoidProduct.Dyck.FixedHeight.GeneralProductTransferBudget

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped MonoidProduct.ColoredInversion
attribute [local instance] Classical.decEq Classical.propDecidable
variable {q G Δ n : ℕ}

/-- Explicit fresh-pivot coefficient after dense physical normalization. -/
noncomputable def denseFreshProductCoefficient (q G Δ t d v : ℕ) : ℝ :=
  16*inheritedFinderCoefficient q Δ 1*((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64)*
    (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*1024)))*
    (1024:ℝ)^(heightTheta t/2)*((v:ℝ)+1)*(1+Real.log (1024:ℝ))^d*
    ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1))

/-- Dense full-product raw charge coefficient is linear in the prior height constant. -/
noncomputable def denseProductChargeCoefficient (q G Δ t d v : ℕ) : ℝ :=
  2*((2:ℝ)^(88*(t+1)^2)*((v:ℝ)+1)+denseFreshProductCoefficient q G Δ t d v)+
    denseProductFinishCoefficient G 1024 v

/-- The complete actual physical product sampler has a count envelope with
half the scheduled exponent, derived only from lower-height exact-dual data
and their scalar coefficient bounds. No sampler charge premise remains. -/
theorem pivotProductSampler_charge_dense (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (hk : 0 < p.k)
    (M t d v : ℕ) (hM : M ≤ 512) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (hb : p.b = 1) (hkn : p.k = n) (hW : p.W = v*n)
    (hC : p.C = 64) (he : p.e = 8) (ha : p.a = 8)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H)
    (hθ : 0 ≤ heightTheta t) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d)
    (x : Word n) :
    preparationCharge (pivotProductSampler hq D A B F M p hJ 1024) x
      (finalValidityCost (B q le_rfl) D M) ≤
      denseProductChargeCoefficient q G Δ t d v*H*Real.sqrt (n:ℝ)*
        countEnvelope (samplerNu t/2) (liftCount q p.J p.S x) := by
  have ha0 : 0 < p.a := by omega
  have hH0 : 0 ≤ H := by linarith
  have hε0 : 0 ≤ samplerNu t/2 := by positivity [samplerNu_pos t]
  have hε1 : samplerNu t/2 ≤ 1 := (samplerNu_half_le_eighth ht).trans (by norm_num)
  have hgap : samplerNu t/2 ≤ samplerAlpha t/2 := by linarith [samplerNu_le_alpha ht]
  have hc := pivotSampler_cost_from_duals A B F p hJ 1024 t d (by decide) hk ha0
    H (samplerNu t/2) hH hθ hε0 hε1 hgap hB hn hp x
  have hs := productScale_dense_linear A p t d v ht hd H hH0 hk hb hkn hW hC he ha
    hδ hnegative hpositive x
  have hf := productFinish_dense_linear A B F p hJ hk ha0 D hq M v hM hb hkn hW
    H hH (hB q le_rfl) hD t ht x
  have hvol := dense_volumeScale_le n v
  let K : ℝ := 16*inheritedFinderCoefficient q Δ H*((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64)*
    (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*1024)))*
    (1024:ℝ)^(heightTheta t/2)*countEnvelope (samplerNu t/2) (liftCount q p.J p.S x)*
    (1+Real.log (1024:ℝ))^d*((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1))
  have hK : 0 ≤ K := by
    dsimp [K,inheritedFinderCoefficient]
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1024)
    positivity [samplerAlpha_pos (t+1),finderRoot_nonneg (2*(Δ+2)) 2,countEnvelope_pos (samplerNu t/2) (liftCount q p.J p.S x)]
  have hv := mul_le_mul_of_nonneg_left hvol hK
  have hcost : (pivotSampler A B F p hJ 1024).cost x ≤
      (((2:ℝ)^(88*(t+1)^2)*((v:ℝ)+1))+denseFreshProductCoefficient q G Δ t d v)*H*
        Real.sqrt (n:ℝ)*countEnvelope (samplerNu t/2) (liftCount q p.J p.S x) := by
    unfold freshProfileCoefficient at hc
    rw [hb,hkn,hW] at hc
    simp only [Nat.cast_one,mul_one] at hc
    have hh := add_le_add hs hv
    apply hc.trans
    convert hh using 1 <;> (try simp only [K,denseFreshProductCoefficient,inheritedFinderCoefficient,countEnvelope]) <;> ring
  rw [pivotProductSampler_charge]
  change 2*_ + prepExpectation _ x _ ≤ _
  have hh := add_le_add (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)) hf
  convert hh using 1 <;> (try unfold denseProductChargeCoefficient) <;> ring

/-- Exact separator Grams are now supplied by the actual physical sampler,
with no remaining query-charge or sampler-success premise. -/
theorem exists_separatorGramData_dense (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (hk : 0 < p.k)
    (M t d v : ℕ) (hM : M ≤ 512) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (hb : p.b = 1) (hkn : p.k = n) (hW : p.W = v*n)
    (hC : p.C = 64) (he : p.e = 8) (ha : p.a = 8)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H)
    (hθ : 0 ≤ heightTheta t) (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b = H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d)
    (hMpos : 0 < M) (hhost : p.J = hostWindow n) (hS : p.S.starts = p.J.positions)
    (hV : ∀ x : Word n, liftVolume (q+1) p.J p.S x ≤ p.W) :
    Nonempty (GeneralBoundary.SeparatorGramData (k:=q+1) (finiteEventCount q) n M
      (samplerNu t/2) (denseProductChargeCoefficient q G Δ t d v*H/(1/5000000)) (1/5000000)) := by
  apply exists_separatorGramData_of_pivotSampler hq D A B F M hMpos p hJ
    (by decide : 1024 ≤ 1024) (by omega) (by omega) (by omega)
    (by omega) hhost hS hV (samplerNu t/2) (denseProductChargeCoefficient q G Δ t d v*H)
  intro x
  have hc := pivotProductSampler_charge_dense hq D A B F p hJ hk M t d v hM ht hd
    hb hkn hW hC he ha H hH hD hθ hδ hnegative hpositive hB hn hp x
  rw [finiteEventCount_eq_sources p hhost hS x]
  exact hc

/-- Every explicit raw product coefficient is nonnegative. -/
theorem denseProductChargeCoefficient_nonneg (q G Δ t d v : ℕ) :
    0 ≤ denseProductChargeCoefficient q G Δ t d v := by
  have hden : 0 < 1-stageEnvelopeRatio := sub_pos.mpr stageEnvelopeRatio_mem.2
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1024)
  unfold denseProductChargeCoefficient denseFreshProductCoefficient
    denseProductFinishCoefficient fixedProductTerminalCoefficient inheritedFinderCoefficient
  positivity [samplerAlpha_pos (t+1),finderRoot_nonneg (2*(Δ+2)) 2]

end MonoidProduct.FixedHeight.GeneralTerminal
