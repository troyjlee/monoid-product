import MonoidProduct.Dyck.FixedHeight.CarrierThinningDensity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit public spacing constants for height-parametric induction

The physical scale remains exactly bB under thinning. Separate lower and upper
constants are retained, so the induction does not silently reuse the fixed
spacing class after thinning. Eligibility may be deleted without changing it.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning

/-- Two explicit hereditary carrier bounds at a public physical scale. The
integer upper form avoids rounding or division at recursive windows. -/
structure GeneralCarrier (G D b : ℕ) (J : Window) (S : PublicMask) : Prop where
  scale_pos : 0 < b
  lower : ∀ H, H.Within J → 0 < carrierSize H S → H.length ≤ G*b*carrierSize H S
  upper : ∀ H, H.Within J → b*carrierSize H S ≤ D*(b+H.length)

/-- Physical restriction preserves both public spacing constants. -/
theorem GeneralCarrier.restrict {G D b : ℕ} {J H : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hH : H.Within J) : GeneralCarrier G D b H S :=
  ⟨h.scale_pos,fun K hK => h.lower K ⟨hH.1.trans hK.1,hK.2.trans hH.2⟩,
    fun K hK => h.upper K ⟨hH.1.trans hK.1,hK.2.trans hH.2⟩⟩

/-- Deleting eligible starts does not alter either physical carrier bound. -/
theorem GeneralCarrier.same_carrier {G D b : ℕ} {J : Window} {S T : PublicMask}
    (h : GeneralCarrier G D b J S) (hT : T.carrier = S.carrier) :
    GeneralCarrier G D b J T := by
  refine ⟨h.scale_pos,?_,?_⟩
  · intro H hH hk
    simpa only [carrierSize,hT] using h.lower H hH (by simpa only [carrierSize,hT] using hk)
  · intro H hH
    simpa only [carrierSize,hT] using h.upper H hH

/-- Enlarging explicit spacing allowances is harmless. -/
theorem GeneralCarrier.mono {G D G' D' b : ℕ} {J : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hG : G ≤ G') (hD : D ≤ D') :
    GeneralCarrier G' D' b J S := by
  refine ⟨h.scale_pos,?_,?_⟩
  · intro H hH hk
    exact (h.lower H hH hk).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b hG))
  · intro H hH
    exact (h.upper H hH).trans (Nat.mul_le_mul_right _ hD)

/-- Every realized public-list thinning has controlled spacing at exactly bB.
No probabilistic event, input condition, or eligibility assumption is needed. -/
theorem GeneralCarrier.thin {G D b B : ℕ} {J : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hB : 0 < B) (σ : Mask S.carrier B) :
    GeneralCarrier (4*G) (D+2) (b*B) J (CarrierThinning.thin S hB σ) := by
  refine ⟨Nat.mul_pos h.scale_pos hB,?_,?_⟩
  · intro H hH hk
    have hsub : carrierSize H (CarrierThinning.thin S hB σ) ≤ carrierSize H S := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_inter.mpr ⟨selectedCarrier_subset _ hB σ (Finset.mem_inter.mp hi).1,
        (Finset.mem_inter.mp hi).2⟩
    have hl := h.lower H hH (hk.trans_le hsub)
    have hc := original_count_le_selected S.carrier hB σ H
    change carrierSize H S ≤ B*(carrierSize H (CarrierThinning.thin S hB σ)+2) at hc
    have hc' : carrierSize H (CarrierThinning.thin S hB σ)+2 ≤
        3*carrierSize H (CarrierThinning.thin S hB σ) := by omega
    have hmult := Nat.mul_le_mul_left (G*b) (hc.trans (Nat.mul_le_mul_left B hc'))
    nlinarith
  · intro H hH
    have hs := selected_count_mul_le_original_add S.carrier hB σ H
    change B*carrierSize H (CarrierThinning.thin S hB σ) ≤ carrierSize H S+2*B at hs
    have hm := Nat.mul_le_mul_left b hs
    have hu := h.upper H hH
    have hb : b ≤ b*B := by nlinarith
    have hd := Nat.mul_le_mul_left D hb
    nlinarith

/-- The existing unconditional eligible base applies after a public scale
inflation, whose dependence on G remains explicit. -/
theorem GeneralCarrier.eligibleDensity {G D b : ℕ} {J : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hG : 0 < G) : CarrierBase.EligibleDensity (G*b) J S := by
  refine ⟨Nat.mul_pos hG h.scale_pos,?_⟩
  intro H hH hk
  have hl := h.lower H hH hk
  nlinarith

/-- The former fixed-16 carrier API is contained in the explicit class. -/
theorem CarrierBase.CarrierDensity.general {b : ℕ} {J : Window} {S : PublicMask}
    (h : CarrierDensity b J S) : GeneralCarrier 16 16 b J S := by
  refine ⟨h.lower.1,h.lower.2,?_⟩
  intro H hH
  have hb : (0:ℝ) < b := by exact_mod_cast h.lower.1
  have hu := mul_le_mul_of_nonneg_left (h.upper H hH) hb.le
  have he : (b:ℝ)*(16*(1+(H.length:ℝ)/b)) = 16*(b+H.length) := by field_simp
  rw [he] at hu
  exact_mod_cast hu

/-- A physical leaf at or below the scale has at most twice the public upper
spacing allowance of carrier addresses, uniformly over eligible deletions. -/
theorem GeneralCarrier.small {G D b : ℕ} {J H : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hH : H.Within J) (hL : H.length ≤ b) :
    carrierSize H S ≤ 2*D := by
  have hu := h.upper H hH
  have hb := h.scale_pos
  nlinarith

/-- In a larger physical node, the public carrier count has the required density
scale for the fourth-root native detector cap. -/
theorem GeneralCarrier.large {G D b : ℕ} {J H : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hH : H.Within J) (hL : b ≤ H.length) :
    b*carrierSize H S ≤ 2*D*H.length := by
  have hu := h.upper H hH
  nlinarith

/-- Real-valued upper density for the native geometric cost inequalities. -/
theorem GeneralCarrier.upper_real {G D b : ℕ} {J H : Window} {S : PublicMask}
    (h : GeneralCarrier G D b J S) (hH : H.Within J) :
    (carrierSize H S:ℝ) ≤ (D:ℝ)*(1+(H.length:ℝ)/b) := by
  have hb : (0:ℝ) < b := by exact_mod_cast h.scale_pos
  have hu : (b:ℝ)*carrierSize H S ≤ (D:ℝ)*(b+H.length) := by exact_mod_cast h.upper H hH
  calc
    _ ≤ (D:ℝ)*(b+H.length)/b := (le_div_iff₀ hb).mpr (by nlinarith)
    _ = _ := by field_simp

end MonoidProduct.FixedHeight
