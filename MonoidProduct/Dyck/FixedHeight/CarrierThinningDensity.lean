import MonoidProduct.Dyck.FixedHeight.CarrierThinningRanks

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Explicit inherited spacing constants for arbitrary-carrier thinning

At the original product scale `bB`, the lower spacing constant is 48.
Equivalently the existing `EligibleDensity` constant 16 holds at scale `3bB`.
The separate upper spacing constant at that inflated scale is 48. We do not
claim closure of the fixed-16 two-sided `CarrierDensity` structure.
-/

namespace MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.M2 CarrierBase

/-- At most two boundary public groups supplement the density of selected
addresses in any physical subwindow. This is deterministic for every seed. -/
theorem selected_count_mul_le_original_add (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) (H : Window) :
    B * eligibleSize H (selectedCarrier P hB σ) ≤ eligibleSize H P + 2 * B := by
  classical
  by_cases hz : eligibleSize H (selectedCarrier P hB σ) = 0
  · simp [hz]
  have hpos : 0 < (eligible H (selectedCarrier P hB σ)).card := by
    change 0 < eligibleSize H (selectedCarrier P hB σ)
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have hiP := (mem_selectedCarrier.mp (Finset.mem_inter.mp hi).1).1
  have hiR := (rank_mem_window_iff hiP).mpr (Finset.mem_inter.mp hi).2
  have hab : cut P H.lo ≤ cut P H.hi := by
    have := mem_positions.mp hiR
    dsimp [rankWindow] at this
    omega
  have hcount : eligibleSize H (selectedCarrier P hB σ) ≤
      cut P H.hi / B + 1 - cut P H.lo / B := by
    have hcard : ((eligible H (selectedCarrier P hB σ)).image
        (fun i => (site P hB i).1.val)).card = (eligible H (selectedCarrier P hB σ)).card := by
      apply Finset.card_image_iff.mpr
      intro i hi j hj heq
      exact selected_group_injective (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1
        (Fin.ext heq)
    have hsub : (eligible H (selectedCarrier P hB σ)).image
        (fun i => (site P hB i).1.val) ⊆ Finset.Icc (cut P H.lo / B) (cut P H.hi / B) := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      have hiP := (mem_selectedCarrier.mp (Finset.mem_inter.mp hi).1).1
      have hiR := mem_positions.mp ((rank_mem_window_iff hiP).mpr (Finset.mem_inter.mp hi).2)
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hiR.1, Nat.div_le_div_right hiR.2.le⟩
    have hc := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at hc
    exact hc
  have hquot : cut P H.lo / B ≤ cut P H.hi / B := Nat.div_le_div_right hab
  have hq : (cut P H.hi / B + 1 - cut P H.lo / B) + cut P H.lo / B =
      cut P H.hi / B + 1 := by omega
  have hmul := Nat.mul_le_mul_left B hcount
  have hlo := Nat.mod_add_div (cut P H.lo) B
  have hhi := Nat.mod_add_div (cut P H.hi) B
  have hmodlo := Nat.mod_lt (cut P H.lo) hB
  have hmodhi := Nat.zero_le (cut P H.hi % B)
  have hlen : (rankWindow P H).length + cut P H.lo = cut P H.hi := by
    dsimp [Window.length, rankWindow]
    omega
  have hqB := congrArg (fun n => B * n) hq
  rw [eligibleSize_eq_rankWindow_length P H]
  nlinarith

/-- Local carrier output size is `O(k/B+1)` with the explicit two-boundary-group
allowance, even if the original public list extends beyond the host. -/
theorem selected_local_card_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) (H : Window) :
    eligibleSize H (selectedCarrier P hB σ) ≤ eligibleSize H P / B + 2 := by
  have hmul := selected_count_mul_le_original_add P hB σ H
  by_cases hs : eligibleSize H (selectedCarrier P hB σ) ≤ 2
  · exact hs.trans (Nat.le_add_left 2 _)
  have hsub : eligibleSize H (selectedCarrier P hB σ) - 2 + 2 =
      eligibleSize H (selectedCarrier P hB σ) := by omega
  have hdiv : eligibleSize H (selectedCarrier P hB σ) - 2 ≤ eligibleSize H P / B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    nlinarith
  omega

/-- Thinning preserves the lower physical density with fixed constant 48
at the natural product scale `bB`. -/
theorem lower_density_product_scale {b B : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierBase.EligibleDensity b J S) (hB : 0 < B)
    (σ : Mask S.carrier B) {H : Window} (hH : H.Within J)
    (hpos : 0 < carrierSize H (thin S hB σ)) :
    H.length ≤ 48 * (b * B) * carrierSize H (thin S hB σ) := by
  have hsub : carrierSize H (thin S hB σ) ≤ carrierSize H S := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_inter.mpr ⟨selectedCarrier_subset _ hB σ (Finset.mem_inter.mp hi).1,
      (Finset.mem_inter.mp hi).2⟩
  have hlength := hD.2 H hH (hpos.trans_le hsub)
  have hcount := original_count_le_selected S.carrier hB σ H
  change carrierSize H S ≤ B * (carrierSize H (thin S hB σ) + 2) at hcount
  have hs : carrierSize H (thin S hB σ) + 2 ≤ 3 * carrierSize H (thin S hB σ) := by omega
  calc
    _ ≤ 16 * b * carrierSize H S := hlength
    _ ≤ 16 * b * (B * (carrierSize H (thin S hB σ) + 2)) := Nat.mul_le_mul_left _ hcount
    _ ≤ 16 * b * (B * (3 * carrierSize H (thin S hB σ))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ring

/-- The existing lower-density API applies to every thinned carrier at
inflated scale `3bB`; eligibility itself may be arbitrarily sparse. -/
theorem eligibleDensity_thin {b B : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierBase.EligibleDensity b J S) (hB : 0 < B) (σ : Mask S.carrier B) :
    CarrierBase.EligibleDensity (3 * b * B) J (thin S hB σ) := by
  refine ⟨by have := hD.1; nlinarith, ?_⟩
  intro H hH hpos
  have h := lower_density_product_scale hD hB σ hH hpos
  convert h using 1; ring

/-- The original upper density and one-per-public-group thinning give
upper density constant 48 at the same inflated lower-density scale `3bB`. -/
theorem upper_density_thin {b B : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierDensity b J S) (hB : 0 < B) (σ : Mask S.carrier B)
    {H : Window} (hH : H.Within J) :
    (carrierSize H (thin S hB σ) : ℝ) ≤
      48 * (1 + (H.length : ℝ) / (3 * b * B : ℕ)) := by
  have hb : 0 < b := hD.lower.1
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hBone : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hsel := selected_count_mul_le_original_add S.carrier hB σ H
  change B * carrierSize H (thin S hB σ) ≤ carrierSize H S + 2 * B at hsel
  have hselR : (B : ℝ) * carrierSize H (thin S hB σ) ≤ carrierSize H S + 2 * (B : ℝ) := by
    exact_mod_cast hsel
  have hu := mul_le_mul_of_nonneg_left (hD.upper H hH) hbR.le
  have hur : (b : ℝ) * carrierSize H S ≤ 16 * b + 16 * H.length := by
    convert hu using 1; field_simp
  have hmult := mul_le_mul_of_nonneg_left hselR hbR.le
  have he : (48 : ℝ) * (1 + (H.length : ℝ) / (3 * b * B : ℕ)) =
      (48 * (b : ℝ) * B + 16 * H.length) / ((b : ℝ) * B) := by
    push_cast
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ (mul_pos hbR hBR)).mpr
  have hbb : (b : ℝ) ≤ b * B := by nlinarith
  nlinarith

/-- The full inherited spacing contract uses lower constant 16 at scale
`3bB` and separate upper constant 48, rather than falsely claiming fixed-16 closure. -/
theorem density_thin {b B : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierDensity b J S) (hB : 0 < B) (σ : Mask S.carrier B) :
    CarrierBase.EligibleDensity (3 * b * B) J (thin S hB σ) ∧
      ∀ H : Window, H.Within J → (carrierSize H (thin S hB σ) : ℝ) ≤
        48 * (1 + (H.length : ℝ) / (3 * b * B : ℕ)) :=
  ⟨eligibleDensity_thin hD.lower hB σ, fun _ hH => upper_density_thin hD hB σ hH⟩

end MonoidProduct.FixedHeight.CarrierThinning
