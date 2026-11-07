import MonoidProduct.Dyck.FixedHeight.CarrierThinningDensity
import MonoidProduct.Dyck.FixedHeight.EventOneSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Two-sided regularity of actual one-per-physical-block masks -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning

/-- Dense original physical coordinates are grouped into blocks, with one
public slot selected in every group. Both spacing constants remain within
sixteen at the uninflated block scale, including a final null slot. -/
theorem densePhysicalThinning_density (J : Window) {B : ℕ} (hB : 0 < B)
    (σ : Mask (denseMask J).carrier B) :
    CarrierDensity B J (thin (denseMask J) hB σ) := by
  refine ⟨⟨hB, ?_⟩, ?_⟩
  · intro H hH hk
    have h := original_count_le_selected (denseMask J).carrier hB σ H
    change carrierSize H (denseMask J) ≤ B * (carrierSize H (thin (denseMask J) hB σ) + 2) at h
    rw [carrierSize_denseMask hH] at h
    nlinarith
  · intro H hH
    have h := selected_count_mul_le_original_add (denseMask J).carrier hB σ H
    change B * carrierSize H (thin (denseMask J) hB σ) ≤
      carrierSize H (denseMask J) + 2 * B at h
    rw [carrierSize_denseMask hH] at h
    have hR : (B : ℝ) * carrierSize H (thin (denseMask J) hB σ) ≤ H.length + 2 * (B : ℝ) := by
      exact_mod_cast h
    have hBp : (0 : ℝ) < B := by exact_mod_cast hB
    have hh : (0 : ℝ) ≤ H.length := by positivity
    have he : 16 * (1 + (H.length : ℝ) / B) =
        (16 * B + 16 * H.length) / (B : ℝ) := by field_simp
    rw [he]
    apply (le_div_iff₀ hBp).mpr
    nlinarith

end MonoidProduct.FixedHeight
