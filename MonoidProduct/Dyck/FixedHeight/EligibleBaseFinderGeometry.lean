import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderDetector

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Separate carrier upper density and physical-halving finder invariants -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- The upper-spacing constant is independent of the fixed lower-density
constant sixteen. This permits the constant inflation required by thinning. -/
def FinderUpperDensity (C : ℝ) (b : ℕ) (J : Window) (S : PublicMask) : Prop :=
  0 ≤ C ∧ ∀ H : Window, H.Within J →
    (carrierSize H S : ℝ) ≤ C * (1 + (H.length : ℝ) / b)

/-- The separate upper-density guarantee inherits to every physical subwindow. -/
theorem FinderUpperDensity.restrict {C : ℝ} {b : ℕ} {J H : Window} {S : PublicMask}
    (hC : FinderUpperDensity C b J S) (hH : H.Within J) : FinderUpperDensity C b H S :=
  ⟨hC.1, fun K hK => hC.2 K ⟨hH.1.trans hK.1, hK.2.trans hH.2⟩⟩

/-- Deleting eligibility does not change either carrier count or upper density. -/
theorem FinderUpperDensity.restrictStarts {C : ℝ} {b : ℕ} {J : Window} {S : PublicMask}
    (hC : FinderUpperDensity C b J S) (E : Finset ℕ) (hE : E ⊆ S.starts) :
    FinderUpperDensity C b J (S.restrictStarts E hE) := hC

/-- Existing two-sided sixteen-spacing is a special case, not a closure assumption. -/
theorem CarrierDensity.finderUpper {b : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierDensity b J S) : FinderUpperDensity 16 b J S :=
  ⟨by norm_num, hD.upper⟩

/-- Base nodes of length at most b contain at most 2C carrier addresses. -/
theorem FinderUpperDensity.small {C : ℝ} {b : ℕ} {J H : Window} {S : PublicMask}
    (hC : FinderUpperDensity C b J S) (hb : 0 < b) (hH : H.Within J)
    (hlen : H.length ≤ b) : (carrierSize H S : ℝ) ≤ 2 * C := by
  have hd : (H.length : ℝ) / b ≤ 1 :=
    (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hlen)
  have h := hC.2 H hH
  have hC0 := hC.1
  nlinarith

/-- At a nonbase node the public carrier count is O(length/b), with its
own explicit upper-spacing constant. -/
theorem FinderUpperDensity.large {C : ℝ} {b : ℕ} {J H : Window} {S : PublicMask}
    (hC : FinderUpperDensity C b J S) (hb : 0 < b) (hH : H.Within J)
    (hlen : b ≤ H.length) : (b : ℝ) * carrierSize H S ≤ 2 * C * H.length := by
  have h := mul_le_mul_of_nonneg_right (hC.2 H hH) (Nat.cast_nonneg b)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : C * (1 + (H.length : ℝ) / b) * b = C * (b + H.length) := by
    field_simp
  rw [he] at h
  have hl : (b : ℝ) ≤ H.length := by exact_mod_cast hlen
  have hC0 := hC.1
  nlinarith

/-- Closed volume decreases under physical restriction, with every blocker retained. -/
theorem localClosedVolume_restrict {n : ℕ} {H J : Window} {S : PublicMask}
    (hH : H.Within J) (x : M2Word n) : localClosedVolume x H S ≤ localClosedVolume x J S := by
  change closedVolume (extendWord x) H S.starts ≤ closedVolume (extendWord x) J S.starts
  rw [← eventVolume_zero, ← eventVolume_zero]
  exact eventVolume_restrict hH 0

/-- Fixed carrier counts decrease under restriction without deleting eligible blockers. -/
theorem carrierSize_restrict {H J : Window} {S : PublicMask} (hH : H.Within J) :
    carrierSize H S ≤ carrierSize J S := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiS, hlo, hhi⟩ := mem_eligible.mp hi
  exact mem_eligible.mpr ⟨hiS, hH.1.trans hlo, hhi.trans_le hH.2⟩

/-- The left physical half is always a subwindow. -/
theorem firstHalf_within (J : Window) (hJ : J.lo ≤ J.hi) : J.firstHalf.Within J := by
  dsimp [Window.Within, Window.firstHalf, Window.midpoint, Window.length]
  omega

/-- The right physical half is always a subwindow when the node is well-formed. -/
theorem secondHalf_within (J : Window) (hJ : J.lo ≤ J.hi) : J.secondHalf.Within J := by
  dsimp [Window.Within, Window.secondHalf, Window.midpoint, Window.length]
  omega

/-- Both branches of a nonbase node strictly decrease length and have at most
ceiling half its physical coordinates. -/
theorem finderHalf_bounds {b : ℕ} (J : Window) (hb : 1 ≤ b) (hn : ¬J.length ≤ b) :
    J.firstHalf.length < J.length ∧ J.secondHalf.length < J.length ∧
      J.firstHalf.length ≤ (J.length + 1) / 2 ∧
      J.secondHalf.length ≤ (J.length + 1) / 2 := by
  have h := midpoint_children J (by omega : 1 < J.length)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end MonoidProduct.FixedHeight.CarrierBase
