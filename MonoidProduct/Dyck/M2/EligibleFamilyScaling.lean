import MonoidProduct.Dyck.M2.EligibleFamily

set_option linter.style.header false

/-! # Public eligible-size scaling and sentinel-volume bounds -/
namespace MonoidProduct.M2
open MonoidProduct.Infix

/-- Cauchy-Schwarz with contracting public sizes and sentinel volumes pays
both negative children under the public fourth-root size scales. -/
theorem eligibleScale_negative_volume {k l₁ l₂ v v₁ v₂ : ℝ}
    (hk : 0 < k) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hlen : l₁ + l₂ ≤ k) (hvol : v₁ + v₂ ≤ v) :
    separatorScale k l₁ ^ 2 * Real.sqrt (l₁ + v₁) +
      separatorScale k l₂ ^ 2 * Real.sqrt (l₂ + v₂) ≤ Real.sqrt (k + v) := by
  rw [separatorScale_sq, separatorScale_sq]
  have ha₁ := Real.sq_sqrt (show 0 ≤ l₁ / k by positivity)
  have ha₂ := Real.sq_sqrt (show 0 ≤ l₂ / k by positivity)
  have hb₁ := Real.sq_sqrt (show 0 ≤ l₁ + v₁ by positivity)
  have hb₂ := Real.sq_sqrt (show 0 ≤ l₂ + v₂ by positivity)
  have hv : 0 ≤ v := by linarith
  have hc := Real.sq_sqrt (show 0 ≤ k + v by positivity)
  have ha : Real.sqrt (l₁ / k) ^ 2 + Real.sqrt (l₂ / k) ^ 2 ≤ 1 := by
    rw [ha₁, ha₂, ← add_div]
    exact (div_le_one hk).mpr hlen
  have hb : Real.sqrt (l₁ + v₁) ^ 2 + Real.sqrt (l₂ + v₂) ^ 2 ≤ k + v := by
    nlinarith
  have hab := mul_le_mul_of_nonneg_right ha
    (add_nonneg (sq_nonneg (Real.sqrt (l₁ + v₁))) (sq_nonneg (Real.sqrt (l₂ + v₂))))
  have hcs := sq_nonneg (Real.sqrt (l₁ / k) * Real.sqrt (l₂ + v₂) -
    Real.sqrt (l₂ / k) * Real.sqrt (l₁ + v₁))
  nlinarith [Real.sqrt_nonneg (k + v), Real.sqrt_nonneg (l₁ / k),
    Real.sqrt_nonneg (l₂ / k), Real.sqrt_nonneg (l₁ + v₁), Real.sqrt_nonneg (l₂ + v₂)]

/-- Any bounded negative child loads inherit the volume-weighted public-size bound. -/
theorem eligibleScale_negative_pair_bound {k l₁ l₂ v v₁ v₂ W₁ W₂ K : ℝ}
    (hk : 0 < k) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hlen : l₁ + l₂ ≤ k) (hvol : v₁ + v₂ ≤ v)
    (hK : 0 ≤ K)
    (hW₁ : W₁ ≤ Real.sqrt (l₁ + v₁) * K) (hW₂ : W₂ ≤ Real.sqrt (l₂ + v₂) * K) :
    separatorScale k l₁ ^ 2 * W₁ + separatorScale k l₂ ^ 2 * W₂ ≤
      Real.sqrt (k + v) * K := by
  have h := mul_le_mul_of_nonneg_right
    (eligibleScale_negative_volume hk hl₁ hl₂ hv₁ hv₂ hlen hvol) hK
  calc
    _ ≤ separatorScale k l₁ ^ 2 * (Real.sqrt (l₁ + v₁) * K) +
        separatorScale k l₂ ^ 2 * (Real.sqrt (l₂ + v₂) * K) :=
      add_le_add (mul_le_mul_of_nonneg_left hW₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hW₂ (sq_nonneg _))
    _ ≤ _ := by nlinarith

/-- Reciprocal public-size scaling carries a nonempty positive child from `√(b l)` to `√(b k)`. -/
theorem eligibleScale_positive {k l b : ℝ} (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b) :
    (1 / separatorScale k l ^ 2) * Real.sqrt (b * l) = Real.sqrt (b * k) := by
  rw [Real.sqrt_mul hb, Real.sqrt_mul hb]
  have h := separatorScale_positive hk hl
  calc
    _ = Real.sqrt b * ((1 / separatorScale k l ^ 2) * Real.sqrt l) := by ring
    _ = _ := by rw [h]

/-- Positive squared reset-proportional load scaling at one nonempty eligible child. -/
theorem eligibleScale_positive_weighted {k l b a W K : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b) (hW : W ≤ Real.sqrt (b * l) * K) :
    (a / separatorScale k l) ^ 2 * W ≤ Real.sqrt (b * k) * a ^ 2 * K := by
  have hs := eligibleScale_positive hk hl hb
  calc
    _ ≤ (a / separatorScale k l) ^ 2 * (Real.sqrt (b * l) * K) :=
      mul_le_mul_of_nonneg_left hW (sq_nonneg _)
    _ = a ^ 2 * ((1 / separatorScale k l ^ 2) * Real.sqrt (b * l)) * K := by ring
    _ = _ := by rw [hs]; ring

/-- Public density bounds the entire preparation volume by `5bk`. -/
theorem eligible_density_volume {n b : ℕ} {J : Window} {S : Finset ℕ}
    (hD : EligibleDensity b J S) (hk : 0 < eligibleSize J S) (x : M2Word n) :
    eligibleSize J S + localVolume x J S ≤ 5 * b * eligibleSize J S := by
  have hV := eligibleVolume_le_length (extendWord x) J S
  have hd := hD.2 J ⟨le_rfl, le_rfl⟩ hk
  have hb := Nat.mul_le_mul_right (eligibleSize J S) hD.1
  change localVolume x J S ≤ J.length at hV
  nlinarith

/-- A convenient integral constant converts negative volume scale to the positive `√(bk)` scale. -/
theorem eligible_density_sqrt {n b : ℕ} {J : Window} {S : Finset ℕ}
    (hD : EligibleDensity b J S) (hk : 0 < eligibleSize J S) (x : M2Word n) :
    Real.sqrt ((eligibleSize J S : ℝ) + localVolume x J S) ≤
      3 * Real.sqrt ((b : ℝ) * eligibleSize J S) := by
  have hnat := eligible_density_volume hD hk x
  have h : (eligibleSize J S : ℝ) + localVolume x J S ≤
      5 * (b : ℝ) * eligibleSize J S := by exact_mod_cast hnat
  have he := Real.sq_sqrt (show 0 ≤ (eligibleSize J S : ℝ) + localVolume x J S by positivity)
  have hf := Real.sq_sqrt (show 0 ≤ (b : ℝ) * eligibleSize J S by positivity)
  nlinarith [Real.sqrt_nonneg ((b : ℝ) * eligibleSize J S)]

/-- The improved positive good-event profile is still nonnegative, so terminal labels fit it. -/
theorem eligiblePositiveProfile_good_nonneg (A B : ℝ) (s r : ℕ)
    (hB : 0 ≤ B) (hAB : 2 * B ≤ A) (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ eligiblePositiveProfile A B s r - B / (200 * Real.sqrt ((s : ℝ) + 1)) := by
  have hroot : 1 / Real.sqrt ((s : ℝ) + 1) ≤ 1 / Real.sqrt (r : ℝ) := by
    apply one_div_le_one_div_of_le
    · apply Real.sqrt_pos.mpr
      exact_mod_cast hr
    · apply Real.sqrt_le_sqrt
      have hc : (r : ℝ) ≤ s := by exact_mod_cast hrs
      linarith
  have hA := mul_le_mul_of_nonneg_right hAB (show 0 ≤ 1 / Real.sqrt (r : ℝ) by positivity)
  have hB' := mul_le_mul_of_nonneg_left hroot hB
  have hpos : 0 ≤ B / Real.sqrt ((s : ℝ) + 1) := by positivity
  unfold eligiblePositiveProfile
  have he : B / (200 * Real.sqrt ((s : ℝ) + 1)) =
      (B / Real.sqrt ((s : ℝ) + 1)) / 200 := by ring
  rw [he]
  simp only [mul_one_div] at hA hB'
  rw [mul_div_assoc] at hA
  linarith

end MonoidProduct.M2
