import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Physical-length scaling for separator children

The negative-side factor is `(l/L)^(1/4)`, represented by two square roots;
the positive-side factor is its reciprocal. The factors depend only on physical
lengths, never on the input-dependent counts. Squared vector loads consequently
scale by the squares of these factors.
-/
namespace MonoidProduct.Infix

/-- The quarter-power scale of a child of physical length `l` inside length `L`. -/
noncomputable def separatorScale (L l : ℝ) : ℝ := Real.sqrt (Real.sqrt (l / L))

/-- Nonempty child and parent lengths make reciprocal scaling well-defined. -/
theorem separatorScale_pos {L l : ℝ} (hL : 0 < L) (hl : 0 < l) :
    0 < separatorScale L l :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hl hL))

/-- Squaring the quarter-power scale yields the square root of the length ratio. -/
theorem separatorScale_sq (L l : ℝ) :
    separatorScale L l ^ 2 = Real.sqrt (l / L) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

/-- Opposite-side factors cancel exactly on a nonempty chosen child. -/
theorem separatorScale_cancel {L l : ℝ} (hL : 0 < L) (hl : 0 < l) :
    separatorScale L l * (1 / separatorScale L l) = 1 := by
  exact mul_one_div_cancel (ne_of_gt (separatorScale_pos hL hl))

/-- The negative squared-load scale converts `√l` to `l/√L`. This also covers
an empty child, whose contribution vanishes. -/
theorem separatorScale_negative {L l : ℝ} (hL : 0 < L) (hl : 0 ≤ l) :
    separatorScale L l ^ 2 * Real.sqrt l = l / Real.sqrt L := by
  rw [separatorScale_sq, Real.sqrt_div hl]
  have hs := Real.sq_sqrt hl
  have hpos := Real.sqrt_pos.2 hL
  field_simp
  nlinarith

/-- The positive squared-load scale converts `√l` to `√L`; the child must be
nonempty, as it is the chosen positive child in the separator construction. -/
theorem separatorScale_positive {L l : ℝ} (hL : 0 < L) (hl : 0 < l) :
    (1 / separatorScale L l ^ 2) * Real.sqrt l = Real.sqrt L := by
  rw [separatorScale_sq, Real.sqrt_div (le_of_lt hl)]
  have hsL : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hL)
  have hsl : Real.sqrt l ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hl)
  field_simp

/-- A child's negative load after scaling is its length-weighted profile. -/
theorem separatorScale_negative_profile {L l : ℝ} (hL : 0 < L) (hl : 0 ≤ l)
    (K : ℝ) :
    separatorScale L l ^ 2 * (Real.sqrt l * K) = (l / Real.sqrt L) * K := by
  rw [← mul_assoc, separatorScale_negative hL hl]

/-- The chosen positive child's scaled load is exactly `√L` times its profile. -/
theorem separatorScale_positive_profile {L l : ℝ} (hL : 0 < L) (hl : 0 < l)
    (K : ℝ) :
    (1 / separatorScale L l ^ 2) * (Real.sqrt l * K) = Real.sqrt L * K := by
  rw [← mul_assoc, separatorScale_positive hL hl]

/-- Two negative children cost at most `√L` times their maximum profile when
physical lengths sum to at most `L` and both profiles are nonnegative. Empty
children are permitted and automatically contribute zero. -/
theorem separatorScale_negative_pair {L l₁ l₂ K₁ K₂ : ℝ}
    (hL : 0 < L) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlen : l₁ + l₂ ≤ L)
    (hK₁ : 0 ≤ K₁) (_hK₂ : 0 ≤ K₂) :
    separatorScale L l₁ ^ 2 * (Real.sqrt l₁ * K₁) +
      separatorScale L l₂ ^ 2 * (Real.sqrt l₂ * K₂) ≤
        Real.sqrt L * max K₁ K₂ := by
  rw [separatorScale_negative_profile hL hl₁, separatorScale_negative_profile hL hl₂]
  have hm : 0 ≤ max K₁ K₂ := le_trans hK₁ (le_max_left _ _)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left K₁ K₂) hl₁
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right K₁ K₂) hl₂
  have hsum := mul_le_mul_of_nonneg_right hlen hm
  have hs := Real.sq_sqrt (le_of_lt hL)
  have hspos := Real.sqrt_pos.2 hL
  calc
    _ = (l₁ * K₁ + l₂ * K₂) / Real.sqrt L := by ring
    _ ≤ (L * max K₁ K₂) / Real.sqrt L :=
      div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hspos)
    _ = Real.sqrt L * max K₁ K₂ := by
      apply (div_eq_iff (ne_of_gt hspos)).2
      nlinarith [congrArg (fun x => x * max K₁ K₂) hs]

/-- Any load below a child's profile remains below the parent's positive bound
under reciprocal squared scaling. -/
theorem separatorScale_positive_bound {L l W K : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hW : W ≤ Real.sqrt l * K) :
    (1 / separatorScale L l ^ 2) * W ≤ Real.sqrt L * K := by
  calc
    _ ≤ (1 / separatorScale L l ^ 2) * (Real.sqrt l * K) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := separatorScale_positive_profile hL hl K

/-- Squaring the reciprocal factor gives exactly the reciprocal squared-load
factor used in the positive-side formulas. -/
theorem separatorScale_reciprocal_sq (L l : ℝ) :
    (1 / separatorScale L l) ^ 2 = 1 / separatorScale L l ^ 2 := by
  ring

/-- A child no longer than its parent has scale at most one. -/
theorem separatorScale_le_one {L l : ℝ} (hL : 0 < L) (hlen : l ≤ L) :
    separatorScale L l ≤ 1 := by
  unfold separatorScale
  apply Real.sqrt_le_one.2
  apply Real.sqrt_le_one.2
  exact (div_le_one hL).2 hlen

/-- Bounds on actual child loads can be substituted before the negative
physical-length aggregation. -/
theorem separatorScale_negative_pair_bound {L l₁ l₂ W₁ W₂ K₁ K₂ : ℝ}
    (hL : 0 < L) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlen : l₁ + l₂ ≤ L)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hW₁ : W₁ ≤ Real.sqrt l₁ * K₁) (hW₂ : W₂ ≤ Real.sqrt l₂ * K₂) :
    separatorScale L l₁ ^ 2 * W₁ + separatorScale L l₂ ^ 2 * W₂ ≤
      Real.sqrt L * max K₁ K₂ := by
  calc
    _ ≤ separatorScale L l₁ ^ 2 * (Real.sqrt l₁ * K₁) +
        separatorScale L l₂ ^ 2 * (Real.sqrt l₂ * K₂) :=
      add_le_add (mul_le_mul_of_nonneg_left hW₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hW₂ (sq_nonneg _))
    _ ≤ _ := separatorScale_negative_pair hL hl₁ hl₂ hlen hK₁ hK₂

end MonoidProduct.Infix
