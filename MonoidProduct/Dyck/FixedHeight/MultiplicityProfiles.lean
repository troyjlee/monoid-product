import MonoidProduct.Dyck.FixedHeight.PowerProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Arbitrary-exponent positive multiplicity profiles

The estimates apply to one exact OR continuation with public reciprocal scales
and positive-input coefficients summing to one. They prove the scalar saving,
not existence of the sampler or of the recursive child witnesses.
-/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- The unshifted inverse power for a positive target count. -/
noncomputable def multiplicityEnvelope (ε : ℝ) (r : ℕ) : ℝ := (r : ℝ) ^ (-ε)

/-- Positive counts have a strictly positive multiplicity envelope. -/
theorem multiplicityEnvelope_pos (ε : ℝ) {r : ℕ} (hr : 0 < r) :
    0 < multiplicityEnvelope ε r := by
  unfold multiplicityEnvelope
  exact Real.rpow_pos_of_pos (by exact_mod_cast hr) _

/-- Since target starts form a subset of source starts, the positive envelope
is at least the shifted source envelope. -/
theorem countEnvelope_le_multiplicityEnvelope {ε : ℝ} (hε : 0 ≤ ε)
    {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    countEnvelope ε s ≤ multiplicityEnvelope ε r := by
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hr) _ (by linarith)
  have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
  linarith

/-- The asymmetric positive profile is decreasing in the target multiplicity
and increasing in source count. -/
noncomputable def multiplicityProfile (ε A B : ℝ) (s r : ℕ) : ℝ :=
  A * multiplicityEnvelope ε r - B * countEnvelope ε s

/-- Nonnegative coefficients and `A≥B` keep positive profiles nonnegative. -/
theorem multiplicityProfile_nonneg {ε A B : ℝ} (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hAB : B ≤ A) {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ multiplicityProfile ε A B s r := by
  have hv := (multiplicityEnvelope_pos ε hr).le
  have he := countEnvelope_le_multiplicityEnvelope hε hr hrs
  have hm := mul_le_mul_of_nonneg_left he hB
  have hA := mul_le_mul_of_nonneg_right hAB hv
  unfold multiplicityProfile
  linarith

/-- The positive profile is no larger than its unshifted multiplicity term. -/
theorem multiplicityProfile_le {ε A B : ℝ} (hB : 0 ≤ B) (s r : ℕ) :
    multiplicityProfile ε A B s r ≤ A * multiplicityEnvelope ε r := by
  unfold multiplicityProfile
  exact sub_le_self _ (mul_nonneg hB (countEnvelope_pos ε s).le)

/-- Normalized nonnegative continuation coefficients have squared sum at most one. -/
theorem normalized_square_sum_le_one {ι : Type} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    (∑ i, a i ^ 2) ≤ 1 := by
  classical
  have hai (i : ι) : a i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  calc
    (∑ i, a i ^ 2) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => by
      nlinarith [ha i, hai i]
    _ = 1 := hs

/-- Any uniform improvement `c` in the children source envelopes gives an
explicit positive-profile saving. The proof includes zero child coefficients. -/
theorem multiplicityContinuation_saving {ι : Type} [Fintype ι]
    {ε A B c : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hB : 0 ≤ B) (hc : 1 ≤ c) (hA : c * B ≤ A * (1 - ε))
    {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (childCount : ι → ℕ)
    (hchild : ∀ i, c * countEnvelope ε s ≤ countEnvelope ε (childCount i)) :
    A * multiplicityEnvelope ε r * (∑ i, a i ^ (2 - ε)) -
        B * (∑ i, a i ^ 2 * countEnvelope ε (childCount i)) ≤
      multiplicityProfile ε A B s r - B * (c - 1) * countEnvelope ε s := by
  have hAnonneg : 0 ≤ A := by
    have : 0 ≤ c * B := mul_nonneg (by linarith) hB
    nlinarith
  have hu := (countEnvelope_pos ε s).le
  have hv := (multiplicityEnvelope_pos ε hr).le
  have huv := countEnvelope_le_multiplicityEnvelope hε.le hr hrs
  have hp := normalized_square_sum_le_one a ha hs
  have hq := weighted_power_sum_le hε hε1 a ha hs
  have hq1 : (∑ i, a i ^ (2 - ε)) ≤ 1 := by nlinarith
  have hchildSum : c * countEnvelope ε s * (∑ i, a i ^ 2) ≤
      ∑ i, a i ^ 2 * countEnvelope ε (childCount i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_left (hchild i) (sq_nonneg (a i))]
  have hbudget : c * B * countEnvelope ε s ≤
      A * (1 - ε) * multiplicityEnvelope ε r := by
    exact (mul_le_mul_of_nonneg_right hA hu).trans
      (mul_le_mul_of_nonneg_left huv (mul_nonneg hAnonneg (by linarith)))
  have hprogress := mul_le_mul_of_nonneg_right hbudget
    (show 0 ≤ 1 - ∑ i, a i ^ 2 by linarith)
  have hqweighted := mul_le_mul_of_nonneg_left hq (mul_nonneg hAnonneg hv)
  have hchildWeighted := mul_le_mul_of_nonneg_left hchildSum hB
  unfold multiplicityProfile
  nlinarith

/-- Ordinary valid splits need no balancing: nonincreasing source counts make
the positive continuation profile nonincreasing. -/
theorem multiplicityContinuation_le {ι : Type} [Fintype ι]
    {ε A B : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hB : 0 ≤ B)
    (hA : B ≤ A * (1 - ε)) {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (childCount : ι → ℕ) (hchild : ∀ i, childCount i ≤ s) :
    A * multiplicityEnvelope ε r * (∑ i, a i ^ (2 - ε)) -
        B * (∑ i, a i ^ 2 * countEnvelope ε (childCount i)) ≤
      multiplicityProfile ε A B s r := by
  simpa using multiplicityContinuation_saving hε hε1 hB (le_refl (1 : ℝ))
    (by simpa using hA) hr hrs a ha hs childCount
    (fun i => by simpa using countEnvelope_antitone hε.le (hchild i))

/-- Strict count progress below a fixed cutoff and central progress above it
supply a uniform source-envelope improvement for every child. -/
theorem countEnvelope_child_improvement {ε : ℝ} (hε : 0 ≤ ε)
    (M s j : ℕ) (hM : 4 ≤ M) (hj : j < s)
    (hlarge : M ≤ s → 4 * j ≤ 3 * s) :
    (1 + countEnvelopeGain ε M) * countEnvelope ε s ≤ countEnvelope ε j := by
  have h := countProfile_gap hε 0 1 (by norm_num) M s j hM hj hlarge
  unfold countProfile at h
  nlinarith

/-- Good splits save a fixed positive fraction of the source envelope,
including one-child END labels and zero target coefficients. -/
theorem multiplicityContinuation_good {ι : Type} [Fintype ι]
    {ε A B : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hB : 0 ≤ B)
    (M : ℕ) (hM : 4 ≤ M)
    (hA : (1 + countEnvelopeGain ε M) * B ≤ A * (1 - ε))
    {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (childCount : ι → ℕ) (hchild : ∀ i, childCount i < s)
    (hlarge : M ≤ s → ∀ i, 4 * childCount i ≤ 3 * s) :
    A * multiplicityEnvelope ε r * (∑ i, a i ^ (2 - ε)) -
        B * (∑ i, a i ^ 2 * countEnvelope ε (childCount i)) ≤
      multiplicityProfile ε A B s r - B * countEnvelopeGain ε M * countEnvelope ε s := by
  have hg := countEnvelopeGain_pos hε M (by omega)
  simpa using multiplicityContinuation_saving hε hε1 hB (by linarith) hA
    hr hrs a ha hs childCount
    (fun i => countEnvelope_child_improvement hε.le M s (childCount i) hM
      (hchild i) (fun h => hlarge h i))

/-- A terminal positive label has enough potential to pay a fixed multiple of
the source envelope when the leading coefficient covers that multiple. -/
theorem multiplicityProfile_terminal {ε A B C : ℝ} (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : B + C ≤ A)
    {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    C * countEnvelope ε s ≤ multiplicityProfile ε A B s r := by
  have huv := countEnvelope_le_multiplicityEnvelope hε hr hrs
  have hv := (multiplicityEnvelope_pos ε hr).le
  have h1 := mul_le_mul_of_nonneg_left huv (add_nonneg hB hC)
  have h2 := mul_le_mul_of_nonneg_right hA hv
  unfold multiplicityProfile
  nlinarith

/-- A zero-safe exact identity for the multiplicity coefficient of one child.
The child count is allowed to vanish; only the parent target count is positive. -/
theorem multiplicity_weight_identity {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {r : ℕ} (hr : 0 < r) (j : ℕ) :
    ((j : ℝ) / r) ^ 2 * multiplicityEnvelope ε j =
      ((j : ℝ) / r) ^ (2 - ε) * multiplicityEnvelope ε r := by
  by_cases hj : j = 0
  · subst j
    simp [Real.zero_rpow (by linarith : 2 - ε ≠ 0)]
  have hjr : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero hj)
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : 0 < (j : ℝ) / r := div_pos hjr hrr
  have hjval : (j : ℝ) = ((j : ℝ) / r) * r := by
    field_simp
  have he : ((j : ℝ) / r) ^ 2 * ((j : ℝ) / r) ^ (-ε) =
      ((j : ℝ) / r) ^ (2 - ε) := by
    rw [← Real.rpow_natCast ((j : ℝ) / r) 2, ← Real.rpow_add ha]
    congr 1
  unfold multiplicityEnvelope
  calc
    _ = ((j : ℝ) / r) ^ 2 * ((((j : ℝ) / r) * r) ^ (-ε)) := by
      congr 1
      exact congrArg (fun z : ℝ => z ^ (-ε)) hjval
    _ = _ := by
      rw [Real.mul_rpow ha.le hrr.le, ← mul_assoc, he]

/-- The actual squared positive child coefficients yield exactly the
continuation expression used by the arbitrary-exponent saving theorem. -/
theorem multiplicityProfile_weighted_sum {ι : Type} [Fintype ι]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (A B : ℝ)
    {r : ℕ} (hr : 0 < r) (sourceCount targetCount : ι → ℕ) :
    (∑ i, ((targetCount i : ℝ) / r) ^ 2 *
      multiplicityProfile ε A B (sourceCount i) (targetCount i)) =
      A * multiplicityEnvelope ε r *
        (∑ i, ((targetCount i : ℝ) / r) ^ (2 - ε)) -
      B * (∑ i, ((targetCount i : ℝ) / r) ^ 2 * countEnvelope ε (sourceCount i)) := by
  simp only [multiplicityProfile, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have h := multiplicity_weight_identity hε hε1 hr (targetCount i)
    nlinarith [congrArg (fun z : ℝ => A * z) h]
  · apply Finset.sum_congr rfl
    intro i _
    ring

end MonoidProduct.FixedHeight
