import MonoidProduct.Infix.SeparatorProfile

set_option linter.style.header false

/-!
# Scalar continuation bounds for eligible resets

The positive profile is `A / sqrt r - B / sqrt (s+1)`, where `r` is
eligible-reset count and `s` active-eligible count. Reset-proportional child
coefficients produce a square-weighted continuation. The estimates below
include zero coefficients and prove both nonincrease and a uniform gain on
balanced active-count splits. These are scalar estimates, not an assumption
that the eligible-existence dual or its preparation has been constructed.
-/

namespace MonoidProduct.M2
open scoped BigOperators

/-- Positive-input coefficient for the eligible-reset existence dual. -/
noncomputable def eligiblePositiveProfile (A B : ℝ) (s r : ℕ) : ℝ :=
  A / Real.sqrt (r : ℝ) - B / Real.sqrt ((s : ℝ) + 1)

/-- The elementary `a^(3/2) ≤ (a+a²)/2` inequality also holds at `a=0`. -/
theorem eligible_three_halves_le (a : ℝ) (ha : 0 ≤ a) :
    a * Real.sqrt a ≤ (a + a ^ 2) / 2 := by
  have hs := Real.sq_sqrt ha
  have hg := sq_nonneg (Real.sqrt a - 1)
  have hm := mul_nonneg ha hg
  nlinarith

/-- Two nonnegative proportions have squared sum between one half and one. -/
theorem eligible_square_sum_bounds (a : Fin 2 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    (1 / 2 : ℝ) ≤ ∑ i, (a i) ^ 2 ∧ ∑ i, (a i) ^ 2 ≤ 1 := by
  simp only [Fin.sum_univ_two] at hs ⊢
  have hp := mul_nonneg (ha 0) (ha 1)
  constructor <;> nlinarith [sq_nonneg (a 0 - a 1)]

/-- The exact three-halves inequality used in the positive continuation. -/
theorem eligible_three_halves_sum_le (a : Fin 2 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    (∑ i, a i * Real.sqrt (a i)) ≤ (1 + ∑ i, (a i) ^ 2) / 2 := by
  have h0 := eligible_three_halves_le (a 0) (ha 0)
  have h1 := eligible_three_halves_le (a 1) (ha 1)
  simp only [Fin.sum_univ_two] at hs ⊢
  linarith

/-- Positive eligible counts give positive profiles for `A>B≥0`. -/
theorem eligiblePositiveProfile_pos (A B : ℝ) (s r : ℕ)
    (hB : 0 ≤ B) (hAB : B < A) (hr : 0 < r) (hrs : r ≤ s) :
    0 < eligiblePositiveProfile A B s r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrp := Real.sqrt_pos.2 hr0
  have hsp : 0 < Real.sqrt ((s : ℝ) + 1) := by positivity
  have hroot : Real.sqrt (r : ℝ) ≤ Real.sqrt ((s : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
    linarith
  have hd := div_le_div_of_nonneg_left hB hrp hroot
  have hp : 0 < (A - B) / Real.sqrt (r : ℝ) := div_pos (sub_pos.2 hAB) hrp
  unfold eligiblePositiveProfile
  rw [sub_div] at hp
  linarith

/-- The positive profile is at most its leading inverse-root reset-count term. -/
theorem eligiblePositiveProfile_le (A B : ℝ) (s r : ℕ) (hB : 0 ≤ B) :
    eligiblePositiveProfile A B s r ≤ A / Real.sqrt (r : ℝ) := by
  unfold eligiblePositiveProfile
  exact sub_le_self _ (by positivity)

/-- The square-weighted continuation after normalizing child reset counts. -/
noncomputable def eligiblePositiveContinuation (A B : ℝ) (r : ℕ)
    (a : Fin 2 → ℝ) (s : Fin 2 → ℕ) : ℝ :=
  A / Real.sqrt (r : ℝ) * (∑ i, a i * Real.sqrt (a i)) -
    B * ∑ i, (a i) ^ 2 / Real.sqrt ((s i : ℝ) + 1)

private theorem eligible_reciprocal_mono (s j : ℕ) (hj : j ≤ s) :
    1 / Real.sqrt ((s : ℝ) + 1) ≤ 1 / Real.sqrt ((j : ℝ) + 1) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.add_le_add_right hj 1

private theorem eligible_reciprocal_good (s j : ℕ)
    (hs : 128 ≤ s) (hj : 10 * j ≤ 9 * s) :
    (101 / 100 : ℝ) / Real.sqrt ((s : ℝ) + 1) ≤
      1 / Real.sqrt ((j : ℝ) + 1) := by
  have h := MonoidProduct.Infix.separatorProfile_gap 0 1 (by norm_num) s j hs hj
  unfold MonoidProduct.Infix.separatorProfile at h
  have he : 1 / (100 * Real.sqrt ((s : ℝ) + 1)) =
      (1 / 100 : ℝ) / Real.sqrt ((s : ℝ) + 1) := by ring
  rw [he] at h
  rw [show (101 / 100 : ℝ) / Real.sqrt ((s : ℝ) + 1) =
    1 / Real.sqrt ((s : ℝ) + 1) + (1 / 100 : ℝ) / Real.sqrt ((s : ℝ) + 1) by ring]
  linarith

private theorem eligible_parent_reciprocal (s r : ℕ) (hr : 0 < r) (hrs : r ≤ s) :
    1 / Real.sqrt ((s : ℝ) + 1) ≤ 1 / Real.sqrt (r : ℝ) := by
  apply one_div_le_one_div_of_le
  · apply Real.sqrt_pos.2
    exact_mod_cast hr
  · apply Real.sqrt_le_sqrt
    have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
    linarith

/-- A general lower bound on each child's reciprocal active-count root gives
a lower bound on their square-weighted sum. -/
theorem eligible_weighted_reciprocal_lower (a : Fin 2 → ℝ) (s : Fin 2 → ℕ)
    (u : ℝ) (hu : ∀ i, u ≤ 1 / Real.sqrt ((s i : ℝ) + 1)) :
    u * (∑ i, (a i) ^ 2) ≤ ∑ i, (a i) ^ 2 / Real.sqrt ((s i : ℝ) + 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (hu i) (sq_nonneg (a i))
  simpa only [mul_one_div, mul_comm] using h

/-- Every split with nonincreasing active counts is nonincreasing for the
positive profile when `A ≥ 2B ≥ 0`. -/
theorem eligiblePositiveContinuation_le (A B : ℝ) (s r : ℕ)
    (a : Fin 2 → ℝ) (sj : Fin 2 → ℕ)
    (hB : 0 ≤ B) (hAB : 2 * B ≤ A) (hr : 0 < r) (hrs : r ≤ s)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hchild : ∀ i, sj i ≤ s) :
    eligiblePositiveContinuation A B r a sj ≤ eligiblePositiveProfile A B s r := by
  let p := ∑ i, a i * Real.sqrt (a i)
  let q := ∑ i, (a i) ^ 2
  let u := 1 / Real.sqrt ((s : ℝ) + 1)
  let t := 1 / Real.sqrt (r : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hut : u ≤ t := eligible_parent_reciprocal s r hr hrs
  have hp : p ≤ (1 + q) / 2 := eligible_three_halves_sum_le a ha hsum
  have hq : q ≤ 1 := (eligible_square_sum_bounds a ha hsum).2
  have hw := eligible_weighted_reciprocal_lower a sj u
    (fun i => eligible_reciprocal_mono s (sj i) (hchild i))
  have hAt : 0 ≤ A * t := mul_nonneg (by linarith) ht
  have hlead := mul_le_mul_of_nonneg_left hp hAt
  have hsub := mul_le_mul_of_nonneg_left hw hB
  have hpay : 0 ≤ A * t / 2 - B * u := by
    have h1 := mul_le_mul_of_nonneg_right hAB ht
    have h2 := mul_le_mul_of_nonneg_left hut hB
    linarith
  have hgain := mul_nonneg (sub_nonneg.2 hq) hpay
  have hfinal : A * t * p - B * (∑ i, (a i) ^ 2 / Real.sqrt ((sj i : ℝ) + 1)) ≤
      A * t - B * u := by nlinarith
  simpa only [eligiblePositiveContinuation, eligiblePositiveProfile, p, t, u, mul_one_div]
    using hfinal

/-- An active-count-balanced split saves `B/(200 sqrt(s+1))`, even if all
eligible resets lie in one child. Zero child proportions are included. -/
theorem eligiblePositiveContinuation_good (A B : ℝ) (s r : ℕ)
    (a : Fin 2 → ℝ) (sj : Fin 2 → ℕ)
    (hB : 0 ≤ B) (hAB : 2 * B ≤ A) (hr : 0 < r) (hrs : r ≤ s)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
    (hs : 128 ≤ s) (hchild : ∀ i, 10 * sj i ≤ 9 * s) :
    eligiblePositiveContinuation A B r a sj ≤
      eligiblePositiveProfile A B s r - B / (200 * Real.sqrt ((s : ℝ) + 1)) := by
  let p := ∑ i, a i * Real.sqrt (a i)
  let q := ∑ i, (a i) ^ 2
  let u := 1 / Real.sqrt ((s : ℝ) + 1)
  let t := 1 / Real.sqrt (r : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hut : u ≤ t := eligible_parent_reciprocal s r hr hrs
  have hp : p ≤ (1 + q) / 2 := eligible_three_halves_sum_le a ha hsum
  have hql : (1 / 2 : ℝ) ≤ q := (eligible_square_sum_bounds a ha hsum).1
  have hq : q ≤ 1 := (eligible_square_sum_bounds a ha hsum).2
  have hw := eligible_weighted_reciprocal_lower a sj ((101 / 100 : ℝ) * u)
    (fun i => by simpa only [u, mul_one_div] using eligible_reciprocal_good s (sj i) hs (hchild i))
  have hAt : 0 ≤ A * t := mul_nonneg (by linarith) ht
  have hlead := mul_le_mul_of_nonneg_left hp hAt
  have hsub := mul_le_mul_of_nonneg_left hw hB
  have hpay : 0 ≤ A * t / 2 - B * u := by
    have h1 := mul_le_mul_of_nonneg_right hAB ht
    have h2 := mul_le_mul_of_nonneg_left hut hB
    linarith
  have hgain := mul_nonneg (sub_nonneg.2 hq) hpay
  have hqgain := mul_nonneg (sub_nonneg.2 hql) (mul_nonneg hB hu)
  have he : B / (200 * Real.sqrt ((s : ℝ) + 1)) = B * u / 200 := by dsimp [u]; ring
  rw [he]
  have hfinal : A * t * p - B * (∑ i, (a i) ^ 2 / Real.sqrt ((sj i : ℝ) + 1)) ≤
      A * t - B * u - B * u / 200 := by nlinarith
  simpa only [eligiblePositiveContinuation, eligiblePositiveProfile, p, t, u, mul_one_div]
    using hfinal

/-- Reset-count proportions are nonnegative and sum to one, even if a child
has no eligible reset and hence receives zero coefficient. -/
theorem eligible_reset_proportions (r : ℕ) (ri : Fin 2 → ℕ)
    (hr : 0 < r) (hsum : ∑ i, ri i = r) :
    (∀ i, 0 ≤ (ri i : ℝ) / r) ∧ (∑ i, (ri i : ℝ) / r) = 1 := by
  constructor
  · intro i
    positivity
  · rw [← Finset.sum_div]
    have he : (∑ i, (ri i : ℝ)) = (r : ℝ) := by exact_mod_cast hsum
    rw [he]
    apply div_self
    exact_mod_cast hr.ne'

private theorem eligible_child_root_identity (r k : ℕ) (hr : 0 < r) :
    ((k : ℝ) / r) ^ 2 / Real.sqrt (k : ℝ) =
      ((k : ℝ) / r) * Real.sqrt ((k : ℝ) / r) / Real.sqrt (r : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hrs := (Real.sqrt_pos.2 hr0).ne'
    have hks := (Real.sqrt_pos.2 hk0).ne'
    have her := Real.sq_sqrt hr0.le
    have hek := Real.sq_sqrt hk0.le
    rw [Real.sqrt_div hk0.le]
    field_simp
    nlinarith

/-- Squaring reset-proportional child coefficients gives exactly the normalized
positive continuation formula; the formula includes children with zero resets. -/
theorem eligiblePositiveContinuation_eq_children (A B : ℝ) (r : ℕ)
    (ri sj : Fin 2 → ℕ) (hr : 0 < r) :
    (∑ i, ((ri i : ℝ) / r) ^ 2 * eligiblePositiveProfile A B (sj i) (ri i)) =
      eligiblePositiveContinuation A B r (fun i => (ri i : ℝ) / r) sj := by
  unfold eligiblePositiveContinuation eligiblePositiveProfile
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := eligible_child_root_identity r (ri i) hr
  calc
    _ = A * (((ri i : ℝ) / r) ^ 2 / Real.sqrt (ri i : ℝ)) -
        B * (((ri i : ℝ) / r) ^ 2 / Real.sqrt ((sj i : ℝ) + 1)) := by ring
    _ = _ := by rw [hi]; ring

/-- A zero-reset child's squared weight is zero, so it may be omitted from
positive continuation without changing the exact value. -/
theorem eligible_zero_child (A B : ℝ) (s r : ℕ) :
    ((0 : ℝ) / r) ^ 2 * eligiblePositiveProfile A B s 0 = 0 := by simp

/-- The positive profile covers a terminal preparation cost under `A ≥ B+C`. -/
theorem eligiblePositiveProfile_terminal (A B C : ℝ) (s r : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : B + C ≤ A)
    (hr : 0 < r) (hrs : r ≤ s) :
    C / Real.sqrt ((s : ℝ) + 1) ≤ eligiblePositiveProfile A B s r := by
  have hroot := eligible_parent_reciprocal s r hr hrs
  have hpos : 0 ≤ 1 / Real.sqrt (r : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hroot (add_nonneg hB hC)
  have h2 := mul_le_mul_of_nonneg_right hA hpos
  unfold eligiblePositiveProfile
  simp only [mul_one_div, add_div] at h1 h2
  linarith

/-- Averaging a good split of fixed positive mass pays the normalized positive
preparation cost when `g B ≥ 200 C`. -/
theorem eligiblePositiveProfile_close (A B C g : ℝ) (s r : ℕ)
    (hpay : 200 * C ≤ g * B) :
    C / Real.sqrt ((s : ℝ) + 1) +
      ((1 - g) * eligiblePositiveProfile A B s r +
        g * (eligiblePositiveProfile A B s r - B / (200 * Real.sqrt ((s : ℝ) + 1)))) ≤
      eligiblePositiveProfile A B s r := by
  have hp := mul_le_mul_of_nonneg_right hpay
    (show 0 ≤ 1 / Real.sqrt ((s : ℝ) + 1) by positivity)
  have he : B / (200 * Real.sqrt ((s : ℝ) + 1)) =
      (B / Real.sqrt ((s : ℝ) + 1)) / 200 := by ring
  rw [he]
  simp only [mul_one_div] at hp
  ring_nf at hp ⊢
  nlinarith

/-- A single explicit choice satisfies positivity, terminal payment, and the
positive good-split payment inequality for every nonnegative preparation cost. -/
theorem eligiblePositiveProfile_constants (C g : ℝ) (hC : 0 ≤ C) (hg : 0 < g) :
    let B := 200 * C / g + 1
    let A := 2 * B + C + 1
    0 < B ∧ B < A ∧ 2 * B ≤ A ∧ B + C ≤ A ∧ 200 * C ≤ g * B := by
  have hfrac : 0 ≤ 200 * C / g := by positivity
  have he : g * (200 * C / g) = 200 * C := by field_simp
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

end MonoidProduct.M2
