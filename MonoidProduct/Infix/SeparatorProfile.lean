import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Scalar potential for the square-root separator recurrence

This module formalizes the arithmetic in the proof of the clean-infix square-root
bound (constant.tex, proof of Theorem `infix-sqrt`). It does not assume or construct
separator vectors. The recurrence hypotheses are explicit in the closing lemmas.
-/
namespace MonoidProduct.Infix

/-- The count-dependent coefficient of the square-root physical-length bound. -/
noncomputable def separatorProfile (A B : ℝ) (m : ℕ) : ℝ :=
  A - B / Real.sqrt ((m : ℝ) + 1)

private lemma sqrt_count_pos (m : ℕ) : 0 < Real.sqrt ((m : ℝ) + 1) :=
  Real.sqrt_pos.2 (by positivity)

private lemma sqrt_count_one_le (m : ℕ) : 1 ≤ Real.sqrt ((m : ℝ) + 1) := by
  exact Real.one_le_sqrt.2 (by have := Nat.cast_nonneg (α := ℝ) m; linarith)

/-- The profile is bounded above by its asymptotic coefficient when `B ≥ 0`. -/
theorem separatorProfile_le (A B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    separatorProfile A B m ≤ A := by
  unfold separatorProfile
  exact sub_le_self _ (div_nonneg hB (le_of_lt (sqrt_count_pos m)))

/-- The profile is at least `A-B`, uniformly in the count. -/
theorem separatorProfile_lower (A B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    A - B ≤ separatorProfile A B m := by
  have h : B / Real.sqrt ((m : ℝ) + 1) ≤ B :=
    (div_le_iff₀ (sqrt_count_pos m)).2 (by nlinarith [sqrt_count_one_le m])
  unfold separatorProfile
  linarith

/-- Strict positivity holds for `A>B≥0`. -/
theorem separatorProfile_pos (A B : ℝ) (hB : 0 ≤ B) (hAB : B < A) (m : ℕ) :
    0 < separatorProfile A B m :=
  lt_of_lt_of_le (sub_pos.2 hAB) (separatorProfile_lower A B hB m)

/-- Counts can only increase the profile when `B≥0`. -/
theorem separatorProfile_mono (A B : ℝ) (hB : 0 ≤ B) :
    Monotone (separatorProfile A B) := by
  intro m n hmn
  have hs : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hd := div_le_div_of_nonneg_left hB (sqrt_count_pos m) hs
  unfold separatorProfile
  linarith

/-- With contraction `9/10`, a count at least `128` loses at least one percent
of `B/√(m+1)`. The integer inequality also covers every smaller good child. -/
theorem separatorProfile_gap (A B : ℝ) (hB : 0 ≤ B) (m j : ℕ)
    (hm : 128 ≤ m) (hj : 10 * j ≤ 9 * m) :
    B / (100 * Real.sqrt ((m : ℝ) + 1)) ≤
      separatorProfile A B m - separatorProfile A B j := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (10 : ℝ) * j ≤ 9 * m := by exact_mod_cast hj
  have sm := sqrt_count_pos m
  have sj := sqrt_count_pos j
  have em := Real.sq_sqrt (show 0 ≤ (m : ℝ) + 1 by positivity)
  have ej := Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity)
  have hs : 101 * Real.sqrt ((j : ℝ) + 1) ≤
      100 * Real.sqrt ((m : ℝ) + 1) := by
    nlinarith
  unfold separatorProfile
  field_simp
  nlinarith [mul_nonneg hB (sub_nonneg.2 hs)]

/-- The floor of `9m/10`, represented by natural division, obeys contraction. -/
theorem separator_contract (m : ℕ) : 10 * (9 * m / 10) ≤ 9 * m := by
  simpa [Nat.mul_comm] using Nat.div_mul_le_self (9 * m) 10

/-- The one-percent gap for the specific contracted count `⌊9m/10⌋`. -/
theorem separatorProfile_gap_floor (A B : ℝ) (hB : 0 ≤ B) (m : ℕ)
    (hm : 128 ≤ m) :
    B / (100 * Real.sqrt ((m : ℝ) + 1)) ≤
      separatorProfile A B m - separatorProfile A B (9 * m / 10) :=
  separatorProfile_gap A B hB m _ hm (separator_contract m)

/-- The preparation cost is paid by the expected profile decrease, provided
`g B ≥ 100 C₀`. This is the normalized (physical length removed) recurrence. -/
theorem separatorProfile_close (A B C₀ g : ℝ) (hB : 0 ≤ B)
    (hg : 0 ≤ g) (hpay : 100 * C₀ ≤ g * B) (m j : ℕ)
    (hm : 128 ≤ m) (hj : 10 * j ≤ 9 * m) :
    C₀ / Real.sqrt ((m : ℝ) + 1) +
        ((1 - g) * separatorProfile A B m + g * separatorProfile A B j) ≤
      separatorProfile A B m := by
  have hgap := mul_le_mul_of_nonneg_left (separatorProfile_gap A B hB m j hm hj) hg
  have hp : C₀ / Real.sqrt ((m : ℝ) + 1) ≤
      g * (B / (100 * Real.sqrt ((m : ℝ) + 1))) := by
    apply (div_le_iff₀ (sqrt_count_pos m)).2
    field_simp
    nlinarith
  linarith

/-- The base case has no continuation. `A ≥ B+C₀` covers all counts, hence in
particular the counts below the cutoff `128`. -/
theorem separatorProfile_base (A B C₀ : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (hA : B + C₀ ≤ A) (m : ℕ) :
    C₀ / Real.sqrt ((m : ℝ) + 1) ≤ separatorProfile A B m := by
  have hc : C₀ / Real.sqrt ((m : ℝ) + 1) ≤ C₀ :=
    (div_le_iff₀ (sqrt_count_pos m)).2 (by nlinarith [sqrt_count_one_le m])
  have hl := separatorProfile_lower A B hB m
  linarith

/-- The full physical-length recurrence closes at `√L K(m)`. No restriction
on `L` is needed: a natural physical length is automatically nonnegative. -/
theorem separatorProfile_close_length (A B C₀ g W : ℝ) (L m j : ℕ)
    (hB : 0 ≤ B) (hg : 0 ≤ g) (hpay : 100 * C₀ ≤ g * B)
    (hm : 128 ≤ m) (hj : 10 * j ≤ 9 * m)
    (hW : W ≤ C₀ * Real.sqrt ((L : ℝ) / ((m : ℝ) + 1)) +
      Real.sqrt (L : ℝ) * ((1 - g) * separatorProfile A B m +
        g * separatorProfile A B j)) :
    W ≤ Real.sqrt (L : ℝ) * separatorProfile A B m := by
  have hc := mul_le_mul_of_nonneg_left
    (separatorProfile_close A B C₀ g hB hg hpay m j hm hj)
    (Real.sqrt_nonneg (L : ℝ))
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ L)] at hW
  exact hW.trans (by
    simpa only [div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm] using hc)

/-- The base-case physical-length cost is covered by the same profile. -/
theorem separatorProfile_base_length (A B C₀ W : ℝ) (L m : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C₀) (hA : B + C₀ ≤ A)
    (hW : W ≤ C₀ * Real.sqrt ((L : ℝ) / ((m : ℝ) + 1))) :
    W ≤ Real.sqrt (L : ℝ) * separatorProfile A B m := by
  have hc := mul_le_mul_of_nonneg_left
    (separatorProfile_base A B C₀ hB hC hA m) (Real.sqrt_nonneg (L : ℝ))
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ L)] at hW
  exact hW.trans (by
    simpa only [div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm] using hc)

/-- Any load satisfying the profile bound has the uniform square-root bound. -/
theorem separatorProfile_uniform (A B W : ℝ) (L m : ℕ) (hB : 0 ≤ B)
    (hW : W ≤ Real.sqrt (L : ℝ) * separatorProfile A B m) :
    W ≤ A * Real.sqrt (L : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (separatorProfile_le A B hB m)
    (Real.sqrt_nonneg (L : ℝ))
  nlinarith

/-- Explicit coefficients exist for every nonnegative preparation constant and
positive progress probability: `B=100 C₀/g+1` and `A=B+C₀+1` suffice. -/
theorem separatorProfile_constants (C₀ g : ℝ) (hC : 0 ≤ C₀) (hg : 0 < g) :
    let B := 100 * C₀ / g + 1
    let A := B + C₀ + 1
    0 < B ∧ B < A ∧ B + C₀ ≤ A ∧ 100 * C₀ ≤ g * B := by
  dsimp
  have hd : 0 ≤ 100 * C₀ / g := by positivity
  have he : g * (100 * C₀ / g) = 100 * C₀ := by field_simp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

/-- A family of loads with the terminal bound below `128` and the separator
recurrence above `128` obeys a uniform square-root bound. The only hypotheses
about loads are the two displayed scalar inequalities, not a separator oracle. -/
theorem separatorProfile_bound_of_recurrence (W : ℕ → ℕ → ℝ)
    (A B C₀ g : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hA : B + C₀ ≤ A) (hpay : 100 * C₀ ≤ g * B)
    (hbase : ∀ L m, m < 128 →
      W L m ≤ C₀ * Real.sqrt ((L : ℝ) / ((m : ℝ) + 1)))
    (hstep : ∀ L m, 128 ≤ m →
      W L m ≤ C₀ * Real.sqrt ((L : ℝ) / ((m : ℝ) + 1)) +
        Real.sqrt (L : ℝ) * ((1 - g) * separatorProfile A B m +
          g * separatorProfile A B (9 * m / 10))) :
    ∀ L m, W L m ≤ Real.sqrt (L : ℝ) * separatorProfile A B m ∧
      W L m ≤ A * Real.sqrt (L : ℝ) := by
  intro L m
  have hw : W L m ≤ Real.sqrt (L : ℝ) * separatorProfile A B m := by
    by_cases hm : m < 128
    · exact separatorProfile_base_length A B C₀ (W L m) L m hB hC hA (hbase L m hm)
    · exact separatorProfile_close_length A B C₀ g (W L m) L m _ hB hg hpay
        (by omega) (separator_contract m) (hstep L m (by omega))
  exact ⟨hw, separatorProfile_uniform A B (W L m) L m hB hw⟩

end MonoidProduct.Infix
