import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option linter.style.header false

/-!
# A bounded scalar potential for the stratified `M₂` root bound

The source preparation cost is `(1 + log (m+2))² / (m+1)^(1/4)`.
It is dominated by an eighth-power envelope. The bounded potential
`A - B (m+1)^(-1/8)` therefore pays this cost on every fixed multiplicative
count decrease. A single contraction constant also covers all bounded-count
strict decreases; there is no uncharged small-count recursive case.
-/

namespace MonoidProduct.M2

/-- The normalized cost of the stratified reset preparation. -/
noncomputable def rootPreparationProfile (m : ℕ) : ℝ :=
  (1 + Real.log ((m : ℝ) + 2)) ^ 2 / ((m : ℝ) + 1) ^ (1 / 4 : ℝ)

/-- A decreasing, summable-on-geometric-scales envelope for preparation cost. -/
noncomputable def rootEnvelope (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (-1 / 8 : ℝ)

/-- The bounded coefficient of the physical square-root query bound. -/
noncomputable def rootProfile (A B : ℝ) (m : ℕ) : ℝ := A - B * rootEnvelope m

/-- The source preparation cost is nonnegative. -/
theorem rootPreparationProfile_nonneg (m : ℕ) : 0 ≤ rootPreparationProfile m := by
  unfold rootPreparationProfile
  positivity

/-- The envelope is strictly positive for every natural count, including zero. -/
theorem rootEnvelope_pos (m : ℕ) : 0 < rootEnvelope m := by
  unfold rootEnvelope
  positivity

/-- The envelope never exceeds one. -/
theorem rootEnvelope_le_one (m : ℕ) : rootEnvelope m ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · have := Nat.cast_nonneg (α := ℝ) m
    linarith
  · norm_num

/-- Counts can only decrease the envelope. -/
theorem rootEnvelope_antitone : Antitone rootEnvelope := by
  intro m n hmn
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · exact_mod_cast Nat.add_le_add_right hmn 1
  · norm_num

/-- An explicit logarithm-to-power estimate dominates the source cost uniformly. -/
theorem rootPreparationProfile_le_envelope (m : ℕ) :
    rootPreparationProfile m ≤ 1089 * rootEnvelope m := by
  let x : ℝ := (m : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx2 : 0 < x + 1 := by linarith
  have hlog := Real.log_le_rpow_div (x := x + 1) (ε := 1 / 16) hx2.le (by norm_num)
  have hp : (x + 1) ^ (1 / 16 : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) := by
    calc
      _ ≤ (2 * x) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow hx2.le (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) :=
        Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * x ^ (1 / 16 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
  have hone : 1 ≤ x ^ (1 / 16 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hln : 0 ≤ 1 + Real.log (x + 1) := by
    have := Real.log_nonneg (show 1 ≤ x + 1 by linarith)
    linarith
  have hsum : 1 + Real.log (x + 1) ≤ 33 * x ^ (1 / 16 : ℝ) := by
    norm_num at hlog
    linarith
  have hsquare : (1 + Real.log (x + 1)) ^ 2 ≤ 1089 * x ^ (1 / 8 : ℝ) := by
    have he : (x ^ (1 / 16 : ℝ)) ^ 2 = x ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    nlinarith [sq_nonneg (33 * x ^ (1 / 16 : ℝ) - (1 + Real.log (x + 1)))]
  have he : x ^ (-1 / 8 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  change (1 + Real.log ((m : ℝ) + 2)) ^ 2 / x ^ (1 / 4 : ℝ) ≤
    1089 * x ^ (-1 / 8 : ℝ)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).2
  rw [mul_assoc, he]
  have harg : (m : ℝ) + 2 = x + 1 := by dsimp [x]; ring
  simpa only [harg] using hsquare

/-- Every nonnegative potential coefficient gives a bounded increasing profile. -/
theorem rootProfile_bounds (A B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    A - B ≤ rootProfile A B m ∧ rootProfile A B m ≤ A := by
  have hp := rootEnvelope_pos m
  have hl := rootEnvelope_le_one m
  unfold rootProfile
  constructor <;> nlinarith

/-- `A>B≥0` makes every profile value positive. -/
theorem rootProfile_pos (A B : ℝ) (hB : 0 ≤ B) (hAB : B < A) (m : ℕ) :
    0 < rootProfile A B m := by
  have := (rootProfile_bounds A B hB m).1
  linarith

/-- Nonincreasing child counts never increase the continuation profile. -/
theorem rootProfile_mono (A B : ℝ) (hB : 0 ≤ B) : Monotone (rootProfile A B) := by
  intro m n hmn
  have := mul_le_mul_of_nonneg_left (rootEnvelope_antitone hmn) hB
  unfold rootProfile
  linarith

/-- A convenient common contraction factor for a fixed cutoff. -/
noncomputable def rootCountContraction (M : ℕ) : ℝ := (M : ℝ) / ((M : ℝ) + 1)

/-- A positive cutoff gives a contraction strictly between zero and one. -/
theorem rootCountContraction_mem (M : ℕ) (hM : 0 < M) :
    0 < rootCountContraction M ∧ rootCountContraction M < 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold rootCountContraction
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).2
    linarith

/-- Strict decrease below a fixed cutoff and three-quarter contraction above it
both give one uniform multiplicative contraction of the shifted counts. -/
theorem rootCount_shifted_contract (M m j : ℕ) (hM : 4 ≤ M) (hj : j < m)
    (hlarge : M ≤ m → 4 * j ≤ 3 * m) :
    (j : ℝ) + 1 ≤ rootCountContraction M * ((m : ℝ) + 1) := by
  have hM' : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hd : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  by_cases hm : m < M
  · have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm.le
    unfold rootCountContraction
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).2
    nlinarith
  · have hmM : M ≤ m := by omega
    have hc : (4 : ℝ) * j ≤ 3 * m := by exact_mod_cast hlarge hmM
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hM.trans hmM
    have hratio : (4 / 5 : ℝ) ≤ rootCountContraction M := by
      unfold rootCountContraction
      apply (le_div_iff₀ hd).2
      linarith
    calc
      (j : ℝ) + 1 ≤ (4 / 5 : ℝ) * ((m : ℝ) + 1) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

/-- The positive envelope gain associated with the chosen count contraction. -/
noncomputable def rootEnvelopeGain (M : ℕ) : ℝ :=
  (rootCountContraction M) ^ (-1 / 8 : ℝ) - 1

/-- Every positive cutoff yields a strictly positive envelope gain. -/
theorem rootEnvelopeGain_pos (M : ℕ) (hM : 0 < M) : 0 < rootEnvelopeGain M := by
  obtain ⟨hp, hl⟩ := rootCountContraction_mem M hM
  exact sub_pos.2 (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hp hl (by norm_num))

/-- Every good strict count decrease pays a fixed fraction of the envelope. -/
theorem rootProfile_gap (A B : ℝ) (hB : 0 ≤ B) (M m j : ℕ)
    (hM : 4 ≤ M) (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m) :
    B * rootEnvelopeGain M * rootEnvelope m ≤
      rootProfile A B m - rootProfile A B j := by
  have hshift := rootCount_shifted_contract M m j hM hj hlarge
  have hq := (rootCountContraction_mem M (by omega)).1
  have he := Real.rpow_le_rpow_of_nonpos
    (show (0 : ℝ) < (j : ℝ) + 1 by positivity) hshift (by norm_num : (-1 / 8 : ℝ) ≤ 0)
  rw [Real.mul_rpow hq.le (by positivity)] at he
  have hmul := mul_le_mul_of_nonneg_left he hB
  unfold rootProfile rootEnvelopeGain rootEnvelope
  nlinarith

/-- The deterministic good-child count covers strict decrease below the cutoff
and central three-quarter contraction above it. -/
def rootGoodChild (M m : ℕ) : ℕ := if m < M then m - 1 else 3 * m / 4

/-- Every positive count has a strictly smaller good-child bound. -/
theorem rootGoodChild_lt (M m : ℕ) (hm : 0 < m) : rootGoodChild M m < m := by
  unfold rootGoodChild
  split_ifs <;> omega

/-- Above the cutoff, the good-child bound is three-quarter contracted. -/
theorem rootGoodChild_contract (M m : ℕ) (hm : M ≤ m) :
    4 * rootGoodChild M m ≤ 3 * m := by
  simp only [rootGoodChild, ite_eq_right (by omega : ¬m < M)]
  omega

/-- The good event's profile gain pays the complete source preparation cost. -/
theorem rootProfile_close (A B C g : ℝ) (M m j : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : 0 ≤ g) (hM : 4 ≤ M)
    (hpay : 1089 * C ≤ g * B * rootEnvelopeGain M)
    (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m) :
    C * rootPreparationProfile m +
      ((1 - g) * rootProfile A B m + g * rootProfile A B j) ≤
      rootProfile A B m := by
  have hc := mul_le_mul_of_nonneg_left (rootPreparationProfile_le_envelope m) hC
  have hp := mul_le_mul_of_nonneg_right hpay (rootEnvelope_pos m).le
  have hs := mul_le_mul_of_nonneg_left (rootProfile_gap A B hB M m j hM hj hlarge) hg
  nlinarith

/-- A terminal branch is covered at every count by `A-B ≥ 1089 C`. -/
theorem rootProfile_terminal (A B C : ℝ) (m : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA : B + 1089 * C ≤ A) :
    C * rootPreparationProfile m ≤ rootProfile A B m := by
  have hc := mul_le_mul_of_nonneg_left (rootPreparationProfile_le_envelope m) hC
  have hp := rootEnvelope_le_one m
  have hb := (rootProfile_bounds A B hB m).1
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ C * 1089 by positivity)
  nlinarith

/-- Restoring physical length gives the exact square-root recurrence closure. -/
theorem rootProfile_close_length (A B C g W : ℝ) (L M m j : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : 0 ≤ g) (hM : 4 ≤ M)
    (hpay : 1089 * C ≤ g * B * rootEnvelopeGain M)
    (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m)
    (hW : W ≤ C * Real.sqrt (L : ℝ) * rootPreparationProfile m +
      Real.sqrt (L : ℝ) * ((1 - g) * rootProfile A B m + g * rootProfile A B j)) :
    W ≤ Real.sqrt (L : ℝ) * rootProfile A B m := by
  have h := mul_le_mul_of_nonneg_left
    (rootProfile_close A B C g M m j hB hC hg hM hpay hj hlarge)
    (Real.sqrt_nonneg (L : ℝ))
  calc
    W ≤ _ := hW
    _ = Real.sqrt (L : ℝ) * (C * rootPreparationProfile m +
        ((1 - g) * rootProfile A B m + g * rootProfile A B j)) := by ring
    _ ≤ _ := h

/-- The profile has a uniform coefficient independent of reset count and length. -/
theorem rootProfile_uniform (A B W : ℝ) (L m : ℕ) (hB : 0 ≤ B)
    (hW : W ≤ Real.sqrt (L : ℝ) * rootProfile A B m) :
    W ≤ A * Real.sqrt (L : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (rootProfile_bounds A B hB m).2
    (Real.sqrt_nonneg (L : ℝ))
  nlinarith

/-- Explicit constants pay preparation cost at every positive count, including
all strict-decrease small-count cases, and pay terminal cost at zero. -/
theorem rootProfile_constants (C g : ℝ) (M : ℕ)
    (hC : 0 ≤ C) (hg : 0 < g) (hM : 4 ≤ M) :
    let B := 1089 * C / (g * rootEnvelopeGain M) + 1
    let A := B + 1089 * C + 1
    0 < B ∧ B < A ∧ B + 1089 * C ≤ A ∧
      1089 * C ≤ g * B * rootEnvelopeGain M := by
  have hgain := rootEnvelopeGain_pos M (by omega)
  have hd : 0 < g * rootEnvelopeGain M := mul_pos hg hgain
  have hfrac : 0 ≤ 1089 * C / (g * rootEnvelopeGain M) := by positivity
  have he : (1089 * C / (g * rootEnvelopeGain M)) * (g * rootEnvelopeGain M) =
      1089 * C := div_mul_cancel₀ _ hd.ne'
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

/-- A positive bounded increasing profile exists for any fixed preparation
constant, positive good-event probability, and cutoff at least four. The
recurrence includes every count; no low-count recursive cost is omitted. -/
theorem exists_bounded_rootProfile (C g : ℝ) (M : ℕ)
    (hC : 0 ≤ C) (hg : 0 < g) (hM : 4 ≤ M) :
    ∃ K : ℕ → ℝ, ∃ A : ℝ, 0 < A ∧ Monotone K ∧
      (∀ m, 0 < K m ∧ K m ≤ A) ∧
      (∀ m, C * rootPreparationProfile m ≤ K m) ∧
      (∀ m j, j < m → (M ≤ m → 4 * j ≤ 3 * m) →
        C * rootPreparationProfile m + ((1 - g) * K m + g * K j) ≤ K m) := by
  let B := 1089 * C / (g * rootEnvelopeGain M) + 1
  let A := B + 1089 * C + 1
  have hc := rootProfile_constants C g M hC hg hM
  change 0 < B ∧ B < A ∧ B + 1089 * C ≤ A ∧
    1089 * C ≤ g * B * rootEnvelopeGain M at hc
  refine ⟨rootProfile A B, A, by linarith [hc.1, hc.2.1],
    rootProfile_mono A B hc.1.le, ?_, ?_, ?_⟩
  · intro m
    exact ⟨rootProfile_pos A B hc.1.le hc.2.1 m, (rootProfile_bounds A B hc.1.le m).2⟩
  · exact fun m => rootProfile_terminal A B C m hc.1.le hC hc.2.2.1
  · exact fun m j hj hl => rootProfile_close A B C g M m j
      hc.1.le hC hg.le hM hc.2.2.2 hj hl

end MonoidProduct.M2
