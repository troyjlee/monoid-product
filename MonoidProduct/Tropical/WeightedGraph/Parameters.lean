import MonoidProduct.Tropical.WeightedGraph.QueryBound
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Choosing the incidence probabilities and diagonal weight

Take q = 2^e, u = 2^(e/48) and β = u². We use r = e/(256 q) and
p = β² r / (1-r)^(q-1). With these probabilities the cancellation
coefficient is exactly β. Choosing the diagonal parameter as the ceiling
of u^36 leaves room for the commutator at the cheaper price.
-/

noncomputable section
namespace MonoidProduct.Tropical.WeightedGraph.Lower
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {e q : ℕ} {r u p : ℝ}

private lemma half_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- A common unit for measuring all powers of the field order. -/
def unitScale (e : ℕ) : ℝ := (2 : ℝ) ^ ((e : ℝ) / 48)

/-- The forty-eighth power of the unit is the field order. -/
theorem scale_pow (e : ℕ) : unitScale e ^ 48 = (2 : ℝ) ^ e := by
  rw [unitScale, ← rpow_mul_natCast (by norm_num)]
  norm_num

/-- The line price appearing in the tropical reduction. -/
theorem scale_price (e : ℕ) :
    ((2 : ℝ) ^ e) ^ ((-1 : ℝ) / 24) = 1 / unitScale e ^ 2 := by
  rw [unitScale, ← rpow_natCast_mul (by norm_num), ← rpow_mul_natCast (by norm_num),
    one_div, ← rpow_neg (by norm_num)]
  push_cast
  congr 1
  ring

private lemma exponent_le_scale (he : 40000 ≤ e) : (e : ℝ) ≤ unitScale e := by
  have he' : (40000 : ℝ) ≤ e := by exact_mod_cast he
  have ha : (e : ℝ) / 192 ≤ exp (e / 192) := by
    linarith [add_one_le_exp ((e : ℝ) / 192)]
  rw [unitScale, rpow_def_of_pos (by norm_num)]
  calc
    _ ≤ ((e : ℝ) / 192) ^ 2 := by nlinarith
    _ ≤ exp (e / 192) ^ 2 := by gcongr
    _ ≤ _ := by
      rw [sq, ← exp_add, exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right half_log_two (Nat.cast_nonneg (α := ℝ) e)]

private lemma line_probability (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hr : (q : ℝ) * r = e / 256) :
    1 ≤ (1 - r) ^ (q - 1) * unitScale e := by
  have hpos : 0 < 1 - r := by linarith
  have hlog : -2 * r ≤ log (1 - r) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hpos)
    rw [show 1 - (1 - r)⁻¹ = -r / (1 - r) by field_simp; ring, le_div_iff₀ hpos]
    nlinarith
  have hpow : exp (-2 * (q : ℝ) * r) ≤ (1 - r) ^ (q - 1) := by
    calc
      _ = exp (-2 * r) ^ q := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ (1 - r) ^ q := by
        apply pow_le_pow_left₀ (by positivity)
        exact (exp_le_exp.mpr hlog).trans_eq (exp_log hpos)
      _ ≤ _ := pow_le_pow_of_le_one hpos.le (by linarith) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow
    (show 0 ≤ unitScale e by unfold unitScale; positivity))
  rw [unitScale, rpow_def_of_pos (by norm_num), ← exp_add, one_le_exp_iff]
  nlinarith [mul_le_mul_of_nonneg_right half_log_two (Nat.cast_nonneg (α := ℝ) e)]

/-- Numerical parameters used in the norm estimates. -/
structure Prices (e q : ℕ) (u r p : ℝ) (k : ℕ) : Prop where
  unit : u = unitScale e
  order : (q : ℝ) = u ^ 48
  large : (40000 : ℝ) ≤ e
  exponent : (e : ℝ) ≤ u
  lineRate : (q : ℝ) * r = e / 256
  linePos : 0 < r
  lineSmall : r ≤ 1 / 2
  pointPos : 0 < p
  pointSmall : p * u ^ 42 ≤ 1
  balance : p * (1 - r) ^ (q - 1) = (u ^ 2) ^ 2 * r
  diagonalLower : u ^ 36 ≤ k
  diagonalUpper : (k : ℝ) ≤ 2 * u ^ 36

/-- Choose all parameters simultaneously for sufficiently large binary fields. -/
theorem choose_prices (he : 40000 ≤ e) (hq : q = 2 ^ e) :
    ∃ (u r p : ℝ) (k : ℕ), Prices e q u r p k := by
  let u := unitScale e
  let r := (e : ℝ) / (256 * q)
  let p := (u ^ 2) ^ 2 * r / (1 - r) ^ (q - 1)
  have he' : (40000 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : 0 < (e : ℝ) := by linarith
  have heu : (e : ℝ) ≤ u := exponent_le_scale he
  have hu : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hq' : (q : ℝ) = u ^ 48 := by rw [hq, show u = unitScale e by rfl, scale_pow]; push_cast; rfl
  have hq0 : 0 < (q : ℝ) := hq'.symm ▸ (by positivity : 0 < u ^ 48)
  have hr0 : 0 < r := by unfold r; positivity
  have hr : (q : ℝ) * r = e / 256 := by unfold r; field_simp
  have hr1 : r ≤ 1 / 2 := by
    have huq : u ≤ (q : ℝ) := hq'.symm ▸ le_self_pow₀ hu (by decide : 48 ≠ 0)
    nlinarith
  have hpos : 0 < 1 - r := by linarith
  have hp0 : 0 < p := by unfold p; positivity
  have hbal : p * (1 - r) ^ (q - 1) = (u ^ 2) ^ 2 * r :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨u,r,p,⌈u ^ 36⌉₊,rfl,hq',he',heu,hr,hr0,hr1,hp0,?_,hbal,Nat.le_ceil _,?_⟩
  · have hw : 1 ≤ (1 - r) ^ (q - 1) * u := line_probability hr0 hr1 hr
    apply le_of_mul_le_mul_right _ hu0
    calc
      p * u ^ 42 * u ≤ p * u ^ 42 * u * ((1 - r) ^ (q - 1) * u) :=
        le_mul_of_one_le_right (by positivity) hw
      _ = p * (1 - r) ^ (q - 1) * u ^ 44 := by ring
      _ = q * r := by rw [hbal,hq']; ring
      _ ≤ 1 * u := by linarith
  · have hk := Nat.ceil_lt_add_one (show 0 ≤ u ^ 36 by positivity)
    linarith [one_le_pow₀ hu (n := 36)]

variable {k : ℕ}

/-- All other hypotheses of the weighted counting bound. -/
theorem Prices.conditions (h : Prices e q u r p k) :
    p < 1 ∧ (u ^ 2) ^ 2 * r ≤ p ∧ r ≤ p ∧ 1 ≤ (q : ℝ) * p ∧ 0 < k ∧
      (k : ℝ) * q * p ^ 2 ≤ 2 := by
  have hh : 1 < u := by linarith [h.exponent,h.large]
  have hp := h.pointPos
  have hr := h.linePos
  have hu : 0 < u := by linarith
  have hb : (u ^ 2) ^ 2 * r ≤ p :=
    h.balance.symm.le.trans (mul_le_of_le_one_right hp.le (pow_le_one₀
      (by linarith [h.lineSmall]) (by linarith)))
  have hrp : r ≤ p :=
    (le_mul_of_one_le_left hr.le (one_le_pow₀ (one_le_pow₀ hh.le))).trans hb
  refine ⟨?_,hb,hrp,?_,?_,?_⟩
  · simpa using (mul_lt_mul_of_pos_left (one_lt_pow₀ hh (by decide : 42 ≠ 0)) hp).trans_le
      h.pointSmall
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg _))
    linarith [h.large, h.lineRate]
  · have hk : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) h.diagonalLower
    exact_mod_cast hk
  · rw [h.order]
    calc
      _ ≤ 2 * u ^ 36 * u ^ 48 * p ^ 2 := by gcongr; exact h.diagonalUpper
      _ = 2 * (p * u ^ 42) ^ 2 := by ring
      _ ≤ 2 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) h.pointSmall)

/-- The coarse diagonal still controls the commutator at the line price. -/
theorem Prices.commutator (h : Prices e q u r p k) :
    (q * √(e : ℝ) * u ^ 2) * (2 * √p * (1 + q * r)) ≤ 4 * k := by
  have hu : 1 ≤ u := by linarith [h.large,h.exponent]
  have he : √(e : ℝ) ≤ u := sqrt_le_iff.mpr ⟨by linarith, by nlinarith [h.exponent]⟩
  have hr : 1 + q * r ≤ 2 * u := by linarith [h.lineRate,h.exponent]
  have hp : √p * u ^ 21 ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_sqrt h.pointPos.le, ← pow_mul, one_pow]
    exact h.pointSmall
  have h₀ : 0 < u := by linarith
  have hr₀ := h.linePos
  calc
    _ ≤ q * u * u ^ 2 * (2 * √p * (2 * u)) := by gcongr
    _ = 4 * (√p * u ^ 21) * u ^ 31 := by rw [h.order]; ring
    _ ≤ 4 * 1 * u ^ 36 := by gcongr; norm_num
    _ ≤ 4 * k := by rw [mul_one]; gcongr; exact h.diagonalLower

/-- Numerator obtained by evaluating the empty negative coordinate. -/
theorem Prices.numerator (h : Prices e q u r p k) :
    q * √(e : ℝ) * u ^ 2 ≤ 32 * √((q : ℝ) ^ 3 * (p * (1 - r) ^ q)) := by
  have hu : 1 ≤ u := by linarith [h.large,h.exponent]
  have hq : 1 ≤ q := by
    have hq' := (one_le_pow₀ hu (n := 48)).trans_eq h.order.symm
    exact_mod_cast hq'
  have hr : 0 < 1 - r := by linarith [h.lineSmall]
  have hp := h.pointPos
  have he : p * (1 - r) ^ q = (u ^ 2) ^ 2 * r * (1 - r) := by
    rw [← h.balance, mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity), he]
  calc
    _ ≤ (q : ℝ) ^ 2 * (e * (2 * (1 - r))) * (u ^ 2) ^ 2 := by
      have hh : (e : ℝ) ≤ e * (2 * (1 - r)) :=
        le_mul_of_one_le_right (by positivity) (by linarith [h.lineSmall])
      gcongr
    _ = 512 * ((q : ℝ) ^ 3 * ((u ^ 2) ^ 2 * r * (1 - r))) := by
      linear_combination -512 * (q : ℝ) ^ 2 * (u ^ 2) ^ 2 * (1 - r) * h.lineRate
    _ ≤ _ := by have := h.linePos; gcongr; norm_num

end MonoidProduct.Tropical.WeightedGraph.Lower
