import MonoidProduct.Dyck.Sharp.Walk
import MonoidProduct.Dyck.Sharp.Gram
import MonoidProduct.Dyck.Sharp.Certify
import MonoidProduct.Dyck.Sharp.Tensor

set_option linter.style.header false

/-!
# A weighted 187-letter sign pattern

The raw positive amplitude at each word is bounded by the sum of the
negative amplitudes on its neighbors. This bounds their energy below by
the positive squared norm. After normalization the gain is at least the
square root of the certified ratio of squared norms.
-/
namespace MonoidProduct.DyckSharp

open Certificate

variable {n : ℕ}

private theorem gain {a b : Vec n} (ha : 0 ≤ a)
    (h : ∀ x, a x ≤ ∑ i : Fin n, b (flip i x)) : normSq a ≤ energy a b := by
  unfold normSq energy
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h x) (ha x)

private theorem unit_norm (a : Vec n) (h : 0 < normSq a) :
    normSq ((Real.sqrt (normSq a))⁻¹ • a) = 1 := by
  rw [normSq_smul, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

private theorem unit_gain {a b : Vec n}
    (hb : 0 < normSq b) (h : 16 * 187 * normSq b ≤ normSq a)
    (he : normSq a ≤ energy a b) :
    4 * Real.sqrt 187 ≤
      energy ((Real.sqrt (normSq a))⁻¹ • a) ((Real.sqrt (normSq b))⁻¹ • b) := by
  have ha : 0 < normSq a := lt_of_lt_of_le (by positivity) h
  have hr : 4 * Real.sqrt 187 * Real.sqrt (normSq b) ≤ Real.sqrt (normSq a) := by
    have hh := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
      show Real.sqrt 16 = 4 from
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hh
    exact hh
  rw [energy_smul_left, energy_smul_right, le_inv_mul_iff₀ (by positivity),
    le_inv_mul_iff₀ (by positivity)]
  calc
    _ = (4 * Real.sqrt 187 * Real.sqrt (normSq b)) * Real.sqrt (normSq a) := by ring
    _ ≤ Real.sqrt (normSq a) * Real.sqrt (normSq a) :=
      mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
    _ ≤ energy a b := by rw [Real.mul_self_sqrt ha.le]; exact he

private theorem normalized (a b : Vec n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpa : ∀ x, a x ≠ 0 → Good 4 false x) (hpb : ∀ x, b x ≠ 0 → Good 4 true x)
    (hpos : 0 < normSq b) (hr : 16 * 187 * normSq b ≤ normSq a)
    (hs : ∀ x, a x ≤ ∑ i : Fin n, b (flip i x)) :
    Branch n 4 (4 * Real.sqrt 187) := by
  have ha' : 0 < normSq a := lt_of_lt_of_le (by positivity) hr
  let v (s : Bool) : Vec n :=
    if s then (Real.sqrt (normSq b))⁻¹ • b else (Real.sqrt (normSq a))⁻¹ • a
  refine ⟨v, ?_, ?_, ?_, unit_gain hpos hr (gain ha hs)⟩
  · intro s x
    cases s
    · exact mul_nonneg (by positivity) (ha x)
    · exact mul_nonneg (by positivity) (hb x)
  · intro s
    cases s
    · exact unit_norm a ha'
    · exact unit_norm b hpos
  · intro s x hx
    cases s
    · exact hpa x fun he => hx (by simp [v, he])
    · exact hpb x fun he => hx (by simp [v, he])

/-- At arity 187 each substituted block adds four units of prefix deviation
and multiplies the energy by at least four times the square root of the arity. -/
theorem pattern : Branch 187 4 (4 * Real.sqrt 187) := by
  refine normalized (fun x => (pos.run 187 4 (false, false) x : ℝ))
    (fun x => (neg.run 187 5 false x : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact pos_good (fun h => hx (by rw [h, Nat.cast_zero]))
  · intro x hx
    exact neg_good (fun h => hx (by rw [h, Nat.cast_zero]))
  · rw [Machine.gram_norm]
    exact Nat.cast_pos.mpr ratio.1
  · rw [Machine.gram_norm, Machine.gram_norm]
    have lift {p q : ℕ} (h : 16 * 187 * q ≤ p) :
        (16 : ℝ) * 187 * q ≤ (p : ℝ) := by exact_mod_cast h
    exact lift ratio.2
  · intro x
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (pos_le x)

end MonoidProduct.DyckSharp
