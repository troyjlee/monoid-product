import MonoidProduct.Aperiodic.Sharp.Scale
import Mathlib.LinearAlgebra.Matrix.Unique

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Summing across dimensions

Use a power of two for the starting dimension. At the i-th halving, a
matrix of size r incurs exponent O((i+1) r). The induction invariant
stores the geometric tail of this sum and avoids any logarithmic loss.
-/

namespace MonoidProduct.Sharp
open BlockTriangular QuantumQueryComplexity

private theorem rank_one {T : Type} [Monoid T] [Fintype T] [DecidableEq T]
    [IsAperiodicMonoid T] (ρ : T →* ℚ) (hρ : Function.Injective ρ) :
    Ranked (fun _ : T => True) 1 := by
  refine ⟨fun _ => 0, fun a _ hn => ⟨Nat.zero_lt_one, ?_⟩⟩
  intro b _ h
  exfalso
  have hne : ρ a ≠ 0 := by
    intro h0
    apply hn
    exact fun x => ⟨hρ (by rw [map_mul, h0, zero_mul]), hρ (by rw [map_mul, h0, mul_zero])⟩
  obtain ⟨j, _, hj⟩ := IsAperiodicMonoid.stabilizes a
  have he := congrArg ρ hj
  rw [map_pow, map_pow, pow_succ] at he
  have ha : a = 1 := hρ (mul_left_cancel₀ (pow_ne_zero j hne)
    (by rw [map_one, mul_one]; exact he.symm))
  exact h.2 (by rw [ha, twoIdeal_one]; exact Finset.subset_univ _)

private theorem mat_one (N : ℕ) : MatBound N 1 (10^16) := by
  intro T _ _ _ _ _ p hp ρ hρ
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · have ht : Subsingleton T := hρ.subsingleton
    intro S _ _ l n
    exact (hasDual_const fun x y => Subsingleton.elim _ _).mono (by positivity)
  · let e : Matrix (Fin 1) (Fin 1) ℚ ≃+* ℚ := Matrix.uniqueRingEquiv
    have h := height (rank_one (e.toMonoidHom.comp ρ) (e.injective.comp hρ))
    rwa [pow_one] at h

variable {t i r n d K N a : ℕ}

private theorem units_le (hn : n ≤ (2 ^ i * r) ^ 3) (hr : r ≤ 2 * t) :
    units t (3*i) n ≤ 4*r := by
  have h : n ≤ 4*r * ((t+1)^2 * 2^(3*i)) := by
    calc
      n ≤ (2 ^ i * r) ^ 3 := hn
      _ = r * r^2 * 2^(3*i) := by rw [Nat.mul_comm 3 i, pow_mul]; ring
      _ ≤ r * (2*(t+1))^2 * 2^(3*i) := by gcongr; omega
      _ = _ := by ring
  rw [units, Nat.div_div_eq_div_mul]
  exact (Nat.div_le_div_right h).trans (Nat.mul_div_cancel _ (by positivity)).le

private theorem exp_le (hn : n ≤ (2 ^ i * r) ^ 3) (hr : r ≤ 2 * t) (hr' : 0 < r)
    (hd : d ≤ r + 1) :
    budget K t (3*i) (d+1) n + (1 + (i+r)*3)*K ≤ 20*(K+80)*(i+1)*r := by
  have hu := units_le hn hr
  have h0 : (3*i+3)*(d+1) + units t (3*i) n ≤ 13*(i+1)*r := by
    have ha := Nat.mul_le_mul_left (3*i+3) hd
    have hb := Nat.mul_le_mul_left i hr'
    nlinarith
  have h1 : 1 + (i+r)*3 ≤ 7*(i+1)*r := by
    have := Nat.mul_le_mul_left i hr'
    nlinarith
  unfold budget
  nlinarith [Nat.mul_le_mul_left (K+80) h0, Nat.mul_le_mul_right K h1]

/-- The cost at one dimension scale given a rank certificate and a smaller matrix bound. -/
theorem step (H : IdealEstimate K) (hN : N ≤ (2 ^ i * r) ^ 3)
    (ht : 0 < t) (hr : r ≤ 2 * t) (hr' : 0 < r)
    (hm : MatBound N t (2 ^ a))
    {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
    (hn : Fintype.card M ≤ N) (hd : d ≤ r + 1)
    (hg : Ranked (Large t : M → Prop) d) :
    DiagonalRootFamily M (2^(20*(K+80)*(i+1)*r + a)) := by
  have he : N ≤ 2^((i+r)*3) := by
    rw [pow_mul, pow_add]
    exact hN.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := r)).le) 3)
  have he' : 2 * (N : ℝ) ≤ 2^(1+(i+r)*3) := by
    rw [pow_add, pow_one]
    gcongr
    exact_mod_cast he
  refine (scale H ht (one_le_pow₀ (by norm_num)) hm (3*i) hn hg).mono ?_
  calc
    _ ≤ 2^(budget K t (3*i) (d+1) (Fintype.card M)) *
        (((2:ℝ)^(1+(i+r)*3))^K * 2^a) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right
        (exp_le (hn.trans hN) hr hr' hd) a)

/-- Bound for all matrix monoids up to dimension `2 ^ e` at scale `i`. -/
theorem matrix_scales (H : IdealEstimate K) (e i : ℕ) (hN : N ≤ (2 ^ i * 2 ^ e) ^ 3) :
    MatBound N (2^e) (2^(40*(K+80)*(i+2)*2^e)) := by
  induction e generalizing i with
  | zero =>
    rw [pow_zero]
    intro T _ _ _ _ hn p hp ρ hρ
    refine (mat_one N T hn p hp ρ hρ).mono ?_
    have h : 60 ≤ 40*(K+80)*(i+2)*2^0 := by rw [pow_zero]; nlinarith
    exact (show (10:ℝ)^16 ≤ 2^60 by norm_num).trans (pow_le_pow_right₀ (by norm_num) h)
  | succ e ih =>
    have hN' : N ≤ (2^(i+1) * 2^e)^3 := by
      rw [show (2:ℕ)^(i+1) * 2^e = 2^i * 2^(e+1) by rw [pow_succ, pow_succ]; ring]
      exact hN
    intro T _ _ _ _ hn p hp ρ hρ
    have hle : 2^(e+1) ≤ 2*2^e := (pow_succ' _ _).le
    have hg := rank_matrix (t := 2^e) ρ hρ
    refine (step H hN (by positivity) hle (by positivity) (ih (i+1) hN') hn
      (Nat.succ_le_succ hp) hg).mono ?_
    rw [show 20*(K+80)*(i+1)*2^(e+1) + 40*(K+80)*(i+1+2)*2^e =
        40*(K+80)*(i+2)*2^(e+1) by rw [pow_succ]; ring]

/-- If the carrier is bounded by `(2 ^ e) ^ 3`, the exponent is linear in `2^e`. -/
theorem solve (H : IdealEstimate K)
    {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] {e : ℕ}
    (hn : Fintype.card M ≤ (2 ^ e) ^ 3) :
    DiagonalRootFamily M (2^(100*(K+80)*2^e)) := by
  have hn' : Fintype.card M ≤ (2^0 * 2^e)^3 := by simpa
  have hb := matrix_scales H e 0 hn'
  have h : Fintype.card M ≤ 2^e * (2^e+1)^2 := by
    exact hn.trans (by rw [pow_succ']; gcongr; omega)
  have hr : 2^e ≤ 2*2^e := by omega
  refine (step H hn' (by positivity) hr (by positivity) hb le_rfl (Nat.le_succ _)
    (rank_size h)).mono ?_
  exact le_of_eq (congrArg ((2:ℝ) ^ ·) (by ring : 20*(K+80)*(0+1)*2^e +
    40*(K+80)*(0+2)*2^e = 100*(K+80)*2^e))

end MonoidProduct.Sharp
