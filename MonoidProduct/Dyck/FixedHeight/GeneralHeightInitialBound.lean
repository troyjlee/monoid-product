import MonoidProduct.Dyck.FixedHeight.GeneralHeightDataBase

set_option linter.style.header false

/-! # Uniform dyadic initialization of the actual physical induction -/
namespace MonoidProduct.FixedHeight

/-- The weakest admitted base tier costs only an exponential factor in horizon. -/
theorem carrierTierLower_initial_le (h : ℕ) :
    carrierTierLower h 1 ≤ 2^(2*h+4) := by
  unfold carrierTierLower
  rw [show (16:ℕ)=2^4 by norm_num, show (4:ℕ)=2^2 by norm_num,
    ←pow_mul, ←pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

/-- The absolute, actually constructed E₁/product base can be normalized with
one height-independent natural exponent. Only `2*h` records public spacing. -/
theorem exists_heightData_base_dyadic : ∃ d : ℕ, ∀ h : ℕ,
    Nonempty (HeightData h 1 ((2 : ℝ)^(d+2*h))) := by
  obtain ⟨A, hA, hbase⟩ := exists_heightData_base
  obtain ⟨m, hm⟩ := exists_nat_ge A
  have hAm : A ≤ (2 : ℝ)^m := hm.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  refine ⟨m+4, ?_⟩
  intro h
  obtain ⟨P⟩ := hbase h
  have hG : (carrierTierLower h 1 : ℝ) ≤ (2 : ℝ)^(2*h+4) := by
    exact_mod_cast carrierTierLower_initial_le h
  have hbound : A*carrierTierLower h 1 ≤ (2 : ℝ)^(m+4+2*h) := by
    calc
      _ ≤ (2 : ℝ)^m * (2 : ℝ)^(2*h+4) :=
        mul_le_mul hAm hG (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [←pow_add]; congr 1; omega
  exact ⟨P.enlarge hbound⟩

end MonoidProduct.FixedHeight
