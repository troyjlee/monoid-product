import MonoidProduct.Dyck.FixedHeight.GeneralHeightProductStep

set_option linter.style.header false
namespace MonoidProduct.FixedHeight
open GeneralTerminal
/-- The actual product step is linear in the retained common coefficient. -/
theorem heightProductCoefficient_mul (h t : ℕ) (H : ℝ) :
    heightProductCoefficient h t H = heightProductCoefficient h t 1*H := by
  unfold heightProductCoefficient
  rw [productBoundaryBudget_mul]
  simp only [mul_one]
  ring

/-- One public linear step funds the next retained product and native blocks. -/
noncomputable def heightProductResourceCoefficient (h t : ℕ) : ℝ :=
  131072*(1+2*heightProductCoefficient h t 1)

theorem heightProductResourceCoefficient_nonneg (h t : ℕ) :
    0 ≤ heightProductResourceCoefficient h t := by
  unfold heightProductResourceCoefficient
  positivity [heightProductCoefficient_nonneg h t (by norm_num : (0:ℝ) ≤ 1)]

/-- Native resources are constructed from the same actual next product. -/
theorem HeightData.nextProduct_resources {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t+1 ≤ h) :
    (P.nextProduct ht hh).coefficient ≤ heightProductResourceCoefficient h t*H ∧
    (NativeBlockFamily.ofDual (P.nextProduct ht hh)).coefficient ≤ heightProductResourceCoefficient h t*H := by
  have hH := P.coefficient_one
  have hc := heightProductCoefficient_nonneg h t (by norm_num : (0:ℝ) ≤ 1)
  have he := P.nextProduct_coefficient ht hh
  rw [heightProductCoefficient_mul] at he
  constructor
  · rw [he]
    unfold heightProductResourceCoefficient
    nlinarith
  · change 8*8192*(1+(P.nextProduct ht hh).coefficient) ≤ _
    rw [he]
    unfold heightProductResourceCoefficient
    nlinarith
end MonoidProduct.FixedHeight
