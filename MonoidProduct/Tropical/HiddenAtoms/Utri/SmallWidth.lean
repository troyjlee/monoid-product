import MonoidProduct.Tropical.HiddenAtoms.Utri.Completion
import MonoidProduct.Tropical.HiddenAtoms.Utri.Base
import MonoidProduct.Tropical.HiddenAtoms.Utri.Reduction

set_option linter.style.header false

/-!
# Hidden unitriangular products of width at most three

The pure base `hid:pure-base` of `square-root-products-and-optimization.tex`, completed
numerically (`hid:completion`), and the state-path reduction, for widths `k ≤ 3`.

* `pureBound_two`: completion from the vertex-only hidden OR (`thresholdBound_two`),
  coefficient `widthTwoConst = completionConst 0 10^7`.
* `pureBound_three`: completion from two ordered streams (`thresholdBound_three`) and
  the width-two products, coefficient `widthThreeConst`.
* `utriBound_le_three`: `hid:unitriangular` for every width `k ≤ 3`, arbitrary
  unitriangular letters, coefficient `16 · widthThreeConst`, uniform over all finite
  numerical alphabets.
* `qQueryOn_product_le`: from any `UtriBound k C`, the bounded-error native query cap
  `8192 (1 + C (1 + K) c √L)` on the original physical source.

The width step `k ≥ 4` (saturation, dyadic hulls, the paid macro-atom locator and the
hidden OR on macro-atoms) is not part of this file.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory

/-- The coefficient of pure hidden products of width two. -/
noncomputable def widthTwoConst : ℝ := completionConst 0 (10 ^ 7)

/-- The coefficient of pure hidden products of width three. -/
noncomputable def widthThreeConst : ℝ :=
  completionConst widthTwoConst (Cip.cipConst * Real.sqrt 2)

theorem cipConst_sqrt_two_nonneg : 0 ≤ Cip.cipConst * Real.sqrt 2 := by
  unfold Cip.cipConst
  have := Cip.kap_pos
  positivity

theorem widthTwoConst_nonneg : 0 ≤ widthTwoConst := by
  unfold widthTwoConst completionConst
  positivity

theorem widthTwoConst_le : widthTwoConst ≤ widthThreeConst := by
  have h0 := widthTwoConst_nonneg
  have h1 := cipConst_sqrt_two_nonneg
  unfold widthThreeConst completionConst
  nlinarith

theorem widthThreeConst_nonneg : 0 ≤ widthThreeConst :=
  widthTwoConst_nonneg.trans widthTwoConst_le

/-- **Pure hidden products of width two.** -/
theorem pureBound_two : PureBound 2 widthTwoConst :=
  pureBound_of_thresholdBound le_rfl (by norm_num) pureBound_one thresholdBound_two

/-- **Pure hidden products of width three.** -/
theorem pureBound_three : PureBound 3 widthThreeConst :=
  pureBound_of_thresholdBound widthTwoConst_nonneg cipConst_sqrt_two_nonneg pureBound_two
    thresholdBound_three

/-- **Hidden unitriangular products of width at most three** (`hid:unitriangular` for
`k ≤ 3`). -/
theorem utriBound_le_three {k : ℕ} (hk : k ≤ 3) : UtriBound k (16 * widthThreeConst) := by
  have h3 := widthThreeConst_nonneg
  have hpure : ∀ r ≤ k, PureBound r widthThreeConst := by
    intro r hr
    have hr3 : r ≤ 3 := hr.trans hk
    interval_cases r
    · exact PureBound.mono pureBound_zero h3
    · exact PureBound.mono pureBound_one h3
    · exact PureBound.mono pureBound_two widthTwoConst_le
    · exact pureBound_three
  have h16 : (2 : ℝ) ^ (k + 1) * widthThreeConst ≤ 16 * widthThreeConst := by
    have : (2 : ℝ) ^ (k + 1) ≤ 16 := by
      calc (2 : ℝ) ^ (k + 1) ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 16 := by norm_num
    nlinarith
  exact UtriBound.mono (utriBound_of_pureBound h3 hpure) h16

/-- **The native query cap**: a clean bound `UtriBound k C` gives a bounded-error algorithm
for the exact full product on the original physical source, with the literal cap
`8192 (1 + C (1 + K) c √L)`. -/
theorem qQueryOn_product_le {k : ℕ} {C : ℝ} (h : UtriBound k C) (hC : 0 ≤ C)
    {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] (A : Partition X P) (read : X → I → S) {c K : ℝ} (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K) (L : ℕ × ℕ × P → TMat k)
    (hL : ∀ w, IsUtri (L w)) :
    (QuantumQueryComplexity.qQueryOn read (product A L) (1 / 3) : ℝ) ≤
      8192 * (1 + C * (1 + K) * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have hp := h X P I S A read c K hc hK hS L hL
  exact QuantumQueryComplexity.qQueryOn_third_le_of_hasDualOn_uniform
    (hp.hasDualOn fun _ => le_rfl) (by positivity)

end MonoidProduct.HiddenAtoms.Unitriangular
