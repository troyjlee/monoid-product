import MonoidProduct.Tropical.LongProduct.WidthStep
import MonoidProduct.Tropical.LongProduct.Upper
import QuantumQueryComplexity.Quantum.TreeSearch
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# A uniform quasipolynomial query upper bound

Halving the width r times pays the product of 2, 4, ..., 2^r. The
time variable occurs only as a square root and through a degree-six
polynomial in the ceiling of its binary logarithm at every split.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Real
open scoped Classical

variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  {k n r H : ℕ}

/-- Cost per square root of the padded input length for one scalar. -/
def scalarFactor (H r : ℕ) : ℝ := overhead H ^ r * 2 ^ (r * (r + 1) / 2)

/-- The componentwise scalar coefficient is at least one. -/
lemma scalarFactor_ge_one (H r : ℕ) : 1 ≤ scalarFactor H r :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (overhead_ge_one H)) (one_le_pow₀ (by norm_num))

/-- One componentwise step pays the full width envelope. -/
lemma scalarFactor_succ (H r : ℕ) :
    scalarFactor H (r + 1) = overhead H * (2 : ℝ) ^ (r + 1) * scalarFactor H r := by
  have he : (r + 1) * (r + 1 + 1) / 2 = (r + 1) + r * (r + 1) / 2 := by
    rw [show (r + 1) * (r + 1 + 1) = 2 * (r + 1) + r * (r + 1) by ring]
    omega
  unfold scalarFactor
  rw [he, pow_succ (overhead H) r, pow_add (2 : ℝ) (r + 1)]
  ring

private lemma small_budget (hk : k ≤ 1) : ScalarBudget I σ H k 1 := by
  intro X inst dec read _ h _ W _ u v
  have he (x y : X) : (node h (W x)).val = (node h (W y)).val := by
    funext i j
    have e : i = j := Fin.ext (by omega)
    rw [e, (node h (W x)).isUtri.diag, (node h (W y)).isUtri.diag]
  apply HasDualOn.mono (c := 0)
  · exact hasDualOn_of_const _ fun x y => by rw [he x y]
  · simpa using (duration_pos h).le

/-- Uniform scalar estimate at every width, including singleton and
empty blocks and time trees of height zero. -/
theorem scalar_budget (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H r : ℕ) (hk : k ≤ 2 ^ r) : ScalarBudget I σ H k (scalarFactor H r) := by
  induction r generalizing k with
  | zero =>
    rw [show scalarFactor H 0 = 1 by simp [scalarFactor]]
    exact small_budget (by simpa using hk)
  | succ r ih =>
    by_cases hc : k ≤ 1
    · exact ScalarBudget.mono (small_budget hc) (scalarFactor_ge_one _ _)
    let p := k / 2
    let q := k - p
    have he : k = p + q := by unfold p q; omega
    have hp : p ≤ 2 ^ r := by unfold p; rw [pow_succ] at hk; omega
    have hq : q ≤ 2 ^ r := by unfold q p; rw [pow_succ] at hk; omega
    rw [he, scalarFactor_succ]
    refine ScalarBudget.mono (ScalarBudget.split (ih hp) (ih hq)
      (scalarFactor_ge_one _ _) (by omega)) ?_
    have hd : (p : ℝ) + q ≤ 2 ^ (r + 1) := by exact_mod_cast (show p + q ≤ 2 ^ (r + 1) by omega)
    have ho : 0 ≤ overhead H := zero_le_one.trans (overhead_ge_one H)
    have hs : 0 ≤ scalarFactor H r := zero_le_one.trans (scalarFactor_ge_one _ _)
    gcongr

/-- The exact full numerical product of a complete binary time tree. -/
theorem tree_product_dual {X : Type} [Fintype X] [DecidableEq X] {read : X → I → σ}
    (hr : Function.Injective read) {W : X → Slot H → UTrop k}
    (hw : LocalTree read W) (hk : k ≤ 2 ^ r) :
    HasDualOn read (fun x => node H (W x)) (k * (k * (duration H * scalarFactor H r))) := by
  apply rows_to_product
  intro i
  have hh := collect (fun x j => (node H (W x)).val i j)
    (fun j => (scalar_budget I σ H r hk hr le_rfl W hw (point i) (point j)).ofEq
      (fun x => point_point i (node H (W x)).val j))
  simpa using hh

/-- Identity padding costs less than a factor two in the square root. -/
lemma padding_bound (hn : 0 < n) : duration (Nat.clog 2 n) ≤ 2 * √(n : ℝ) := by
  have he : 2 ^ Nat.clog 2 n ≤ 4 * n := by
    by_cases h : 1 < n
    · have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      have hp := Nat.clog_pos (by decide : 1 < 2) h
      calc
        _ = 2 ^ (Nat.clog 2 n).pred * 2 := by
          rw [← pow_succ]
          exact congrArg (fun t : ℕ => 2 ^ t) (Nat.succ_pred_eq_of_pos hp).symm
        _ ≤ _ := by omega
    · have hn' : n = 1 := by omega
      rw [hn']
      decide
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast he

/-- A closed query bound with leading exponent r(r+1)/2 for r = ceil(log₂ k).
No cost recurrence, witness or promise is assumed. One query returns a
whole input matrix. -/
theorem quasipolynomial_upper (F : Finset (UTrop k)) (hn : 0 < n) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (32768 * (k : ℝ) ^ 2 * √(n : ℝ) *
        scalarFactor (Nat.clog 2 n) (Nat.clog 2 k)) := by
  refine le_min ?_ ?_
  · have hd : ∀ x y, id x = id y → product F n x = product F n y :=
      fun _ _ hxy => congrArg _ hxy
    have hr := qQueryOn_le_card hd (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Fintype.card_fin] at hr
    exact_mod_cast hr
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w : Program (Fin n → ↥F) k := List.ofFn fun i x => (x i).val
  have hl : w.length ≤ 2 ^ Nat.clog 2 n := by
    simpa [w] using Nat.le_pow_clog (by decide : 1 < 2) n
  have hw : ∀ l ∈ w, ∃ i, ∀ x y : Fin n → ↥F, x i = y i → l x = l y := by
    intro l h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨i, fun _ _ he => congrArg Subtype.val he⟩
  obtain ⟨W, hW, he⟩ := tree_of_program id _ w hl hw
  have ht := tree_product_dual Function.injective_id hW (Nat.le_pow_clog (by decide : 1 < 2) k)
  have hd := ht.ofEq (g := product F n) (fun x => by
    rw [he]
    simp [run, w, product, List.map_ofFn, Function.comp_def])
  have hs : 0 ≤ scalarFactor (Nat.clog 2 n) (Nat.clog 2 k) :=
    zero_le_one.trans (scalarFactor_ge_one _ _)
  have hu := duration_pos (Nat.clog 2 n)
  apply le_trans (qQueryOn_third_le_of_hasDualOn_hom hd (by positivity))
  have hmul := mul_le_mul_of_nonneg_right (padding_bound hn)
    (show 0 ≤ 16384 * (k : ℝ) ^ 2 * scalarFactor (Nat.clog 2 n) (Nat.clog 2 k) by positivity)
  linarith

end MonoidProduct.Tropical.LongProduct
