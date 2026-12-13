import MonoidProduct.Tropical.LongProduct.JointStep
import MonoidProduct.Tropical.LongProduct.Quasipolynomial
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# A quarter in the leading exponent for actual quantum queries

Write r and H for the binary ceilings of width and length. The scalar
factor is P(H)^r times the square root of 2 to the triangular number
r(r+1)/2. In particular its base-two logarithm is r(r+1)/4 plus
O(r log(2 + H)). Here each crossing time is a separate item.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Real
open scoped Classical

variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  {k n H r : ℕ} {R C : ℝ}

/-- Half the triangular number in the base-two exponent. -/
def jointFactor (H r : ℕ) : ℝ :=
  rowOverhead H ^ r * √((2 : ℝ) ^ (r * (r + 1) / 2))

/-- The scalar coefficient in the joint induction is at least one. -/
lemma jointFactor_ge_one (H r : ℕ) : 1 ≤ jointFactor H r :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (rowOverhead_ge_one H))
    (one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))

/-- One width step contributes the square root of the width envelope. -/
lemma jointFactor_succ (H r : ℕ) :
    jointFactor H (r + 1) = rowOverhead H * duration (r + 1) * jointFactor H r := by
  have he : (r + 1) * (r + 1 + 1) / 2 = (r + 1) + r * (r + 1) / 2 := by
    rw [show (r + 1) * (r + 1 + 1) = 2 * (r + 1) + r * (r + 1) by ring]
    omega
  unfold jointFactor duration
  rw [he, pow_succ (rowOverhead H) r, pow_add (2 : ℝ) (r + 1), sqrt_mul (by positivity)]
  ring

private lemma base_both (hk : k ≤ 1) (hr : 1 ≤ R) (hc : 1 ≤ C) : Both I σ H k R C := by
  have eq (M N : UTrop k) : M = N := by
    ext i j
    have h : i = j := Fin.ext (by omega)
    rw [h, M.isUtri.diag, N.isUtri.diag]
  have hr' : 0 < R := by linarith
  have hc' : 0 < C := by linarith
  constructor
  · intro X inst dec read hi h hh W hw u v
    have := duration_pos h
    apply HasDualOn.mono (c := 0)
    · exact hasDualOn_of_const _ fun x y => by rw [eq (node h (W x)) (node h (W y))]
    · positivity
  · intro X inst dec read h hi hh W hw u
    have := duration_pos h
    apply HasDualOn.mono (c := 0)
    · exact hasDualOn_of_const _ fun x y => by rw [eq (node h (W x)) (node h (W y))]
    · positivity

private lemma Both.enlarge {R' : ℝ} (h : Both I σ H k R C) (hr : R ≤ R') (hc : 1 ≤ C) :
    Both I σ H k R' C := by
  refine ⟨h.single, ?_⟩
  intro X inst dec read t hi ht W hw u
  exact (h.row hi ht W hw u).mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr (by linarith)) (duration_pos t).le)

/-- Simultaneous row and scalar bounds, proved by induction over the
number of width halvings. -/
theorem joint_budget (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H r : ℕ) (hk : k ≤ 2 ^ r) (ht : k ≤ 2 ^ H) :
    Both I σ H k (duration r) (jointFactor H r) := by
  induction r generalizing k with
  | zero =>
    exact base_both (by simpa using hk) (duration_one _) (jointFactor_ge_one _ _)
  | succ r ih =>
    by_cases hc : k ≤ 1
    · exact base_both hc (duration_one _) (jointFactor_ge_one _ _)
    let p := k / 2
    let q := k - p
    have he : k = p + q := by unfold p q; omega
    have hp : p ≤ 2 ^ r := by unfold p; rw [pow_succ] at hk; omega
    have hq : q ≤ 2 ^ r := by unfold q p; rw [pow_succ] at hk; omega
    have hq' : 0 < q := by unfold q p; omega
    have hl := (ih hp (by omega)).enlarge (duration_mono (Nat.le_succ r)) (jointFactor_ge_one _ _)
    have hr := (ih hq (by omega)).enlarge (duration_mono (Nat.le_succ r)) (jointFactor_ge_one _ _)
    have hR : √(q : ℝ) ≤ duration (r + 1) :=
      sqrt_le_sqrt (by exact_mod_cast (show q ≤ 2 ^ (r + 1) by omega))
    rw [he, jointFactor_succ]
    exact hl.split hr (duration_one _) (jointFactor_ge_one _ _) hq' (by omega) hR

/-- A full product as an actual dual certificate on an arbitrary finite
alphabet. Each row uses one public coordinate vector as its starting row. -/
theorem batched_product_dual (F : Finset (UTrop k)) (hn : 0 < n) (hkn : k ≤ n) :
    HasDualOn id (product F n) (k * (duration (Nat.clog 2 n) *
      (duration (Nat.clog 2 k) * jointFactor (Nat.clog 2 n) (Nat.clog 2 k)))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w : Program (Fin n → ↥F) k := List.ofFn fun i x => (x i).val
  have hl : w.length ≤ 2 ^ Nat.clog 2 n := by
    simpa [w] using Nat.le_pow_clog (by decide : 1 < 2) n
  have hw : ∀ l ∈ w, ∃ i, ∀ x y : Fin n → ↥F, x i = y i → l x = l y := by
    intro l h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨i, fun _ _ he => congrArg Subtype.val he⟩
  obtain ⟨W, hW, he⟩ := tree_of_program id _ w hl hw
  have hp (x : Fin n → ↥F) : node (Nat.clog 2 n) (W x) = product F n x := by
    rw [he]
    simp [run, w, product, List.map_ofFn, Function.comp_def]
  have ht := joint_budget (Fin n) ↥F (Nat.clog 2 n) (Nat.clog 2 k)
    (Nat.le_pow_clog (by decide : 1 < 2) k) (hkn.trans (Nat.le_pow_clog (by decide) n))
  apply rows_to_product
  intro i
  apply (ht.row Function.injective_id le_rfl W hW (point i)).ofEq
  intro x
  funext j
  rw [hp]
  exact point_point _ _ _

/-- Unconditional numerical query upper bound in the long-product regime.
Putting r = ceil(log₂ k), the explicit scalar coefficient has leading
power 2^(r(r+1)/4) and only a polynomial in log n at each width step. -/
theorem batched_upper (F : Finset (UTrop k)) (hk : 0 < k) (hkn : k ≤ n) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (65536 * (k : ℝ) * √(k : ℝ) * √(n : ℝ) *
        jointFactor (Nat.clog 2 n) (Nat.clog 2 k)) := by
  have hn : 0 < n := by omega
  refine le_min ((quasipolynomial_upper F hn).trans (min_le_left _ _)) ?_
  have ht := duration_pos (Nat.clog 2 n)
  have hr := duration_pos (Nat.clog 2 k)
  have hc := zero_le_one.trans (jointFactor_ge_one (Nat.clog 2 n) (Nat.clog 2 k))
  apply le_trans (qQueryOn_third_le_of_hasDualOn_hom
    (batched_product_dual F hn hkn) (by positivity))
  calc
    _ ≤ 16384 * (k * (2 * √(n : ℝ) * (2 * √(k : ℝ) *
        jointFactor (Nat.clog 2 n) (Nat.clog 2 k)))) := by
      gcongr
      · exact padding_bound hn
      · exact padding_bound hk
    _ = _ := by ring

end MonoidProduct.Tropical.LongProduct
