import MonoidProduct.Stock.ColoredPrimaryDefs
import MonoidProduct.Stock.ColoredGeometryLoss
import MonoidProduct.Stock.ContinuationBudget
import MonoidProduct.Stock.StochasticContinuation

/-!
# Physical child lengths and the continuation profile

These bridges specialize the normalized stochastic-weight estimates to actual
prefix and suffix words produced by a valid guarded erasure.
-/
namespace MonoidProduct.ColoredInversion

open scoped BigOperators
open StochasticWeights

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The induction profile, including its conventional zero value on empty words. -/
noncomputable def profile (B : ℝ) (x : CWord n V) : ℝ :=
  B * (10000 * Real.sqrt n - potential x / n)

/-- Physical lengths of the prefix and suffix left by an erasure. -/
def erasureLengths (l r : Fin (n + 1)) : Fin 2 → ℕ := ![l.val, n - r.val]

/-- The two actual child potentials in prefix-then-suffix order. -/
noncomputable def erasurePotentials (x : CWord n V) (l r : Fin (n + 1)) : Fin 2 → ℝ :=
  ![potential (subword x 0 l.val (by have := l.isLt; omega)),
    potential (subword x r.val n le_rfl)]

/-- The total remaining physical length. -/
def erasureRemaining (l r : Fin (n + 1)) : ℕ := ∑ i, erasureLengths l r i

/-- Removing the band subtracts exactly its length. -/
theorem erasureRemaining_eq (l r : Fin (n + 1)) (hlr : l.val ≤ r.val) :
    erasureRemaining l r = n - (r.val - l.val) := by
  simp only [erasureRemaining, erasureLengths, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have := r.isLt
  omega

/-- A proper interval always leaves at least one physical child. -/
theorem erasureRemaining_pos (l r : Fin (n + 1))
    (hproper : 0 < l.val ∨ r.val < n) : 0 < erasureRemaining l r := by
  simp only [erasureRemaining, erasureLengths, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  omega

/-- Each child's actual potential has its standard geometric range. -/
theorem erasurePotentials_bounds (x : CWord n V) (l r : Fin (n + 1)) (i : Fin 2) :
    0 ≤ erasurePotentials x l r i ∧ erasurePotentials x l r i ≤
      (erasureLengths l r i : ℝ) * Real.sqrt (erasureLengths l r i) := by
  fin_cases i
  · exact ⟨intervalPotential_nonneg _ 0 _, potential_le _⟩
  · exact ⟨intervalPotential_nonneg _ 0 _, potential_le _⟩

/-- Central-pivot contraction uses only structural support, even on erroneous proposals. -/
theorem central_erasure_child_upper (p : Fin n) (l r : Fin (n + 1))
    (hp : CentralPivot n p) (hl : l.val ≤ p.val) (hr : p.val < r.val) (i : Fin 2) :
    4 * erasureLengths l r i ≤ 3 * n := by
  unfold CentralPivot at hp
  fin_cases i
  · change 4 * l.val ≤ 3 * n
    omega
  · change 4 * (n - r.val) ≤ 3 * n
    omega

/-- A structurally supported small proposal has two children of quarter-parent length. -/
theorem central_erasure_child_lower (p : Fin n) (l r : Fin (n + 1))
    (hp : CentralPivot n p) (hl : l.val ≤ p.val) (hr : p.val < r.val)
    (hd : 8 * (r.val - l.val) ≤ n) (i : Fin 2) : n ≤ 4 * erasureLengths l r i := by
  unfold CentralPivot at hp
  fin_cases i
  · change n ≤ 4 * l.val
    omega
  · change n ≤ 4 * (n - r.val)
    omega

/-- A valid central-pivot erasure leaves each child at most three quarters of the parent. -/
theorem valid_erasure_child_upper (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (i : Fin 2) :
    4 * erasureLengths l r i ≤ 3 * n := by
  have hp := hv.1
  unfold CentralPivot at hp
  have hl := hv.2.1
  have hr := hv.2.2.1
  fin_cases i
  · change 4 * l.val ≤ 3 * n
    omega
  · change 4 * (n - r.val) ≤ 3 * n
    omega

/-- A small band leaves both children at least one quarter of the parent. -/
theorem valid_small_erasure_child_lower (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : 8 * (r.val - l.val) ≤ n) (i : Fin 2) :
    n ≤ 4 * erasureLengths l r i := by
  have hp := hv.1
  unfold CentralPivot at hp
  have hl := hv.2.1
  have hr := hv.2.2.1
  fin_cases i
  · change n ≤ 4 * l.val
    omega
  · change n ≤ 4 * (n - r.val)
    omega

/-- Both children are nonempty in the small-erasure case. -/
theorem valid_small_erasure_child_pos (hn : 0 < n) (x : CWord n V) (p : Fin n)
    (l r : Fin (n + 1)) (hv : PrimaryValid x (.erase p l r))
    (hd : 8 * (r.val - l.val) ≤ n) (i : Fin 2) : 0 < erasureLengths l r i := by
  have := valid_small_erasure_child_lower x p l r hv hd i
  omega

/-- Actual child potentials lose at most twice the erased length times parent root size. -/
theorem valid_erasure_potential_loss (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) :
    potential x - 2 * (r.val - l.val : ℕ) * Real.sqrt n ≤
      ∑ i, erasurePotentials x l r i := by
  have hh := guarded_child_potential_loss x hv.2.2.2.2.1
  simp only [erasurePotentials, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  linarith

/-- Disjoint child restriction never increases the total actual potential. -/
theorem erasurePotentials_sum_le (x : CWord n V) (l r : Fin (n + 1)) (hlr : l.val ≤ r.val) :
    (∑ i, erasurePotentials x l r i) ≤ potential x := by
  simpa only [erasurePotentials, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using
    child_potential_le x hlr (show r.val ≤ n by have := r.isLt; omega)

/-- The profile is nonnegative and bounded by its advertised root coefficient. -/
theorem profile_bounds (B : ℝ) (hB : 0 ≤ B) (x : CWord n V) :
    0 ≤ profile B x ∧ profile B x ≤ 10000 * B * Real.sqrt n := by
  have hp := intervalPotential_nonneg x 0 n
  change 0 ≤ potential x at hp
  have hdiv : potential x / n ≤ Real.sqrt n := by
    by_cases hn : n = 0
    · simp [hn]
    · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
        (by simpa only [mul_comm] using potential_le x)
  have hdiv0 : 0 ≤ potential x / n := div_nonneg hp (Nat.cast_nonneg _)
  unfold profile
  constructor
  · exact mul_nonneg hB (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
  · nlinarith [mul_nonneg hB hdiv0]

/-- The empty-word profile is exactly zero, using ordinary real division by zero. -/
@[simp] theorem profile_empty (B : ℝ) (x : CWord 0 V) : profile B x = 0 := by
  simp [profile]

/-- The physical profile agrees with the dimensionless form used in the scalar budget. -/
theorem profile_eq_normalized (B : ℝ) (x : CWord n V) (hn : 0 < n) :
    profile B x = B * Real.sqrt n *
      (10000 - potential x / ((n : ℝ) * Real.sqrt n)) := by
  unfold profile
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp

/-- Reading all records pays for every physical base case of length at most sixteen. -/
theorem profile_base_case (B : ℝ) (hB : 1 ≤ B) (x : CWord n V) (hn : n ≤ 16) :
    2 * (n : ℝ) ≤ profile B x := by
  by_cases hz : n = 0
  · subst n
    simp
  · rw [profile_eq_normalized B x (Nat.pos_of_ne_zero hz)]
    exact ContinuationBudget.base_case (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) hB
      (ContinuationBudget.normalized_potential_mem_unit x).2

/-- Three-quarter child contraction bounds the weighted potential denominators.
This estimate remains valid when the lower bound supplied by potential loss is negative. -/
theorem weighted_potential_lower {L S Φ d : ℝ} (lengths pots : Fin 2 → ℝ)
    (hL : 0 < L) (hS : 0 < S) (hSL : S ≤ L)
    (hlen : ∀ i, 0 < lengths i) (hupper : ∀ i, 4 * lengths i ≤ 3 * L)
    (hpot : ∀ i, 0 ≤ pots i) (hloss : Φ - 2 * d * Real.sqrt L ≤ ∑ i, pots i) :
    (8 / 7 : ℝ) * (Φ - 2 * d * Real.sqrt L) / L ≤
      ∑ i, pots i / (Real.sqrt S * Real.sqrt (lengths i)) := by
  have hterm (i : Fin 2) : (8 / 7 : ℝ) * pots i / L ≤
      pots i / (Real.sqrt S * Real.sqrt (lengths i)) := by
    have hroot : Real.sqrt (lengths i) ≤ (7 / 8 : ℝ) * Real.sqrt L := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hL.le]
      nlinarith [hupper i]
    have hden : Real.sqrt S * Real.sqrt (lengths i) ≤ (7 / 8 : ℝ) * L := by
      have hh := mul_le_mul (Real.sqrt_le_sqrt hSL) hroot
        (Real.sqrt_nonneg (lengths i)) (Real.sqrt_nonneg L)
      nlinarith [Real.sq_sqrt hL.le]
    apply (div_le_div_iff₀ hL (mul_pos (Real.sqrt_pos.mpr hS)
      (Real.sqrt_pos.mpr (hlen i)))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hden (hpot i)]
  calc
    _ ≤ (8 / 7 : ℝ) * (∑ i, pots i) / L := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hloss (by norm_num)) hL.le
    _ = ∑ i, (8 / 7 : ℝ) * pots i / L := by
      rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm i)

end MonoidProduct.ColoredInversion
