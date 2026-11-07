import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Finite independent one-coordinate-per-block masks

A mask is a function `Fin k → Fin b`, distributed uniformly over the finite
function space. Thus block choices are genuinely independent. The exact
averaging identities below apply to arbitrary site weights, including outgoing
sentinel-gap volumes, and need no conditioning on a successful mask.
-/

namespace MonoidProduct.M2
open scoped BigOperators

/-- One public eligible offset in each of `k` blocks of size `b`. -/
abbrev StratifiedMask (k b : ℕ) := Fin k → Fin b

/-- A physical site represented by its block and within-block offset. -/
abbrev StratifiedSite (k b : ℕ) := Fin k × Fin b

/-- The uniform average over all independently chosen block offsets. -/
noncomputable def stratifiedAverage {k b : ℕ} (f : StratifiedMask k b → ℝ) : ℝ :=
  𝔼 σ, f σ

/-- A site's inclusion in the mask is determined by its block's chosen offset. -/
def StratifiedMask.Selects {k b : ℕ} (σ : StratifiedMask k b) (e : StratifiedSite k b) : Prop :=
  σ e.1 = e.2

instance {k b : ℕ} (σ : StratifiedMask k b) (e : StratifiedSite k b) :
    Decidable (σ.Selects e) := inferInstanceAs (Decidable (σ e.1 = e.2))

/-- The sum of site weights selected by a mask. -/
noncomputable def stratifiedWeight {k b : ℕ} (d : Fin k → Fin b → ℝ)
    (σ : StratifiedMask k b) : ℝ := ∑ i, d i (σ i)

/-- Uniform mask averages preserve pointwise inequalities. -/
theorem stratifiedAverage_mono {k b : ℕ} {f g : StratifiedMask k b → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : stratifiedAverage f ≤ stratifiedAverage g :=
  Finset.expect_le_expect (fun σ _ => h σ)

/-- Averages of nonnegative mask costs are nonnegative. -/
theorem stratifiedAverage_nonneg {k b : ℕ} {f : StratifiedMask k b → ℝ}
    (h : ∀ σ, 0 ≤ f σ) : 0 ≤ stratifiedAverage f :=
  Finset.expect_nonneg (fun σ _ => h σ)

/-- Uniform averaging commutes with a finite sum of mask costs. -/
theorem stratifiedAverage_sum {k b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → StratifiedMask k b → ℝ) :
    stratifiedAverage (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, stratifiedAverage (f i) :=
  Finset.expect_sum_comm _ _ _

/-- Uniform averaging commutes with differences. -/
theorem stratifiedAverage_sub {k b : ℕ} (f g : StratifiedMask k b → ℝ) :
    stratifiedAverage (fun σ => f σ - g σ) = stratifiedAverage f - stratifiedAverage g :=
  Finset.expect_sub_distrib _ _ _

/-- Uniform averaging commutes with constant real factors. -/
theorem stratifiedAverage_mul {k b : ℕ} (c : ℝ) (f : StratifiedMask k b → ℝ) :
    stratifiedAverage (fun σ => c * f σ) = c * stratifiedAverage f :=
  (Finset.mul_expect _ _ _).symm

/-- Averaging a constant over the nonempty mask space preserves it. -/
theorem stratifiedAverage_const {k b : ℕ} (hb : 0 < b) (c : ℝ) :
    stratifiedAverage (fun _ : StratifiedMask k b => c) = c := by
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  exact Fintype.expect_const c

/-- Uniform averaging commutes with sums of two costs. -/
theorem stratifiedAverage_add {k b : ℕ} (f g : StratifiedMask k b → ℝ) :
    stratifiedAverage (fun σ => f σ + g σ) = stratifiedAverage f + stratifiedAverage g :=
  Finset.expect_add_distrib _ _ _

/-- Each coordinate of a uniformly sampled function is itself uniform. -/
theorem uniform_function_average_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [Nonempty β] (i : α) (g : β → ℝ) :
    (𝔼 σ : α → β, g (σ i)) = 𝔼 v : β, g v := by
  classical
  have he := Fintype.expect_equiv (Equiv.funSplitAt i β)
    (fun σ : α → β => g (σ i))
    (fun p : β × ({j : α // j ≠ i} → β) => g p.1) (fun _ => rfl)
  rw [he, ← Finset.univ_product_univ, Finset.expect_product]
  simp

/-- Two distinct coordinates of a uniform finite function are independent. -/
theorem uniform_function_average_pair {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [Nonempty β] (i j : α) (hji : j ≠ i) (g : β → β → ℝ) :
    (𝔼 σ : α → β, g (σ i) (σ j)) = 𝔼 v : β, 𝔼 w : β, g v w := by
  classical
  have he := Fintype.expect_equiv (Equiv.funSplitAt i β)
    (fun σ : α → β => g (σ i) (σ j))
    (fun p : β × ({j : α // j ≠ i} → β) => g p.1 (p.2 ⟨j, hji⟩))
    (fun _ => rfl)
  rw [he, ← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro v _
  exact uniform_function_average_apply (α := {j : α // j ≠ i}) ⟨j, hji⟩ (g v)

/-- Every physical site is selected with probability exactly `1/b`. -/
theorem stratified_select_probability {k b : ℕ} (hb : 0 < b) (e : StratifiedSite k b) :
    stratifiedAverage (fun σ => if σ.Selects e then 1 else 0) = 1 / (b : ℝ) := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  change (𝔼 σ : Fin k → Fin b, if σ e.1 = e.2 then (1 : ℝ) else 0) = _
  rw [uniform_function_average_apply e.1 (fun v => if v = e.2 then 1 else 0),
    Fintype.expect_eq_sum_div_card]
  simp

/-- Distinct sites in different blocks have joint inclusion probability `1/b²`. -/
theorem stratified_pair_probability {k b : ℕ} (hb : 0 < b)
    (e f : StratifiedSite k b) (hblocks : f.1 ≠ e.1) :
    stratifiedAverage (fun σ => if σ.Selects e ∧ σ.Selects f then 1 else 0) =
      1 / (b : ℝ) ^ 2 := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  change (𝔼 σ : Fin k → Fin b, if σ e.1 = e.2 ∧ σ f.1 = f.2 then (1 : ℝ) else 0) = _
  rw [uniform_function_average_pair e.1 f.1 hblocks
    (fun v w => if v = e.2 ∧ w = f.2 then 1 else 0)]
  simp_rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_div]
  have he : (∑ x : Fin b, ∑ y : Fin b, if x = e.2 ∧ y = f.2 then (1 : ℝ) else 0) = 1 := by
    simp [ite_and]
  rw [he]
  ring

/-- Distinct sites always have joint inclusion probability at most `1/b²`;
two sites from the same block cannot both be selected. -/
theorem stratified_pair_probability_le {k b : ℕ} (hb : 0 < b)
    (e f : StratifiedSite k b) (hne : f ≠ e) :
    stratifiedAverage (fun σ => if σ.Selects e ∧ σ.Selects f then 1 else 0) ≤
      1 / (b : ℝ) ^ 2 := by
  classical
  by_cases hi : f.1 = e.1
  · have hn : f.2 ≠ e.2 := by
      intro h
      exact hne (Prod.ext hi h)
    have hzero (σ : StratifiedMask k b) : ¬ (σ.Selects e ∧ σ.Selects f) := by
      intro ⟨he, hf⟩
      apply hn
      unfold StratifiedMask.Selects at he hf
      rw [hi] at hf
      exact hf.symm.trans he
    simp only [hzero, ite_false, stratifiedAverage, Finset.expect_const_zero]
    positivity
  · exact (stratified_pair_probability hb e f hi).le

/-- The expected selected weight is exactly one `b`-th of the total site weight. -/
theorem stratified_average_weight {k b : ℕ} (hb : 0 < b) (d : Fin k → Fin b → ℝ) :
    stratifiedAverage (stratifiedWeight d) = (∑ i, ∑ j, d i j) / (b : ℝ) := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  unfold stratifiedAverage stratifiedWeight
  rw [Finset.expect_sum_comm]
  simp_rw [uniform_function_average_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  exact (Finset.sum_div _ _ _).symm

/-- Nonnegative outgoing-gap weights with total at most padded length `bk`
have expected eligible volume at most the public number of blocks `k`. -/
theorem stratified_average_weight_le_blocks {k b : ℕ} (hb : 0 < b)
    (d : Fin k → Fin b → ℝ) (hd : (∑ i, ∑ j, d i j) ≤ (b : ℝ) * k) :
    stratifiedAverage (stratifiedWeight d) ≤ (k : ℝ) := by
  rw [stratified_average_weight hb d]
  apply (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2
  simpa only [mul_comm] using hd

/-- The reset count selected by a mask is a sum of per-block Bernoulli variables. -/
noncomputable def stratifiedResetCount {k b : ℕ} (R : Finset (StratifiedSite k b))
    (σ : StratifiedMask k b) : ℕ :=
  (R.filter fun e => σ.Selects e).card

/-- The selected reset count is the sum of the individual reset indicators. -/
theorem stratifiedResetCount_eq_sum {k b : ℕ}
    (R : Finset (StratifiedSite k b)) (σ : StratifiedMask k b) :
    (stratifiedResetCount R σ : ℝ) = ∑ e ∈ R, if σ.Selects e then (1 : ℝ) else 0 := by
  classical
  simp only [stratifiedResetCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- The expected number of eligible resets is exactly the total reset count
`m` divided by block size `b`, including multiple reset starts within a block. -/
theorem stratified_average_resetCount {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) :
    stratifiedAverage (fun σ => (stratifiedResetCount R σ : ℝ)) = R.card / (b : ℝ) := by
  classical
  have he (σ : StratifiedMask k b) : (stratifiedResetCount R σ : ℝ) =
      ∑ e ∈ R, if σ.Selects e then (1 : ℝ) else 0 := by
    simp only [stratifiedResetCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [he]
  unfold stratifiedAverage
  rw [Finset.expect_sum_comm]
  change (∑ e ∈ R, stratifiedAverage (fun σ => if σ.Selects e then 1 else 0)) = _
  simp_rw [stratified_select_probability hb]
  simp [div_eq_mul_inv]

end MonoidProduct.M2
