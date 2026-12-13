import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A product kernel for quantum combinatorial group testing

We use the zero-hit and one-hit parts of Belovs' dual (arXiv:1311.6777,
Section 3). The unmarked coordinates have a unit two-vector. On a marked
coordinate the subset query is forced either off or on. Summing over the
whole query cube then factors as a product of two-dimensional overlaps.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct.GroupTesting
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The subset oracle for an unknown vector of bits. -/
def hit (A S : ι → Bool) : Bool := decide (∃ i, A i = true ∧ S i = true)

/-- Two unmarked amplitudes, with a change of variable to remove the endpoint singularity. -/
def off (z : ℝ) := 1 - z ^ 2

/-- Amplitude for including an unmarked coordinate in a subset query. -/
def onAmp (z : ℝ) := z * √(max 1 (2 - z ^ 2))

private def bit (z : ℝ) (a f b : Bool) : ℝ :=
  if a then (if f = b then 1 else 0) else (if b then onAmp z else off z)

private def forced (p : Option ι) (i : ι) := decide (p = some i)

private def state (z : ℝ) (A : ι → Bool) (p : Option ι) (S : ι → Bool) : ℝ :=
  ∏ i, bit z (A i) (forced p i) (S i)

private def base (z : ℝ) (A S : ι → Bool) := state z A none S

private def single (z : ℝ) (A S : ι → Bool) :=
  ∑ i ∈ univ.filter (fun i => A i = true), state z A (some i) S

private lemma unit_bit {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    off z * off z + onAmp z * onAmp z = 1 := by
  have h : 1 ≤ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
  unfold off onAmp
  rw [max_eq_right h, mul_mul_mul_comm z _ z _, mul_self_sqrt (by linarith)]
  ring

private lemma overlap (z : ℝ) (A B : ι → Bool) (p q : Option ι) :
    (∑ S, state z A p S * state z B q S) =
      ∏ i, ∑ b : Bool, bit z (A i) (forced p i) b * bit z (B i) (forced q i) b := by
  rw [Fintype.prod_sum]
  simp only [state, prod_mul_distrib]

private lemma same_state {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (A : ι → Bool) (p : Option ι) :
    (∑ S, state z A p S * state z A p S) = 1 := by
  rw [overlap]
  apply prod_eq_one
  intro i _
  have hu := unit_bit hz
  rw [Fintype.sum_bool]
  cases A i <;> cases forced p i <;> simp [bit, add_comm, hu]

private lemma ortho_state (z : ℝ) (A : ι → Bool) {i j : ι} (hi : A i = true)
    (hij : i ≠ j) :
    (∑ S, state z A (some i) S * state z A (some j) S) = 0 := by
  rw [overlap]
  exact prod_eq_zero (mem_univ i) (by simp [bit, hi, forced, Ne.symm hij])

private lemma single_norm {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (A : ι → Bool) :
    (∑ S, single z A S * single z A S) =
      ((univ.filter fun i => A i = true).card : ℝ) := by
  unfold single
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  rw [← nsmul_one (A := ℝ) (univ.filter fun i => A i = true).card, ← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, sum_eq_single i]
  · exact same_state hz _ _
  · exact fun j hj hji => ortho_state z A (mem_filter.mp hj).2 hji
  · exact fun h => (h hi).elim

private lemma base_hit (z : ℝ) (A S : ι → Bool) (h : hit A S = true) :
    base z A S = 0 := by
  obtain ⟨i, hi, hS⟩ := of_decide_eq_true h
  exact prod_eq_zero (mem_univ i) (by simp [bit, hi, hS, forced])

private lemma single_miss (z : ℝ) (A S : ι → Bool) (h : hit A S = false) :
    single z A S = 0 := by
  apply sum_eq_zero
  intro i hi
  have ha := (mem_filter.mp hi).2
  have hs : S i = false := Bool.eq_false_iff.mpr fun hb =>
    (of_decide_eq_false h) ⟨i,ha,hb⟩
  exact prod_eq_zero (mem_univ i) (by simp [bit, ha, hs, forced])

/-- Hamming distance between two possible hidden vectors. -/
def distance (A B : ι → Bool) := (univ.filter fun i => A i ≠ B i).card

private lemma mixed {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (A B : ι → Bool) (i : ι) (hi : B i = true) :
    (∑ S, base z A S * state z B (some i) S) =
      if A i = true then 0 else onAmp z * off z ^ (distance A B - 1) := by
  unfold base
  rw [overlap]
  split_ifs with ha
  · exact prod_eq_zero (mem_univ i) (by simp [bit, ha, hi, forced])
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [bit, ha, hi, forced]
  have hm : i ∈ univ.filter (fun j => A j ≠ B j) := by simp [ha, hi]
  unfold distance
  rw [← card_erase_of_mem hm, ← filter_erase, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro j hj
  have hji := (mem_erase.mp hj).1
  have hu := unit_bit hz
  cases A j <;> cases B j <;> simp [bit, forced, Ne.symm hji, add_comm, hu]

private lemma cross {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (A B : ι → Bool) :
    (∑ S, (base z A S * single z B S + single z A S * base z B S)) =
      (distance A B : ℝ) * onAmp z * off z ^ (distance A B - 1) := by
  have dir (A B : ι → Bool) :
      (∑ S, base z A S * single z B S) =
      ∑ i, if B i = true then
        (if A i = true then 0 else onAmp z * off z ^ (distance A B - 1)) else 0 := by
    simp only [single, mul_sum]
    rw [sum_comm, ← sum_filter]
    exact sum_congr rfl fun i hi => mixed hz A B i (mem_filter.mp hi).2
  have hd : distance B A = distance A B := by simp [distance, ne_comm]
  simp_rw [mul_comm (single z A _), sum_add_distrib, dir, hd]
  rw [← sum_add_distrib, show (distance A B : ℝ) =
      ∑ i, if A i ≠ B i then (1 : ℝ) else 0 by rw [sum_boole]; rfl, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  cases A i <;> cases B i <;> simp

/-- The multiplier used to balance the zero- and one-hit terms. -/
def radius (ι : Type) [Fintype ι] : ℝ := √(Fintype.card ι : ℝ)

private def amp (z : ℝ) (A S : ι → Bool) := radius ι * base z A S + single z A S

private def denom (z : ℝ) := √(max 1 (2 - z ^ 2))

private lemma denom_ge (z : ℝ) : 1 ≤ denom z :=
  Real.one_le_sqrt.mpr (le_max_left _ _)

private lemma denom_pos (z : ℝ) : 0 < denom z := by linarith [denom_ge z]

/-- The integrand of the Gram matrix for subset S. -/
def kernel (S A B : ι → Bool) (z : ℝ) :=
  2 / (radius ι * denom z) * (amp z A S * amp z B S)

/-- The pointwise Gram kernel is symmetric. -/
lemma kernel_symm (S A B : ι → Bool) (z : ℝ) :
    kernel S A B z = kernel S B A z := by unfold kernel; rw [mul_comm (amp z A S)]

/-- The kernel has a nonnegative quadratic form before integration. -/
lemma kernel_psd (S : ι → Bool) (z : ℝ) (v : (ι → Bool) → ℝ) :
    0 ≤ ∑ A, ∑ B, v A * (kernel S A B z * v B) := by
  have hr : 0 ≤ radius ι := sqrt_nonneg _
  have hd := denom_pos z
  have he : (∑ A, ∑ B, v A * (kernel S A B z * v B)) =
      2 / (radius ι * denom z) * (∑ A, v A * amp z A S) ^ 2 := by
    simp only [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro B _
    unfold kernel
    ring
  rw [he]
  positivity

variable [Nonempty ι]

private lemma radius_pos : 0 < radius ι := by unfold radius; positivity

/-- The change of variable gives continuity even at the endpoints. -/
lemma kernel_continuous (S A B : ι → Bool) : Continuous (kernel S A B) := by
  have hb (a f b : Bool) : Continuous (fun z => bit z a f b) := by
    unfold bit off onAmp
    split_ifs <;> fun_prop
  have hs (A : ι → Bool) (p : Option ι) : Continuous (fun z => state z A p S) :=
    continuous_finsetProd _ fun _ _ => hb _ _ _
  have ha (A : ι → Bool) : Continuous (fun z => amp z A S) :=
    (continuous_const.mul (hs A none)).add (continuous_finsetSum _ fun _ _ => hs A _)
  have hd : Continuous denom := by unfold denom; fun_prop
  exact (continuous_const.div (continuous_const.mul hd)
    (fun z => (mul_pos (radius_pos (ι := ι)) (denom_pos z)).ne')).mul ((ha A).mul (ha B))

/-- The sum over subset queries of each diagonal is at most four radii. -/
lemma kernel_cost (A : ι → Bool) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S, kernel S A A z ≤ 4 * radius ι := by
  have hr := radius_pos (ι := ι)
  have hd := denom_pos z
  have e (S : ι → Bool) : amp z A S * amp z A S =
      radius ι ^ 2 * (base z A S * base z A S) + single z A S * single z A S := by
    unfold amp
    cases h : hit A S
    · rw [single_miss _ _ _ h]; ring
    · rw [base_hit _ _ _ h]; ring
  simp only [kernel, e, ← mul_sum, sum_add_distrib]
  rw [show (∑ S, base z A S * base z A S) = 1 from same_state hz A none, single_norm hz A]
  have hn : ((univ.filter fun i => A i = true).card : ℝ) ≤ radius ι ^ 2 := by
    rw [radius, sq_sqrt (by positivity)]
    exact_mod_cast card_le_univ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hr hd)]
  nlinarith [mul_le_mul_of_nonneg_left (denom_ge z) (sq_nonneg (radius ι))]

/-- Only the two cross terms survive the query mask. -/
lemma kernel_mask (A B : ι → Bool) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∑ S, if hit A S = hit B S then 0 else kernel S A B z) =
      (distance A B : ℝ) * (2 * z) * off z ^ (distance A B - 1) := by
  have hr := radius_pos (ι := ι)
  have hd := denom_pos z
  have e (S : ι → Bool) : (if hit A S = hit B S then 0 else kernel S A B z) =
      2 / (radius ι * denom z) * radius ι *
      (base z A S * single z B S + single z A S * base z B S) := by
    unfold kernel amp
    cases hA : hit A S <;> cases hB : hit B S <;>
      first | rw [base_hit _ _ _ hA] | rw [single_miss _ _ _ hA]
    all_goals first | rw [base_hit _ _ _ hB] | rw [single_miss _ _ _ hB]
    all_goals simp <;> ring
  simp_rw [e, ← mul_sum, cross hz]
  change 2 / (radius ι * denom z) * radius ι *
    ((distance A B : ℝ) * (z * denom z) * _) = _
  field_simp

/-- Distinct hidden vectors have positive Hamming distance. -/
lemma distance_ne {A B : ι → Bool} (hne : A ≠ B) : distance A B ≠ 0 := by
  by_contra h
  apply hne
  funext i
  by_contra hi
  exact (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩).ne' h

end MonoidProduct.Tropical.LongProduct.GroupTesting
