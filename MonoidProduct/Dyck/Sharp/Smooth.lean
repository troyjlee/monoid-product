import MonoidProduct.Dyck.Sharp.Tensor
import MonoidProduct.Dyck.Sharp.Slice
import MonoidProduct.Dyck.Sharp.Spread

set_option linter.style.header false

/-!
# Smooth Dyck witnesses

At every level, keep a normalized vector for every allowed half-balance.
Two half-words of prescribed balances combine by tensor product. Distinct
choices of the left balance give disjoint supports. An edge to the preceding
slice can lower either the left or the right balance by one, giving two
contributions controlled by the two overlap estimates.
-/

namespace MonoidProduct.DyckSharp
open Finset

noncomputable section

variable {n W r : ℕ} {E : ℝ} {u v : ℤ}

private structure Layer (W r : ℕ) (E : ℝ) (a : ℤ → Vec n) : Prop where
  nonneg : ∀ u ∈ window W, 0 ≤ a u
  unit : ∀ u ∈ window W, normSq (a u) = 1
  support : ∀ u ∈ window W, ∀ x, a u x ≠ 0 → totalBalance x = 2 * u ∧
    ∀ t, -(r : ℤ) ≤ prefixBalance x t ∧ prefixBalance x t ≤ r
  lower : ∀ u ∈ window W, u - 1 ∈ window W → E ≤ energy (a u) (a (u - 1))

private structure Weights (W : ℕ) (F : ℤ → ℤ → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ F u v
  support : ∀ u v, F u v ≠ 0 → v ∈ window W ∧ u - v ∈ window W
  unit : ∀ u ∈ window W, ∑ v ∈ window W, F u v ^ 2 = 1
  right : ∀ u ∈ window W, u - 1 ∈ window W →
    Real.exp (-2 / (W : ℝ) ^ 2) ≤ ∑ v ∈ window W, F u v * F (u - 1) v
  left : ∀ u ∈ window W, u - 1 ∈ window W →
    Real.exp (-2 / (W : ℝ) ^ 2) ≤ ∑ v ∈ window W, F u v * F (u - 1) (v - 1)

private lemma prefix_length (x : Word n) (t : ℕ) :
    -(n : ℤ) ≤ prefixBalance x t ∧ prefixBalance x t ≤ n := by
  suffices ∀ k ≤ n, -(k : ℤ) ≤ prefixBalance x k ∧ prefixBalance x k ≤ k by
    by_cases ht : n ≤ t
    · rw [prefixBalance_of_ge x ht]
      exact this n le_rfl
    · have := this t (by omega)
      omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have := ih (by omega)
    rw [prefixBalance_succ, stepAt_of_lt _ hk]
    rcases parenStep_eq_one_or (x ⟨k, hk⟩) with h | h <;> omega

private lemma norm_sum (s : Finset ℤ) (f : ℤ → Vec n)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, f i x ≠ 0 → f j x = 0) :
    normSq (∑ i ∈ s, f i) = ∑ i ∈ s, normSq (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [normSq]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, normSq_add, ih]
    · intro j hj k hk
      exact hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    · intro x hx
      rw [Finset.sum_apply]
      exact sum_eq_zero fun j hj => hd i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (by rintro rfl; contradiction) x hx

private lemma energy_sum (s : Finset ℤ) (f : ℤ → Vec n) (a : Vec n) :
    energy (∑ i ∈ s, f i) a = ∑ i ∈ s, energy (f i) a := by
  induction s using Finset.induction_on with
  | empty => simp [energy]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, energy_add_left, ih]

private def piece (F : ℤ → ℤ → ℝ) (a : ℤ → Vec n) (u v : ℤ) : Vec (n + n) :=
  F u v • tensor (a v) (a (u - v))

private def combine (W : ℕ) (F : ℤ → ℤ → ℝ) (a : ℤ → Vec n) (u : ℤ) : Vec (n + n) :=
  ∑ v ∈ window W, piece F a u v

variable {F : ℤ → ℤ → ℝ} {a : ℤ → Vec n}

private lemma piece_nonneg (hF : Weights W F) (ha : Layer W r E a) (u v : ℤ) :
    0 ≤ piece F a u v := by
  by_cases h : F u v = 0
  · simp [piece, h]
  obtain ⟨hv, hw⟩ := hF.support _ _ h
  exact smul_nonneg (hF.nonneg _ _) (tensor_nonneg (ha.nonneg _ hv) (ha.nonneg _ hw))

private lemma piece_support (hF : Weights W F) {x y : Word n}
    (h : piece F a u v (wordAppend x y) ≠ 0) :
    v ∈ window W ∧ a v x ≠ 0 ∧ u - v ∈ window W ∧ a (u - v) y ≠ 0 := by
  simp only [piece, Pi.smul_apply, smul_eq_mul, tensor_apply, mul_ne_zero_iff] at h
  obtain ⟨hv, hw⟩ := hF.support _ _ h.1
  exact ⟨hv, h.2.1, hw, h.2.2⟩

private lemma combine_unit (hF : Weights W F) (ha : Layer W r E a) (hu : u ∈ window W) :
    normSq (combine W F a u) = 1 := by
  unfold combine
  rw [norm_sum, ← hF.unit u hu]
  · apply sum_congr rfl
    intro v _
    by_cases h : F u v = 0
    · simp [piece, h, normSq]
    obtain ⟨hv, hw⟩ := hF.support _ _ h
    rw [piece, normSq_smul, normSq_tensor, ha.unit _ hv, ha.unit _ hw, one_mul, mul_one]
  · intro v hv w hw hne z hz
    obtain ⟨x, y, rfl⟩ := split_word z
    by_contra hz'
    have h₁ := (ha.support _ hv x (piece_support hF hz).2.1).1
    have h₂ := (ha.support _ hw x (piece_support hF hz').2.1).1
    omega

private lemma combine_support (hF : Weights W F) (ha : Layer W r E a)
    (z : Word (n + n)) (hz : combine W F a u z ≠ 0) :
    totalBalance z = 2 * u ∧ ∀ t, -((r + 4 * W : ℕ) : ℤ) ≤ prefixBalance z t ∧
      prefixBalance z t ≤ ((r + 4 * W : ℕ) : ℤ) := by
  obtain ⟨x, y, rfl⟩ := split_word z
  rw [combine, Finset.sum_apply] at hz
  obtain ⟨v, _, hv⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨hl, hx, hr, hy⟩ := piece_support hF hv
  obtain ⟨htx, hpx⟩ := ha.support _ hl x hx
  obtain ⟨hty, hpy⟩ := ha.support _ hr y hy
  refine ⟨by rw [totalBalance_wordAppend]; omega, fun t => ?_⟩
  by_cases ht : t ≤ n
  · rw [prefixBalance_wordAppend_left _ _ ht]
    have := hpx t
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, t = n + k := ⟨t - n, by omega⟩
    rw [prefixBalance_wordAppend_right]
    simp only [window, mem_Icc] at hl
    have := hpy k
    omega

private lemma select_two (s : Finset ℤ) (f : ℤ → ℝ) (h : ∀ i ∈ s, 0 ≤ f i)
    {A B : ℝ} (hA : A ≠ 0 → v - 1 ∈ s ∧ A ≤ f (v - 1))
    (hB : B ≠ 0 → v ∈ s ∧ B ≤ f v) : A + B ≤ ∑ i ∈ s, f i := by
  by_cases h₁ : A = 0
  · rw [h₁, zero_add]
    by_cases h₂ : B = 0
    · rw [h₂]
      exact sum_nonneg h
    · exact (hB h₂).2.trans (single_le_sum h (hB h₂).1)
  by_cases h₂ : B = 0
  · rw [h₂, add_zero]
    exact (hA h₁).2.trans (single_le_sum h (hA h₁).1)
  refine (add_le_add (hA h₁).2 (hB h₂).2).trans ?_
  rw [← sum_pair (by omega : v - 1 ≠ v)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => h i hi)
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact (hA h₁).1
  · exact (hB h₂).1

private lemma row_lower (hF : Weights W F) (ha : Layer W r E a) (u v : ℤ) :
    F u v * F (u - 1) (v - 1) * E + F u v * F (u - 1) v * E ≤
      energy (piece F a u v) (combine W F a (u - 1)) := by
  rw [energy_comm, combine, energy_sum]
  simp_rw [energy_comm _ (piece F a u v)]
  refine select_two (v := v) _ _ (fun w _ =>
    energy_nonneg (piece_nonneg hF ha _ _) (piece_nonneg hF ha _ _)) ?_ ?_
  · intro h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1
    obtain ⟨hv, hw⟩ := hF.support _ _ h₁
    have hv' := (hF.support _ _ h₂).1
    refine ⟨hv', ?_⟩
    rw [piece, piece, energy_smul_left, energy_smul_right, ← mul_assoc, energy_tensor,
      show u - 1 - (v - 1) = u - v by ring, dot_self, ha.unit _ hw, mul_one]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (ha.lower _ hv hv') (mul_nonneg
        (dot_nonneg (ha.nonneg _ hv) (ha.nonneg _ hv'))
        (energy_nonneg (ha.nonneg _ hw) (ha.nonneg _ hw))))
      (mul_nonneg (hF.nonneg _ _) (hF.nonneg _ _))
  · intro h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1
    obtain ⟨hv, hw⟩ := hF.support _ _ h₁
    have hw' := (hF.support _ _ h₂).2
    rw [show u - 1 - v = u - v - 1 by ring] at hw'
    refine ⟨hv, ?_⟩
    rw [piece, piece, energy_smul_left, energy_smul_right, ← mul_assoc, energy_tensor,
      show u - 1 - v = u - v - 1 by ring, dot_self, ha.unit _ hv, one_mul]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_of_le (mul_nonneg
        (energy_nonneg (ha.nonneg _ hv) (ha.nonneg _ hv))
        (dot_nonneg (ha.nonneg _ hw) (ha.nonneg _ hw'))) (ha.lower _ hw hw'))
      (mul_nonneg (hF.nonneg _ _) (hF.nonneg _ _))

private lemma next_layer (hF : Weights W F) (ha : Layer W r E a) (he : 0 ≤ E) :
    Layer W (r + 4 * W) (2 * Real.exp (-2 / (W : ℝ) ^ 2) * E) (combine W F a) := by
  refine ⟨?_, fun _ => combine_unit hF ha, fun _ _ => combine_support hF ha, ?_⟩
  · intro u _ z
    rw [combine, Finset.sum_apply]
    exact sum_nonneg fun _ _ => piece_nonneg hF ha _ _ z
  intro u hu hu'
  rw [combine, energy_sum, two_mul, add_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (hF.left u hu hu') he)
    (mul_le_mul_of_nonneg_right (hF.right u hu hu') he)) ?_
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => row_lower hF ha _ _

private lemma layers (W l : ℕ) (hW : 1 ≤ W) :
    ∃ a : ℤ → Vec (8 * W * 2 ^ l), Layer W (4 * W * (l + 2))
      (2 * (W : ℝ) * 2 ^ l * Real.exp (-2 * (l : ℝ) / (W : ℝ) ^ 2)) a := by
  induction l with
  | zero =>
    rw [show 8 * W * 2 ^ 0 = 8 * W by simp]
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
    rw [show 4 * W * (0 + 2) = 8 * W by ring]
    obtain ⟨a, hp, hn, ht, he⟩ := slice_base W hW
    exact ⟨a, hp, hn, fun u hu x hx => ⟨ht u hu x hx, prefix_length x⟩, he⟩
  | succ l ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨F, hp, hs, hn, hr, hl⟩ := spread W hW
    have hF : Weights W F := ⟨hp, hs, hn, hr, hl⟩
    have hlen : 8 * W * 2 ^ (l + 1) = 8 * W * 2 ^ l + 8 * W * 2 ^ l := by ring
    have hradius : 4 * W * (l + 1 + 2) = 4 * W * (l + 2) + 4 * W := by ring
    have hcost : 2 * (W : ℝ) * 2 ^ (l + 1) * Real.exp (-2 * ((l + 1 : ℕ) : ℝ) / (W : ℝ) ^ 2) =
        2 * Real.exp (-2 / (W : ℝ) ^ 2) *
          (2 * (W : ℝ) * 2 ^ l * Real.exp (-2 * (l : ℝ) / (W : ℝ) ^ 2)) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div, Real.exp_add]
      ring
    rw [hlen, hradius, hcost]
    exact ⟨_, next_layer hF ha (by positivity)⟩

/-- The root pair of the smooth construction at depth `l`. Its prefix radius
grows linearly in the depth, while its energy loses at most a factor
`exp(-2/W²)` relative to length at each level. -/
theorem smooth (W l : ℕ) (hW : 2 ≤ W) :
    Smooth (8 * W * 2 ^ l) (4 * W * (l + 2))
      (2 * (W : ℝ) * 2 ^ l * Real.exp (-2 * (l : ℝ) / (W : ℝ) ^ 2)) := by
  obtain ⟨a, ha⟩ := layers W l (by omega)
  have h0 : (0 : ℤ) ∈ window W := by simp [window]
  have h1 : (0 - 1 : ℤ) ∈ window W := by simp only [window, mem_Icc]; omega
  refine ⟨a 0, a (0 - 1), ha.nonneg _ h0, ha.nonneg _ h1, ha.unit _ h0, ha.unit _ h1,
    ?_, ?_, ha.lower _ h0 h1⟩
  · intro x hx
    simpa using ha.support _ h0 x hx
  · intro x hx
    norm_num [(ha.support _ h1 x hx).1]

end
end MonoidProduct.DyckSharp
