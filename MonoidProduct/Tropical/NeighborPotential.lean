import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option linter.style.header false

/-!
# Neighbor-aware hidden-block OR: exact path and load lemmas

These are elementary foundations for the neighbor-aware construction in
`constant.tex`. `pathFlag_erase` proves the graph-path decomposition, without
introducing an edge across the erased vertex. The potential bounds charge a
neighbor at its own mass. This file does not construct the hidden-block locator,
clean factors, or reciprocal-weight adversary induction.
-/

namespace MonoidProduct.Tropical.NeighborPotential

open scoped BigOperators

/-- A path host consists of vertices in `[lo, hi)` and edges `(i,i+1)` whose
both endpoints lie in that host. The two Boolean flags are represented as Props. -/
def pathFlag (lo hi : ℕ) (v e : ℕ → Prop) : Prop :=
  (∃ i, lo ≤ i ∧ i < hi ∧ v i) ∨ (∃ i, lo ≤ i ∧ i + 1 < hi ∧ e i)

/-- Erasing one vertex splits the path into two independent induced subpaths.
The removed vertex and its existing incident edges are explicitly tested. -/
theorem pathFlag_split {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p < hi)
    (v e : ℕ → Prop) :
    pathFlag lo hi v e ↔
      pathFlag lo p v e ∨ v p ∨ (lo < p ∧ e (p - 1)) ∨
        (p + 1 < hi ∧ e p) ∨ pathFlag (p + 1) hi v e := by
  constructor
  · rintro (⟨i, hlo, hhi, hv⟩ | ⟨i, hlo, hhi, he⟩)
    · rcases lt_trichotomy i p with hip | rfl | hpi
      · exact Or.inl (Or.inl ⟨i, hlo, hip, hv⟩)
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, hhi, hv⟩))))
    · by_cases hil : i + 1 < p
      · exact Or.inl (Or.inr ⟨i, hlo, hil, he⟩)
      · by_cases hip : i + 1 = p
        · have hi : i = p - 1 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, hi ▸ he⟩))
        · by_cases hie : i = p
          · subst i
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hhi, he⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨i, by omega, hhi, he⟩))))
  · rintro (hl | hv | ⟨hp, he⟩ | ⟨hp, he⟩ | hr)
    · rcases hl with ⟨i, hlo, hhi, hv⟩ | ⟨i, hlo, hhi, he⟩
      · exact Or.inl ⟨i, hlo, by omega, hv⟩
      · exact Or.inr ⟨i, hlo, by omega, he⟩
    · exact Or.inl ⟨p, hlp, hph, hv⟩
    · exact Or.inr ⟨p - 1, by omega, by omega, he⟩
    · exact Or.inr ⟨p, hlp, hp, he⟩
    · rcases hr with ⟨i, hlo, hhi, hv⟩ | ⟨i, hlo, hhi, he⟩
      · exact Or.inl ⟨i, by omega, hhi, hv⟩
      · exact Or.inr ⟨i, by omega, hhi, he⟩

/-- After the pivot vertex and its incident edges test negative, the exact
remaining function is the OR of the left and right whole-block hosts. -/
theorem pathFlag_erase {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p < hi)
    {v e : ℕ → Prop} (hv : ¬ v p) (hl : lo < p → ¬ e (p - 1))
    (hr : p + 1 < hi → ¬ e p) :
    pathFlag lo hi v e ↔ pathFlag lo p v e ∨ pathFlag (p + 1) hi v e := by
  rw [pathFlag_split hlp hph]
  tauto

/-- The mass potential of one block, written as `D*sqrt(D)` to avoid a real
exponent. It equals `D^(3/2)` for nonnegative masses. -/
noncomputable def massPotential (D : ℝ) : ℝ := D * Real.sqrt D

/-- Young's inequality in the exact form needed for the neighboring block load.
In particular this does not assert a pointwise bound by the pivot's own mass. -/
theorem neighbor_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.sqrt b ≤ (2 / 3 : ℝ) * massPotential a + (1 / 3 : ℝ) * massPotential b := by
  have hsqa := Real.sq_sqrt ha
  have hsqb := Real.sq_sqrt hb
  have hfact : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 *
      (2 * Real.sqrt a + Real.sqrt b) := by positivity
  have he : (Real.sqrt a - Real.sqrt b) ^ 2 * (2 * Real.sqrt a + Real.sqrt b) =
      2 * a * Real.sqrt a + b * Real.sqrt b - 3 * a * Real.sqrt b := by
    calc
      _ = 2 * (Real.sqrt a) ^ 2 * Real.sqrt a + (Real.sqrt b) ^ 2 * Real.sqrt b -
          3 * (Real.sqrt a) ^ 2 * Real.sqrt b := by ring
      _ = _ := by rw [hsqa, hsqb]
  rw [he] at hfact
  dsimp [massPotential]
  linarith

/-- For a path on `n+1` nonnegative block masses, the forward-neighbor charges
sum to at most its `3/2` potential. No maximum/minimum mass ratio is assumed. -/
theorem forward_neighbor_sum_le (D : ℕ → ℝ) (n : ℕ)
    (hD : ∀ i, i ≤ n → 0 ≤ D i) :
    (∑ i ∈ Finset.range n, D i * Real.sqrt (D (i + 1))) ≤
      ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
  have hfirst : (∑ i ∈ Finset.range n, massPotential (D i)) ≤
      ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (hD n le_rfl) (Real.sqrt_nonneg _))
  have hlast : (∑ i ∈ Finset.range n, massPotential (D (i + 1))) ≤
      ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (mul_nonneg (hD 0 (Nat.zero_le n)) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        ((2 / 3 : ℝ) * massPotential (D i) + (1 / 3 : ℝ) * massPotential (D (i + 1))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact neighbor_young (hD i (by omega)) (hD (i + 1) (by omega))
    _ = (2 / 3 : ℝ) * (∑ i ∈ Finset.range n, massPotential (D i)) +
        (1 / 3 : ℝ) * (∑ i ∈ Finset.range n, massPotential (D (i + 1))) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- The reverse directional neighbor charges obey the same bound. -/
theorem backward_neighbor_sum_le (D : ℕ → ℝ) (n : ℕ)
    (hD : ∀ i, i ≤ n → 0 ≤ D i) :
    (∑ i ∈ Finset.range n, D (i + 1) * Real.sqrt (D i)) ≤
      ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
  have hfirst : (∑ i ∈ Finset.range n, massPotential (D i)) ≤
      ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (hD n le_rfl) (Real.sqrt_nonneg _))
  have hlast : (∑ i ∈ Finset.range n, massPotential (D (i + 1))) ≤
      ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (mul_nonneg (hD 0 (Nat.zero_le n)) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        ((2 / 3 : ℝ) * massPotential (D (i + 1)) + (1 / 3 : ℝ) * massPotential (D i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact neighbor_young (hD (i + 1) (by omega)) (hD i (by omega))
    _ = (2 / 3 : ℝ) * (∑ i ∈ Finset.range n, massPotential (D (i + 1))) +
        (1 / 3 : ℝ) * (∑ i ∈ Finset.range n, massPotential (D i)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- The sum of pivot, left-neighbor, and right-neighbor mass-weighted loads is
at most three times the potential, the universal coefficient used in averaging. -/
theorem total_neighbor_load_le (D : ℕ → ℝ) (n : ℕ)
    (hD : ∀ i, i ≤ n → 0 ≤ D i) :
    (∑ i ∈ Finset.range (n + 1), massPotential (D i)) +
      (∑ i ∈ Finset.range n, D i * Real.sqrt (D (i + 1))) +
      (∑ i ∈ Finset.range n, D (i + 1) * Real.sqrt (D i)) ≤
      3 * ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
  linarith [forward_neighbor_sum_le D n hD, backward_neighbor_sum_le D n hD]

/-- The potential loss from erasing mass `d` is at most `d*sqrt(L)` if the
block is contained in a host of mass `L`. -/
theorem erased_potential_le {d L : ℝ} (hd : 0 ≤ d) (hdL : d ≤ L) :
    massPotential d ≤ d * Real.sqrt L :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdL) hd

/-- Under a pointwise pivot-probability bound, the verified weighted-load
estimate gives the average clean load. This statement isolates the averaging
step; its hypotheses must be supplied by an actual locator and preparation. -/
theorem average_load_le {ι : Type*} [Fintype ι] (p D load : ι → ℝ)
    {κ C L Ψ : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L)
    (hload : ∀ i, 0 ≤ load i) (hp : ∀ i, p i ≤ κ * D i / L)
    (hweighted : (∑ i, D i * load i) ≤ 3 * C * Ψ) :
    (∑ i, p i * load i) ≤ 3 * κ * C * Ψ / L := by
  calc
    _ ≤ ∑ i, (κ * D i / L) * load i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (hload i)
    _ = (κ / L) * ∑ i, D i * load i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ (κ / L) * (3 * C * Ψ) :=
      mul_le_mul_of_nonneg_left hweighted (div_nonneg hκ hL.le)
    _ = _ := by ring

/-- The mass weights form a normalized distribution if the block masses sum
to the positive host mass. The actual partition must supply `hsum`. -/
theorem mass_weights_sum_one {ι : Type*} [Fintype ι] (D : ι → ℝ)
    {M : ℝ} (hM : 0 < M) (hsum : (∑ i, D i) = M) :
    (∑ i, D i / M) = 1 := by
  rw [← Finset.sum_div, hsum, div_self (ne_of_gt hM)]

/-- The finite-sum identity underlying the auxiliary sample's first moment.
Interpreting `D i / M` as probabilities also requires `∑ i, D i = M`. -/
theorem auxiliary_first_moment {ι : Type*} [Fintype ι] (D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) {M : ℝ} (_hM : 0 < M) :
    (∑ i, (D i / M) * Real.sqrt (D i / M)) =
      (∑ i, massPotential (D i)) / (M * Real.sqrt M) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.sqrt_div (hD i), massPotential]
  ring

/-- The weighted second-moment sum is bounded by the first-moment sum when
each block is contained in the host. Probability normalization is separate. -/
theorem auxiliary_second_moment_le {ι : Type*} [Fintype ι] (D : ι → ℝ)
    {M : ℝ} (hM : 0 < M) (hD : ∀ i, 0 ≤ D i ∧ D i ≤ M) :
    (∑ i, (D i / M) * (Real.sqrt (D i / M)) ^ 2) ≤
      ∑ i, (D i / M) * Real.sqrt (D i / M) := by
  apply Finset.sum_le_sum
  intro i hi
  have hq0 : 0 ≤ D i / M := div_nonneg (hD i).1 hM.le
  have hq1 : D i / M ≤ 1 := (div_le_one hM).mpr (hD i).2
  have hs0 := Real.sqrt_nonneg (D i / M)
  have hs1 : Real.sqrt (D i / M) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hq1
  apply mul_le_mul_of_nonneg_left _ hq0
  nlinarith

end MonoidProduct.Tropical.NeighborPotential
