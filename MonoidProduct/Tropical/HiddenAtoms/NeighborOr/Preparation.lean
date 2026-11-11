import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Ledger

set_option linter.style.header false

/-!
# Hidden neighbour OR: the preparation ledger

The expected exact-history load of one non-base round of `hid:neighbor-or` of
`square-root-products-and-optimization.tex` is `O(c Φ / L)`, and the base case is
paid by the budget.

* `sum_pivot_le`: a pivot falls in an atom of mass `d` for at most `d` seeds, so a sum
  over the pivots of a function of the pivot atom is at most its mass-weighted sum
  over the atoms.
* `sum_left_le`, `sum_right_le`, `sum_nbrRoot_le`: each atom is the left (right)
  neighbour of at most one atom, and with Young's inequality
  `d_i √d_{i±1} ≤ (2/3) d_i^{3/2} + (1/3) d_{i±1}^{3/2}` the primary loads weighted by the
  masses sum to at most `3 Φ` (`primaryCost_eq`).
* `aux_mean`, `aux_mean_le`: the expected auxiliary load at a pivot is
  `c Φ_i / M_i` summed over the nonempty children; it is at most `4 c Φ / L` after a
  small erasure and `2 c √L ≤ 6 c √d` after a large one.
* `preparation`: the expected primary and auxiliary load is at most `49 c Φ / L`, which
  is paid by the saving `κ c Φ / (10 L)`.
* `base_le_budget`: twice the cost of locating every tick of a subhost of mass at
  most `16` fits in the budget.
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.PublicCellSeeds

variable {X P : Type} {A : Partition X P} {x : X} {u : State}

/-- The mass is a function of the atom. -/
theorem mass_start {q : ℕ} (hq : A.lo ≤ q) (hq' : q < A.hi) :
    A.mass x (A.start x q) = A.mass x q := by
  rw [mass_of_mem (start_mem hq), stop_start hq']
  rfl

/-! ## Pivot weights -/

/-- **Pivot weights**: summing over the pivots a nonnegative function of the pivot atom
gives at most its mass-weighted sum over the atoms of the subhost. -/
theorem sum_pivot_le (hx : valid A u x) (g : ℕ → ℝ) (hg : ∀ s ∈ subStarts A x u, 0 ≤ g s) :
    ∑ r : Fin (qLen u), g (A.start x (pivot u r)) ≤
      ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * g s := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := subStarts A x u)
    (fun r _ => start_pivot_mem hx r) (fun r => g (A.start x (pivot u r)))]
  refine sum_le_sum fun s hs => ?_
  rw [sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2], sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pivot_count hx hs) (hg s hs)

/-! ## Neighbours -/

/-- Each atom is the left neighbour of at most one atom of the subhost. -/
theorem sum_left_le (hx : valid A u x) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ s ∈ subStarts A x u, (if u.1 < s then F (A.mass x (s - 1)) else 0) ≤
      ∑ s ∈ subStarts A x u, F (A.mass x s) := by
  classical
  have hlo := lo_le_of_mem hx.2.1
  rw [← sum_filter]
  refine sum_le_sum_of_injOn (fun s => A.start x (s - 1)) ?_ ?_ ?_ fun _ _ _ => hF _
  · intro s hs s' hs' h
    obtain ⟨hs, hsl⟩ := mem_filter.1 (mem_coe.1 hs)
    obtain ⟨hs', hsl'⟩ := mem_filter.1 (mem_coe.1 hs')
    rw [mem_subStarts] at hs hs'
    have h1 : A.start x (s - 1) ≤ s - 1 := start_le_self
    have h2 : A.start x (s' - 1) ≤ s' - 1 := start_le_self
    dsimp only at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 := le_start (x := x) hs.1.1 (by omega : s ≤ s' - 1)
      omega
    · have h3 := le_start (x := x) hs'.1.1 (by omega : s' ≤ s - 1)
      omega
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    obtain ⟨hs0, hs1⟩ := mem_filter.1 hs
    obtain ⟨-, -, hs2⟩ := mem_subStarts.1 hs0
    exact start_mem_subStarts hx (by omega) (by omega)
  · intro s hs
    obtain ⟨hs0, hs1⟩ := mem_filter.1 hs
    obtain ⟨-, -, hs2⟩ := mem_subStarts.1 hs0
    rw [mass_start (by omega) (by have := le_hi_of_mem hx.2.2; omega)]

/-- Each atom is the right neighbour of at most one atom of the subhost. -/
theorem sum_right_le (hx : valid A u x) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ s ∈ subStarts A x u, (if A.stop x s < u.2 then F (A.mass x (A.stop x s)) else 0) ≤
      ∑ s ∈ subStarts A x u, F (A.mass x s) := by
  classical
  rw [← sum_filter]
  refine sum_le_sum_of_injOn (fun s => A.stop x s) ?_ ?_ (fun _ _ => le_rfl)
    fun _ _ _ => hF _
  · intro s hs s' hs' h
    obtain ⟨hs, -⟩ := mem_filter.1 (mem_coe.1 hs)
    obtain ⟨hs', -⟩ := mem_filter.1 (mem_coe.1 hs')
    rw [mem_subStarts] at hs hs'
    dsimp only at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := stop_le (x := x) hs'.1.1 hlt
      have h2 := lt_stop (x := x) hs'.1.2
      omega
    · have h1 := stop_le (x := x) hs.1.1 hlt
      have h2 := lt_stop (x := x) hs.1.2
      omega
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    obtain ⟨hs0, hs1⟩ := mem_filter.1 hs
    obtain ⟨⟨-, hsh⟩, hs2, -⟩ := mem_subStarts.1 hs0
    have h1 := lt_stop (x := x) hsh
    exact mem_subStarts.2 ⟨⟨(stop_mem hsh).1, by have := le_hi_of_mem hx.2.2; omega⟩,
      by omega, hs1⟩

variable (A) in
/-- The square roots of the masses of the atom starting at `s` and of its two
neighbours inside the subhost. -/
noncomputable def nbrRoot (x : X) (u : State) (s : ℕ) : ℝ :=
  Real.sqrt (A.mass x s) + (if u.1 < s then Real.sqrt (A.mass x (s - 1)) else 0) +
    (if A.stop x s < u.2 then Real.sqrt (A.mass x (A.stop x s)) else 0)

theorem nbrRoot_nonneg (s : ℕ) : 0 ≤ nbrRoot A x u s := by
  unfold nbrRoot
  have := Real.sqrt_nonneg (A.mass x s : ℝ)
  split_ifs <;> positivity

/-- **The neighbour sum** (Young's inequality): `∑ d_s (√d_s + √d_{s-1} + √d_{s+1}) ≤ 3 Φ`. -/
theorem sum_nbrRoot_le (hx : valid A u x) :
    ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * nbrRoot A x u s ≤ 3 * potential A x u := by
  let F : ℕ → ℝ := fun n => (n : ℝ) * Real.sqrt n
  have hF0 : ∀ n, 0 ≤ F n := fun n => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hyoung : ∀ (m n : ℕ) (b : Prop) [Decidable b],
      (m : ℝ) * (if b then Real.sqrt n else 0) ≤ 2 / 3 * F m + 1 / 3 * (if b then F n else 0) := by
    intro m n b _
    split_ifs
    · exact NeighborPotential.neighbor_young (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · simp only [mul_zero, add_zero]
      exact mul_nonneg (by norm_num) (hF0 m)
  have hpt : ∀ s, (A.mass x s : ℝ) * nbrRoot A x u s ≤ F (A.mass x s) +
      (2 / 3 * F (A.mass x s) + 1 / 3 * (if u.1 < s then F (A.mass x (s - 1)) else 0)) +
      (2 / 3 * F (A.mass x s) +
        1 / 3 * (if A.stop x s < u.2 then F (A.mass x (A.stop x s)) else 0)) := by
    intro s
    simp only [nbrRoot, mul_add]
    exact add_le_add (add_le_add le_rfl (hyoung _ _ _)) (hyoung _ _ _)
  have hl := sum_left_le hx F hF0
  have hr := sum_right_le hx F hF0
  have hpot : potential A x u = ∑ s ∈ subStarts A x u, F (A.mass x s) := rfl
  calc _ ≤ ∑ s ∈ subStarts A x u, (F (A.mass x s) +
        (2 / 3 * F (A.mass x s) + 1 / 3 * (if u.1 < s then F (A.mass x (s - 1)) else 0)) +
        (2 / 3 * F (A.mass x s) +
          1 / 3 * (if A.stop x s < u.2 then F (A.mass x (A.stop x s)) else 0))) :=
        sum_le_sum fun s _ => hpt s
    _ = potential A x u + (2 / 3 * potential A x u +
          1 / 3 * ∑ s ∈ subStarts A x u, (if u.1 < s then F (A.mass x (s - 1)) else 0)) +
        (2 / 3 * potential A x u + 1 / 3 * ∑ s ∈ subStarts A x u,
          (if A.stop x s < u.2 then F (A.mass x (A.stop x s)) else 0)) := by
        simp only [sum_add_distrib, ← mul_sum, hpot]
    _ ≤ 3 * potential A x u := by rw [hpot] at *; linarith

/-! ## Expected loads at a pivot -/

/-- The primary load is `c` times the neighbour roots of the pivot atom. -/
theorem primaryCost_eq (hx : valid A u x) (c : ℝ) (r : Fin (qLen u)) :
    primaryCost A c u r x = c * nbrRoot A x u (A.start x (pivot u r)) := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hlo := lo_le_of_valid hx hp1
  have hhi := lt_hi_of_valid hx hp2
  unfold primaryCost nbrRoot
  rw [mass_start hlo hhi, stop_start hhi]
  simp only [mul_add, mul_ite, mul_zero]
  rfl

theorem auxCost_eq (c : ℝ) (r : Fin (qLen u)) (t : Seed (rank u) × Seed (rank u)) :
    auxCost A c u r t x =
      (if u.1 < A.start x (pivot u r) then
        c * Real.sqrt (A.mass x (sampleTick t.1 u.1 (A.start x (pivot u r) - u.1))) else 0) +
      (if A.stop x (pivot u r) < u.2 then
        c * Real.sqrt (A.mass x (sampleTick t.2 (A.stop x (pivot u r))
          (u.2 - A.stop x (pivot u r)))) else 0) :=
  rfl

/-- **The expected auxiliary load at a pivot**: `c Φ_i / M_i` over the nonempty
children. -/
theorem aux_mean (hx : valid A u x) (c : ℝ) (r : Fin (qLen u)) :
    ∑ t : Seed (rank u) × Seed (rank u), weight _ t * auxCost A c u r t x =
      (if u.1 < A.start x (pivot u r) then
        c * (potential A x (u.1, A.start x (pivot u r)) /
          ((A.start x (pivot u r) - u.1 : ℕ) : ℝ)) else 0) +
      (if A.stop x (pivot u r) < u.2 then
        c * (potential A x (A.stop x (pivot u r), u.2) /
          ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ)) else 0) := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hs1 := start_ge hx hp1
  have ht2 := stop_le' hx hp2
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop (lt_hi_of_valid hx hp2)
  simp only [auxCost_eq, mul_add, sum_add_distrib]
  congr 1
  · by_cases h0 : u.1 < A.start x (pivot u r)
    · simp only [h0, ↓reduceIte]
      have h := sample_cost_mean (N := rank u) (valid_left' hx r) (Nat.sub_pos_of_lt h0)
        (by unfold rank; omega)
      rw [Nat.add_sub_cancel' hs1] at h
      rw [expect_fst (fun σ : Seed (rank u) => c * Real.sqrt
        (A.mass x (sampleTick σ u.1 (A.start x (pivot u r) - u.1))))]
      simp only [mul_left_comm _ c, ← mul_sum, h]
    · simp only [h0, ↓reduceIte, mul_zero, sum_const_zero]
  · by_cases h1 : A.stop x (pivot u r) < u.2
    · simp only [h1, ↓reduceIte]
      have h := sample_cost_mean (N := rank u) (valid_right' hx r) (Nat.sub_pos_of_lt h1)
        (by unfold rank; omega)
      rw [Nat.add_sub_cancel' ht2] at h
      rw [expect_snd (fun σ : Seed (rank u) => c * Real.sqrt
        (A.mass x (sampleTick σ (A.stop x (pivot u r)) (u.2 - A.stop x (pivot u r)))))]
      simp only [mul_left_comm _ c, ← mul_sum, h]
    · simp only [h1, ↓reduceIte, mul_zero, sum_const_zero]

/-- One child's expected sample load `c Φ_i / M_i`: at most `c √L`, and at most
`4 c Φ_i / L` when `L ≤ 4 M_i`. -/
theorem child_term_le {c Q L : ℝ} {M : ℕ} (hc : 0 ≤ c) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ M * Real.sqrt M) (hL : 0 < L) (hML : (M : ℝ) ≤ L) :
    0 ≤ c * (Q / M) ∧ c * (Q / M) ≤ c * Real.sqrt L ∧
      (L ≤ 4 * M → c * (Q / M) ≤ 4 * c * (Q / L)) := by
  refine ⟨mul_nonneg hc (div_nonneg hQ0 (Nat.cast_nonneg _)), ?_, fun h4 => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hc
    rcases (Nat.cast_nonneg M : (0 : ℝ) ≤ M).eq_or_lt with h | h
    · rw [← h, div_zero]
      exact Real.sqrt_nonneg _
    · rw [div_le_iff₀ h]
      calc Q ≤ M * Real.sqrt M := hQ
        _ ≤ Real.sqrt L * M := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hML) h.le
  · have hM : (0 : ℝ) < M := by linarith
    have h1 : Q / M ≤ 4 * (Q / L) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hM hL]
      nlinarith
    nlinarith

/-- **The expected auxiliary load is at most `4 c Φ / L + 6 c √d`** at every pivot,
where `d` is the mass of the pivot atom. -/
theorem aux_mean_le (hx : valid A u x) (h17 : 17 ≤ rank u) {c : ℝ} (hc : 0 ≤ c)
    (r : Fin (qLen u)) :
    ∑ t : Seed (rank u) × Seed (rank u), weight _ t * auxCost A c u r t x ≤
      4 * c * (potential A x u / rank u) +
        6 * c * Real.sqrt (A.mass x (A.start x (pivot u r))) := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hlo := lo_le_of_valid hx hp1
  have hhi := lt_hi_of_valid hx hp2
  have hs1 := start_ge hx hp1
  have ht2 := stop_le' hx hp2
  have hsplit := rank_split hx hp1 hp2
  have hL : (0 : ℝ) < rank u := by exact_mod_cast (by omega : 0 < rank u)
  have hlv := valid_left hx hp1
  have hrv := valid_right hx hp2
  have hb0 := child_term_le (c := c) (M := A.start x (pivot u r) - u.1) hc potential_nonneg
    (potential_le hlv) hL (by exact_mod_cast (by simp only [rank] at hsplit ⊢; omega :
      A.start x (pivot u r) - u.1 ≤ rank u))
  have hb1 := child_term_le (c := c) (M := u.2 - A.stop x (pivot u r)) hc potential_nonneg
    (potential_le hrv) hL (by exact_mod_cast (by simp only [rank] at hsplit ⊢; omega :
      u.2 - A.stop x (pivot u r) ≤ rank u))
  have hpot := potential_split hx hp1 hp2
  have hd0 : (0 : ℝ) ≤ (A.mass x (A.start x (pivot u r)) : ℝ) *
      Real.sqrt (A.mass x (A.start x (pivot u r))) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hΦ0 := potential_nonneg (A := A) (x := x) (u := (u.1, A.start x (pivot u r)))
  have hΦ1 := potential_nonneg (A := A) (x := x) (u := (A.stop x (pivot u r), u.2))
  have hsq := Real.sqrt_nonneg (A.mass x (A.start x (pivot u r)) : ℝ)
  have hcΦ : 0 ≤ c * (potential A x u / rank u) :=
    mul_nonneg hc (div_nonneg potential_nonneg hL.le)
  rw [aux_mean hx c r]
  by_cases hd : 8 * (A.stop x (pivot u r) - A.start x (pivot u r)) ≤ rank u
  · -- a small erasure: both children have mass at least `L / 4`
    have hcl := child_large hx r hd
    have h4 : ∀ (b : Prop) [Decidable b] (Q M : ℝ), 0 ≤ Q → (b → c * (Q / M) ≤ 4 * c * (Q / rank u))
        → (if b then c * (Q / M) else 0) ≤ 4 * c * (Q / rank u) := by
      intro b _ Q M hQ h
      split_ifs with hb
      · exact h hb
      · exact mul_nonneg (by linarith) (div_nonneg hQ hL.le)
    have e0 := h4 (u.1 < A.start x (pivot u r)) _ _ hΦ0 fun _ =>
      hb0.2.2 (by exact_mod_cast hcl.1)
    have e1 := h4 (A.stop x (pivot u r) < u.2) _ _ hΦ1 fun _ =>
      hb1.2.2 (by exact_mod_cast hcl.2)
    have hsum : 4 * c * (potential A x (u.1, A.start x (pivot u r)) / rank u) +
        4 * c * (potential A x (A.stop x (pivot u r), u.2) / rank u) ≤
          4 * c * (potential A x u / rank u) := by
      rw [← mul_add, ← add_div]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hL.le) (by linarith)
      linarith
    nlinarith
  · -- a large erasure: `√L ≤ 3 √d`
    have h9 : (rank u : ℝ) ≤ 9 * (A.mass x (A.start x (pivot u r)) : ℝ) := by
      rw [mass_start_eq hlo hhi]
      exact_mod_cast (by omega : rank u ≤ 9 * (A.stop x (pivot u r) - A.start x (pivot u r)))
    have hroot : Real.sqrt (rank u) ≤ 3 * Real.sqrt (A.mass x (A.start x (pivot u r))) := by
      calc Real.sqrt (rank u) ≤ Real.sqrt (9 * (A.mass x (A.start x (pivot u r)) : ℝ)) :=
            Real.sqrt_le_sqrt h9
        _ = 3 * Real.sqrt (A.mass x (A.start x (pivot u r))) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have h4 : ∀ (b : Prop) [Decidable b] (Q M : ℝ), (b → c * (Q / M) ≤ c * Real.sqrt (rank u))
        → (if b then c * (Q / M) else 0) ≤ c * Real.sqrt (rank u) := by
      intro b _ Q M h
      split_ifs with hb
      · exact h hb
      · exact mul_nonneg hc (Real.sqrt_nonneg _)
    have e0 := h4 (u.1 < A.start x (pivot u r)) _ _ fun _ => hb0.2.1
    have e1 := h4 (A.stop x (pivot u r) < u.2) _ _ fun _ => hb1.2.1
    nlinarith

/-! ## The expected preparation -/

/-- **The preparation ledger**: the expected primary and auxiliary load of a round is
paid by the saving `κ c Φ / (10 L)`. -/
theorem preparation (hx : valid A u x) (h17 : 17 ≤ rank u) {c : ℝ} (hc : 0 ≤ c) :
    ∑ r : Fin (qLen u), weight _ r * (primaryCost A c u r x +
      ∑ t : Seed (rank u) × Seed (rank u), weight _ t * auxCost A c u r t x) ≤
    ∑ r : Fin (qLen u), weight _ r * (kappa * c * potential A x u / rank u / 10) := by
  have hq0 : 0 < qLen u := qLen_pos h17
  have : Nonempty (Fin (qLen u)) := ⟨⟨0, hq0⟩⟩
  have hL : (0 : ℝ) < rank u := by exact_mod_cast (by omega : 0 < rank u)
  have hq : (0 : ℝ) < qLen u := by exact_mod_cast hq0
  have hq5 : (rank u : ℝ) ≤ 5 * qLen u := by exact_mod_cast qLen_ge h17
  have hΦ := potential_nonneg (A := A) (x := x) (u := u)
  rw [← sum_mul, weight_sum, one_mul]
  let G : ℕ → ℝ := fun s => nbrRoot A x u s + 6 * Real.sqrt (A.mass x s)
  have hpt : ∀ r : Fin (qLen u), primaryCost A c u r x +
      ∑ t : Seed (rank u) × Seed (rank u), weight _ t * auxCost A c u r t x ≤
        c * G (A.start x (pivot u r)) + 4 * c * (potential A x u / rank u) := by
    intro r
    have h := aux_mean_le hx h17 hc r
    rw [primaryCost_eq hx c r]
    simp only [G]
    linarith
  have hG : ∑ r : Fin (qLen u), G (A.start x (pivot u r)) ≤ 9 * potential A x u := by
    refine (sum_pivot_le hx G fun s _ => ?_).trans ?_
    · exact add_nonneg (nbrRoot_nonneg s) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    · have h3 := sum_nbrRoot_le hx
      have hpot : potential A x u =
          ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * Real.sqrt (A.mass x s) := rfl
      simp only [G, mul_add, sum_add_distrib, mul_left_comm _ (6 : ℝ), ← mul_sum, ← hpot]
      linarith
  calc ∑ r : Fin (qLen u), weight _ r * (primaryCost A c u r x +
        ∑ t : Seed (rank u) × Seed (rank u), weight _ t * auxCost A c u r t x)
      ≤ ∑ r : Fin (qLen u), weight _ r *
          (c * G (A.start x (pivot u r)) + 4 * c * (potential A x u / rank u)) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpt r) (weight_nonneg _ r)
    _ = c * (∑ r : Fin (qLen u), G (A.start x (pivot u r))) / qLen u +
          4 * c * (potential A x u / rank u) := by
        rw [weighted_sum_eq, Fintype.card_fin, sum_add_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_sum, add_div]
        field_simp
    _ ≤ c * (9 * potential A x u) / qLen u + 4 * c * (potential A x u / rank u) := by
        gcongr
    _ ≤ kappa * c * potential A x u / rank u / 10 := by
        have h1 : c * (9 * potential A x u) / qLen u ≤ 45 * c * potential A x u / rank u := by
          rw [div_le_div_iff₀ hq hL]
          nlinarith [mul_nonneg hc hΦ]
        have h2 : 4 * c * (potential A x u / rank u) = 4 * c * potential A x u / rank u := by
          ring
        have h3 : kappa * c * potential A x u / rank u / 10 =
            100 * c * potential A x u / rank u := by
          unfold kappa
          ring
        have h4 : 49 * c * potential A x u / rank u ≤ 100 * c * potential A x u / rank u :=
          div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hc hΦ]) hL.le
        have h5 : 45 * c * potential A x u / rank u + 4 * c * potential A x u / rank u =
            49 * c * potential A x u / rank u := by ring
        linarith

/-! ## The base case -/

/-- **The base budget**: twice the cost `L · c √L` of locating every tick of a subhost
of mass `0 < L ≤ 16` is at most its budget `B (10000 √L - Φ / L)`, `B = κ c`. -/
theorem base_le_budget {c : ℝ} (hc : 0 ≤ c) {L : ℕ} (hL0 : 0 < L) (hL : L ≤ 16) {Φ : ℝ}
    (hΦ : Φ ≤ L * Real.sqrt L) :
    2 * (L * (c * Real.sqrt L)) ≤ ReciprocalWeightBudget.budget (kappa * c) L Φ := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp : Φ / L ≤ Real.sqrt L := (div_le_iff₀ hLr).2 (by linarith)
  have hL16 : (L : ℝ) ≤ 16 := by exact_mod_cast hL
  have hs := Real.sqrt_nonneg (L : ℝ)
  have h1 := mul_le_mul_of_nonneg_left hp hc
  have h2 := mul_nonneg hc hs
  have h3 : (L : ℝ) * (c * Real.sqrt L) ≤ 16 * (c * Real.sqrt L) :=
    mul_le_mul_of_nonneg_right hL16 h2
  unfold ReciprocalWeightBudget.budget kappa
  nlinarith

end MonoidProduct.HiddenAtoms.NeighborOr
