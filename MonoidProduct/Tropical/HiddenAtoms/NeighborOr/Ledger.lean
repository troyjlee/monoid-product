import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Geometry
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.History
import MonoidProduct.Tropical.NeighborContinuationCases

set_option linter.style.header false

/-!
# Hidden neighbour OR: the continuation ledger

The reciprocal-weight continuation of one non-base round of `hid:neighbor-or` of
`square-root-products-and-optimization.tex`, closed by `adv:erasure` with the
moments of `adv:reciprocal`.

* `kappa`: the budget is `B = κ c` with `κ = 1000`.
* `weights u lab aux`: the public weights `γ_i = √M_i (1 - βU_i) / √(∑ M_h (1 - βU_h)²)`
  (`adv:gamma`), decoded from the primary label (the child masses `M_i`, `masses`)
  and the auxiliary label (the samples `U_i = √(D_i / M_i)`, clipped to `[0, 1]`,
  `observations`); weight one unless both children are nonempty.  They are
  positive on every label (`weights_pos`).
* `erasure`: the geometry of a two-child erasure as a
  `ReciprocalWeightBudget.Erasure` (mass conservation, `3/4` contraction, potential
  bounds and exact loss `d √d`).
* `samples`, `weights_reached`, `samples_mean`, `samples_second`: on a reached
  two-child fiber the weights are the genuine reciprocal weights of the actual
  samples, whose moments under the public product seed are exact.
* `continuation_saved`: for every family of child vectors bounded by the child
  budgets (no feasibility assumed), the expected continuation load is at most
  `budget B L Φ - B Φ / (10 L)`: terminal histories, two children with a small
  (reciprocal estimate) or large erasure, and one or two empty children.
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.PublicCellSeeds MonoidProduct.Tropical.NeighborORContinuation
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights

variable {X P : Type} {A : Partition X P}

/-! ## The budget coefficient -/

/-- The recursion budget is `B = κ c` with `κ = 1000`. -/
noncomputable def kappa : ℝ := 1000

theorem kappa_pos : 0 < kappa := by norm_num [kappa]

/-! ## Public reciprocal weights -/

/-- The type of primary labels. -/
abbrev PrimaryLab (P : Type) := (ℕ × ℕ × P) × Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)

/-- The type of auxiliary labels. -/
abbrev AuxLab (P : Type) := Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)

instance primaryLabDecidableEq [DecidableEq P] : DecidableEq (PrimaryLab P) :=
  haveI : DecidableEq (ℕ × ℕ × P) := inferInstance
  haveI : DecidableEq (Option (ℕ × ℕ × P)) := inferInstance
  inferInstance

instance auxLabDecidableEq [DecidableEq P] : DecidableEq (AuxLab P) :=
  haveI : DecidableEq (ℕ × ℕ × P) := inferInstance
  haveI : DecidableEq (Option (ℕ × ℕ × P)) := inferInstance
  inferInstance

/-- Clipping to the unit interval. -/
noncomputable def clip (y : ℝ) : ℝ := max 0 (min 1 y)

theorem clip_range (y : ℝ) : 0 ≤ clip y ∧ clip y ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : clip y = y := by
  simp [clip, min_eq_right h1, max_eq_right h0]

/-- The decoded sample `√(D / m)` of a located atom of mass `D` in a child of mass `m`,
clipped to `[0, 1]`. -/
noncomputable def observe (m : ℕ) : Option (ℕ × ℕ × P) → ℝ
  | some a => clip (Real.sqrt (((a.2.1 - a.1 : ℕ) : ℝ) / m))
  | none => 0

theorem observe_range (m : ℕ) (o : Option (ℕ × ℕ × P)) :
    0 ≤ observe m o ∧ observe m o ≤ 1 := by
  cases o with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some a => exact clip_range _

/-- The two child masses named by a primary label. -/
noncomputable def masses (u : State) (lab : PrimaryLab P) : Fin 2 → ℝ :=
  ![((lab.1.1 - u.1 : ℕ) : ℝ), ((u.2 - lab.1.2.1 : ℕ) : ℝ)]

/-- The two decoded samples of an auxiliary label. -/
noncomputable def observations (u : State) (lab : PrimaryLab P) (aux : AuxLab P) :
    Fin 2 → ℝ :=
  ![observe (lab.1.1 - u.1) aux.1, observe (u.2 - lab.1.2.1) aux.2]

/-- **The public reciprocal weights** (`adv:gamma`); weight one unless both children
are nonempty. -/
noncomputable def weights (u : State) (lab : PrimaryLab P) (aux : AuxLab P) (j : Fin 2) : ℝ :=
  if u.1 < lab.1.1 ∧ lab.1.2.1 < u.2 then
    gamma (physicalQ (masses u lab)) (observations u lab aux) j else 1

theorem weights_pos (u : State) (lab : PrimaryLab P) (aux : AuxLab P) (j : Fin 2) :
    0 < weights u lab aux j := by
  unfold weights
  split_ifs with h
  · have hm : ∀ k, 0 < masses u lab k := Fin.forall_fin_two.2
      ⟨Nat.cast_pos.2 (Nat.sub_pos_of_lt h.1), Nat.cast_pos.2 (Nat.sub_pos_of_lt h.2)⟩
    exact gamma_pos (fun k => (physicalQ_pos hm k).le) (physicalQ_sum hm)
      (Fin.forall_fin_two.2 ⟨observe_range _ _, observe_range _ _⟩) j (physicalQ_pos hm j)
  · exact one_pos

theorem weights_of_not {u : State} {lab : PrimaryLab P} (aux : AuxLab P)
    (h : ¬ (u.1 < lab.1.1 ∧ lab.1.2.1 < u.2)) (j : Fin 2) : weights u lab aux j = 1 := by
  simp only [weights, h, ↓reduceIte]

/-! ## Public seeds -/

/-- The first coordinate of a uniform product seed is uniform. -/
theorem expect_fst {R T : Type} [Fintype R] [Fintype T] [Nonempty R] [Nonempty T]
    (f : R → ℝ) : ∑ z : R × T, weight (R × T) z * f z.1 = ∑ a, weight R a * f a := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weighted_sum_eq, weighted_sum_eq, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ← mul_sum]
  field_simp

/-- The second coordinate of a uniform product seed is uniform. -/
theorem expect_snd {R T : Type} [Fintype R] [Fintype T] [Nonempty R] [Nonempty T]
    (f : T → ℝ) : ∑ z : R × T, weight (R × T) z * f z.2 = ∑ b, weight T b * f b := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weighted_sum_eq, weighted_sum_eq, Fintype.sum_prod_type, sum_comm]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ← mul_sum]
  field_simp

/-- An average of values bounded by a constant is bounded by it. -/
theorem expect_le_const {T : Type} [Fintype T] [Nonempty T] {g : T → ℝ} {C : ℝ}
    (h : ∀ t, g t ≤ C) : ∑ t, weight T t * g t ≤ C :=
  calc ∑ t, weight T t * g t ≤ ∑ t, weight T t * C :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (weight_nonneg T t)
    _ = C := by rw [← sum_mul, weight_sum, one_mul]

/-! ## A two-child erasure -/

section Erasure

variable {x : X} {u : State}

theorem masses_primary (r : Fin (qLen u)) :
    masses u (primary A u r x) =
      ![((A.start x (pivot u r) - u.1 : ℕ) : ℝ), ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ)] :=
  rfl

/-- **The geometry of a two-child erasure**: the children of the pivot atom have
masses adding up to `L - d`, at most `3L/4` each, admissible potentials, and lose
exactly `d √d` of potential. -/
noncomputable def erasure (hx : valid A u x) (h17 : 17 ≤ rank u) (r : Fin (qLen u))
    (hl : u.1 < A.start x (pivot u r)) (hr : A.stop x (pivot u r) < u.2) :
    ReciprocalWeightBudget.Erasure (rank u)
      ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) (potential A x u) where
  lengths := masses u (primary A u r x)
  potentials := ![potential A x (u.1, A.start x (pivot u r)),
    potential A x (A.stop x (pivot u r), u.2)]
  parent_pos := by exact_mod_cast (by omega : 0 < rank u)
  erased_nonneg := Nat.cast_nonneg _
  lengths_pos := by
    rw [masses_primary]
    exact Fin.forall_fin_two.2
      ⟨Nat.cast_pos.2 (Nat.sub_pos_of_lt hl), Nat.cast_pos.2 (Nat.sub_pos_of_lt hr)⟩
  lengths_sum := by
    obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
    have h := rank_split hx hp1 hp2
    have h' : (A.start x (pivot u r) - u.1) + (u.2 - A.stop x (pivot u r)) +
        (A.stop x (pivot u r) - A.start x (pivot u r)) = rank u := by
      simp only [rank] at h ⊢
      omega
    have hc := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at hc
    rw [masses_primary]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  contraction := by
    have h := child_contract hx r
    rw [masses_primary]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      exact_mod_cast h.1
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact_mod_cast h.2
  potential_nonneg := potential_nonneg
  potential_bounds := by
    obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
    exact Fin.forall_fin_two.2 ⟨⟨potential_nonneg, potential_le (valid_left hx hp1)⟩,
      ⟨potential_nonneg, potential_le (valid_right hx hp2)⟩⟩
  loss := by
    obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
    have hlo := lo_le_of_valid hx hp1
    have hhi := lt_hi_of_valid hx hp2
    have h := rank_split hx hp1 hp2
    refine ReciprocalWeightBudget.loss_of_exact (Nat.cast_nonneg _) ?_ ?_
    · exact_mod_cast (by omega : A.stop x (pivot u r) - A.start x (pivot u r) ≤ rank u)
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [potential_split hx hp1 hp2, mass_start_eq hlo hhi]
      ring

end Erasure

/-! ## Samples on a reached two-child fiber -/

section Samples

variable {x : X} {u : State}

variable (A) in
/-- The two normalized samples `√(D_i / M_i)` of a round, read on the true children. -/
noncomputable def samples (u : State) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) (x : X) : Fin 2 → ℝ :=
  ![Real.sqrt (A.mass x (sampleTick t.1 u.1 (A.start x (pivot u r) - u.1)) /
      ((A.start x (pivot u r) - u.1 : ℕ) : ℝ)),
    Real.sqrt (A.mass x (sampleTick t.2 (A.stop x (pivot u r)) (u.2 - A.stop x (pivot u r))) /
      ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ))]

/-- The left child, as a subhost `[lo, lo + m)`. -/
theorem valid_left' (hx : valid A u x) (r : Fin (qLen u)) :
    valid A (u.1, u.1 + (A.start x (pivot u r) - u.1)) x := by
  have hp1 := (pivot_mem_geom u r).1
  rw [Nat.add_sub_cancel' (start_ge hx hp1)]
  exact valid_left hx hp1

/-- The right child, as a subhost `[lo, lo + m)`. -/
theorem valid_right' (hx : valid A u x) (r : Fin (qLen u)) :
    valid A (A.stop x (pivot u r), A.stop x (pivot u r) + (u.2 - A.stop x (pivot u r))) x := by
  have hp2 := (pivot_mem_geom u r).2
  rw [Nat.add_sub_cancel' (stop_le' hx hp2)]
  exact valid_right hx hp2

theorem samples_range (hx : valid A u x) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) (hl : u.1 < A.start x (pivot u r))
    (hr : A.stop x (pivot u r) < u.2) (j : Fin 2) :
    0 ≤ samples A u r t x j ∧ samples A u r t x j ≤ 1 := by
  revert j
  refine Fin.forall_fin_two.2 ⟨⟨sample_nonneg _, ?_⟩, ⟨sample_nonneg _, ?_⟩⟩
  · exact sample_le_one (valid_left' hx r) (Nat.sub_pos_of_lt hl) t.1
  · exact sample_le_one (valid_right' hx r) (Nat.sub_pos_of_lt hr) t.2

/-- **On a reached two-child fiber the public weights are the reciprocal weights of
the actual samples.** -/
theorem weights_reached (hx : valid A u x) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) (hl : u.1 < A.start x (pivot u r))
    (hr : A.stop x (pivot u r) < u.2) (j : Fin 2) :
    weights u (primary A u r x) (auxiliary A u r t x) j =
      gamma (physicalQ (masses u (primary A u r x))) (samples A u r t x) j := by
  have hc : u.1 < (primary A u r x).1.1 ∧ (primary A u r x).1.2.1 < u.2 := ⟨hl, hr⟩
  have hl' : u.1 < (A.locate x (pivot u r)).1 := hl
  have hr' : (A.locate x (pivot u r)).2.1 < u.2 := hr
  have ho : observations u (primary A u r x) (auxiliary A u r t x) = samples A u r t x := by
    have h := samples_range hx r t hl hr
    funext k
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [observations, auxiliary, hl', ↓reduceIte, Matrix.cons_val_zero, observe]
      exact clip_eq (h 0).1 (h 0).2
    · simp only [observations, auxiliary, hr', ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_zero, observe]
      exact clip_eq (h 1).1 (h 1).2
  simp only [weights, hc, and_self, ↓reduceIte, ho]

/-- **First moments**: `E U_i = Φ_i / M_i^{3/2}` under the public product seed. -/
theorem samples_mean (hx : valid A u x) (r : Fin (qLen u)) (hl : u.1 < A.start x (pivot u r))
    (hr : A.stop x (pivot u r) < u.2) (j : Fin 2) :
    StochasticWeights.expect (weight (Seed (rank u) × Seed (rank u)))
        (fun t => samples A u r t x j) =
      physicalF (masses u (primary A u r x))
        ![potential A x (u.1, A.start x (pivot u r)),
          potential A x (A.stop x (pivot u r), u.2)] j := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hs1 := start_ge hx hp1
  have ht2 := stop_le' hx hp2
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop (lt_hi_of_valid hx hp2)
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h := sample_mean (N := rank u) (valid_left' hx r) (Nat.sub_pos_of_lt hl)
      (by unfold rank; omega)
    rw [Nat.add_sub_cancel' hs1] at h
    simp only [StochasticWeights.expect, samples, Matrix.cons_val_zero, physicalF, masses_primary]
    exact (expect_fst (fun σ : Seed (rank u) => Real.sqrt
      (A.mass x (sampleTick σ u.1 (A.start x (pivot u r) - u.1)) /
        ((A.start x (pivot u r) - u.1 : ℕ) : ℝ)))).trans h
  · have h := sample_mean (N := rank u) (valid_right' hx r) (Nat.sub_pos_of_lt hr)
      (by unfold rank; omega)
    rw [Nat.add_sub_cancel' ht2] at h
    simp only [StochasticWeights.expect, samples, Matrix.cons_val_one, Matrix.cons_val_zero,
      physicalF, masses_primary]
    exact (expect_snd (fun σ : Seed (rank u) => Real.sqrt
      (A.mass x (sampleTick σ (A.stop x (pivot u r)) (u.2 - A.stop x (pivot u r))) /
        ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ)))).trans h

/-- **Second moments**: `E U_i² ≤ E U_i`. -/
theorem samples_second (hx : valid A u x) (r : Fin (qLen u)) (hl : u.1 < A.start x (pivot u r))
    (hr : A.stop x (pivot u r) < u.2) (j : Fin 2) :
    StochasticWeights.expect (weight (Seed (rank u) × Seed (rank u)))
        (fun t => samples A u r t x j ^ 2) ≤
      physicalF (masses u (primary A u r x))
        ![potential A x (u.1, A.start x (pivot u r)),
          potential A x (A.stop x (pivot u r), u.2)] j := by
  rw [← samples_mean hx r hl hr j]
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [StochasticWeights.expect, samples, Matrix.cons_val_zero]
    rw [expect_fst (fun σ : Seed (rank u) => Real.sqrt
      (A.mass x (sampleTick σ u.1 (A.start x (pivot u r) - u.1)) /
        ((A.start x (pivot u r) - u.1 : ℕ) : ℝ)) ^ 2),
      expect_fst (fun σ : Seed (rank u) => Real.sqrt
      (A.mass x (sampleTick σ u.1 (A.start x (pivot u r) - u.1)) /
        ((A.start x (pivot u r) - u.1 : ℕ) : ℝ)))]
    exact sample_sq_le (valid_left' hx r) (Nat.sub_pos_of_lt hl)
  · simp only [StochasticWeights.expect, samples, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [expect_snd (fun σ : Seed (rank u) => Real.sqrt
      (A.mass x (sampleTick σ (A.stop x (pivot u r)) (u.2 - A.stop x (pivot u r))) /
        ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ)) ^ 2),
      expect_snd (fun σ : Seed (rank u) => Real.sqrt
      (A.mass x (sampleTick σ (A.stop x (pivot u r)) (u.2 - A.stop x (pivot u r))) /
        ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ)))]
    exact sample_sq_le (valid_right' hx r) (Nat.sub_pos_of_lt hr)

end Samples

/-! ## The continuation -/

section Continuation

variable {x : X} {u : State}

/-- Unit weights cost at most the two child loads. -/
theorem unit_load_le {Y I : Type} [Fintype I] (f g : Y → Bool) (left right : Family Y I)
    (y : Y) : (continuation f g 1 1 left right).load y ≤ left.load y + right.load y := by
  cases hf : f y
  · rw [continuation_negative_load _ _ zero_le_one zero_le_one _ _ _ hf]
    simp
  · rw [continuation_positive_load _ _ zero_le_one zero_le_one _ _ _ hf]
    cases hg : g y <;> simp <;> linarith [left.load_nonneg y, right.load_nonneg y]

/-- A family bounded by the budget of an empty subhost has zero load. -/
theorem load_eq_zero {I : Type} [Fintype I] {B : ℝ} {w : State} (hw : rank w = 0)
    (F : Family X I) (y : X) (h : F.load y ≤ profile A B w y) : F.load y = 0 := by
  have hz : profile A B w y = 0 := by simp [profile, ReciprocalWeightBudget.budget, hw]
  exact le_antisymm (hz ▸ h) (F.load_nonneg y)

/-- **The continuation ledger** (`adv:erasure`): for every family of child vectors
bounded by the child budgets on valid inputs, the expected load of the actual
continuation at a primary seed is at most the parent budget minus `B Φ / (10 L)`.
No feasibility of the children is assumed. -/
theorem continuation_saved [Finite X] {I : Type} [Fintype I] (v : ℕ × ℕ × P → Bool)
    (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) {B : ℝ} (hB : 0 ≤ B) (h17 : 17 ≤ rank u)
    (child : State → Family X I)
    (hchild : ∀ w, rank w < rank u → ∀ y, valid A w y → (child w).load y ≤ profile A B w y)
    (r : Fin (qLen u)) (hx : valid A u x) :
    ∑ t : Seed (rank u) × Seed (rank u), weight _ t *
      (NeighborORRecursion.branchFamily (target A v e) u (branch v e u (primary A u r x))
        (weights u (primary A u r x) (auxiliary A u r t x)) child).load x ≤
      profile A B u x - B * potential A x u / rank u / 10 := by
  let := Fintype.ofFinite X
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hhi := lt_hi_of_valid hx hp2
  have hs1 := start_ge hx hp1
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop hhi
  have ht2 := stop_le' hx hp2
  have hpe := pivot_eq u r
  have hrr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  have hL : (0 : ℝ) < rank u := by exact_mod_cast (by omega : 0 < rank u)
  have hP := potential_le hx
  have hsplit := rank_split hx hp1 hp2
  unfold profile
  by_cases ht : tested v e (primary A u r x) = true
  · have hb : branch v e u (primary A u r x) = none := by simp [branch, ht]
    simp only [hb, NeighborORRecursion.branchFamily, NeighborORPreparation.zeroFamily_load,
      mul_zero, sum_const_zero]
    exact ReciprocalWeightBudget.terminal_continuation hL hP hB
  have hb : branch v e u (primary A u r x) =
      some ((u.1, A.start x (pivot u r)), (A.stop x (pivot u r), u.2)) := by
    unfold branch
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rfl
  simp only [hb, NeighborORRecursion.branchFamily]
  have hcc := child_contract hx r
  have hl := hchild _ (by simp only [rank] at hcc ⊢; omega) x (valid_left hx hp1)
  have hr := hchild _ (by simp only [rank] at hcc ⊢; omega) x (valid_right hx hp2)
  by_cases h0 : u.1 < A.start x (pivot u r)
  · by_cases h1 : A.stop x (pivot u r) < u.2
    · let E := erasure hx h17 r h0 h1
      simp only [weights_reached hx r _ h0 h1]
      have hl' : (child (u.1, A.start x (pivot u r))).load x ≤
          physicalChildProfile B E.lengths E.potentials 0 := hl
      have hr' : (child (A.stop x (pivot u r), u.2)).load x ≤
          physicalChildProfile B E.lengths E.potentials 1 := hr
      by_cases hd : 8 * (A.stop x (pivot u r) - A.start x (pivot u r)) ≤ rank u
      · have hcl := child_large hx r hd
        have hq : ∀ j, 1 / 4 ≤ physicalQ E.lengths j := by
          refine ReciprocalWeightBudget.proportion_lower E (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
          · change (rank u : ℝ) ≤ 4 * ((A.start x (pivot u r) - u.1 : ℕ) : ℝ)
            exact_mod_cast hcl.1
          · change (rank u : ℝ) ≤ 4 * ((u.2 - A.stop x (pivot u r) : ℕ) : ℝ)
            exact_mod_cast hcl.2
        exact NeighborORRecursion.small_continuation_expected_load E hB hq (weight _)
          (fun t => samples A u r t x) (weight_nonneg _) (weight_sum _)
          (fun t => samples_range hx r t h0 h1) (samples_mean hx r h0 h1)
          (samples_second hx r h0 h1) _ _ _ _ x hl' hr'
      · have hd' : (rank u : ℝ) / 8 ≤
            ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
          have h8 : (rank u : ℝ) ≤
              8 * ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
            exact_mod_cast (by omega :
              rank u ≤ 8 * (A.stop x (pivot u r) - A.start x (pivot u r)))
          linarith
        exact expect_le_const fun t => NeighborContinuationCases.large_continuation_load E hB
          hd' hP (samples A u r t x) (samples_range hx r t h0 h1) _ _ _ _ x hl' hr'
    · -- the right child is empty
      have he : A.stop x (pivot u r) = u.2 := by omega
      simp only [weights_of_not (u := u) (lab := primary A u r x) _ (fun h => h1 h.2)]
      have hz := load_eq_zero (by simp [rank, he]) _ x hr
      have hd' : (rank u : ℝ) / 8 ≤
          ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
        have h8 : (rank u : ℝ) ≤
            8 * ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
          exact_mod_cast (by simp only [rank] at hsplit ⊢; omega :
            rank u ≤ 8 * (A.stop x (pivot u r) - A.start x (pivot u r)))
        linarith
      have hML : (rank (u.1, A.start x (pivot u r)) : ℝ) ≤
          rank u - ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
        have hc := congrArg (Nat.cast : ℕ → ℝ) hsplit
        push_cast at hc
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (rank (A.stop x (pivot u r), u.2) : ℝ))]
      have hsave := ReciprocalWeightBudget.large_single_child hL hd' hP hB
        (Nat.cast_nonneg _) hML (potential_nonneg (A := A) (x := x)
          (u := (u.1, A.start x (pivot u r))))
      refine expect_le_const fun t => (unit_load_le _ _ _ _ x).trans ?_
      rw [hz, add_zero]
      exact hl.trans hsave
  · -- the left child is empty
    have he : A.start x (pivot u r) = u.1 := by omega
    simp only [weights_of_not (u := u) (lab := primary A u r x) _ (fun h => h0 h.1)]
    have hz := load_eq_zero (by simp [rank, he]) _ x hl
    have hd' : (rank u : ℝ) / 8 ≤
        ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
      have h8 : (rank u : ℝ) ≤
          8 * ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
        exact_mod_cast (by simp only [rank] at hsplit ⊢; omega :
          rank u ≤ 8 * (A.stop x (pivot u r) - A.start x (pivot u r)))
      linarith
    have hML : (rank (A.stop x (pivot u r), u.2) : ℝ) ≤
        rank u - ((A.stop x (pivot u r) - A.start x (pivot u r) : ℕ) : ℝ) := by
      have hc := congrArg (Nat.cast : ℕ → ℝ) hsplit
      push_cast at hc
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (rank (u.1, A.start x (pivot u r)) : ℝ))]
    have hsave := ReciprocalWeightBudget.large_single_child hL hd' hP hB
      (Nat.cast_nonneg _) hML (potential_nonneg (A := A) (x := x)
        (u := (A.stop x (pivot u r), u.2)))
    refine expect_le_const fun t => (unit_load_le _ _ _ _ x).trans ?_
    rw [hz, zero_add]
    exact hr.trans hsave

end Continuation

end MonoidProduct.HiddenAtoms.NeighborOr
