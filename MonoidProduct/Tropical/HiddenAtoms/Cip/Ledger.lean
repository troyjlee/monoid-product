import MonoidProduct.Tropical.HiddenAtoms.Cip.History
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Ledger

set_option linter.style.header false

/-!
# Hidden colored inversion: the continuation ledger

The reciprocal-weight continuation of one non-base round of `hid:cip`
(`square-root-products-and-optimization.tex`), closed by `adv:erasure` with the
moments of `adv:reciprocal` (`hid:cipmoments`).

* `kap`: the budget is `B = κ c` with `κ = 10^4 (1 + cr)`; `budget B u x` is
  `B (10000 √L - Φ / L)` (`ReciprocalWeightBudget.budget`).
* `weights u lab aux`: the public weights `γ_i = √M_i (1 - βU_i) / √(∑ M_h (1 - βU_h)²)`
  (`adv:gamma`), decoded from the outcome (the child masses `M_i`, `masses`) and the
  auxiliary label (the samples `U_i = √(R_i / M_i)` of the exact child radii,
  clipped to `[0, 1]`, `observations`); weight one unless the outcome erases a band
  with two nonempty children.  They are positive (`weights_pos`).
* `erasure`: the geometry of a two-child band erasure as a
  `ReciprocalWeightBudget.Erasure` (mass conservation, `3/4` contraction, potential
  bounds, and the weighted loss `Φ ≤ Φ_- + Φ_+ + 2 d √L`).
* `samples_mean`, `samples_second`: on a reached two-child fiber the weights are the
  reciprocal weights of the actual samples, with `E U_i = Φ_i / M_i^{3/2}` and
  `E U_i² ≤ E U_i`.
* `continuation_saved`: for every family of child vectors bounded by the child
  budgets, the expected continuation load is at most `budget - B Φ / (10 L)`:
  terminal outcomes, two children with a small (reciprocal estimate) or large
  erasure, and one empty child.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.PublicCellSeeds MonoidProduct.Tropical.NeighborORContinuation
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot sampleTick)

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ}

/-- The recursion budget coefficient `κ = 10^4 (1 + cr)`. -/
noncomputable def kap : ℝ := 10 ^ 4 * (1 + cr)

theorem kap_pos : 0 < kap := by
  unfold kap
  linarith [cr_pos]

variable (A rec) in
/-- The budget `B (10000 √L - Φ / L)` of a subhost at an input. -/
noncomputable def budget (B : ℝ) (u : State) (x : X) : ℝ :=
  ReciprocalWeightBudget.budget B (rank u) (phi A rec x u)

/-! ## Public reciprocal weights -/

/-- The two child masses named by an outcome. -/
noncomputable def masses (u : State) : Lab → Fin 2 → ℝ
  | .term _ => ![0, 0]
  | .erase w v => ![((w - u.1 : ℕ) : ℝ), ((u.2 - v : ℕ) : ℝ)]

/-- The decoded sample `√(R / m)` of a child sample `(s, e)` (radius `R = e - s`) in a
child of mass `m`, clipped to `[0, 1]`. -/
noncomputable def observe (m : ℕ) : Option (ℕ × ℕ) → ℝ
  | some a => NeighborOr.clip (Real.sqrt (((a.2 - a.1 : ℕ) : ℝ) / m))
  | none => 0

/-- The two decoded samples of an auxiliary label. -/
noncomputable def observations (u : State) : Lab → Option (ℕ × ℕ) × Option (ℕ × ℕ) → Fin 2 → ℝ
  | .term _, _ => ![0, 0]
  | .erase w v, aux => ![observe (w - u.1) aux.1, observe (u.2 - v) aux.2]

/-- **The public reciprocal weights** (`adv:gamma`). -/
noncomputable def weights (u : State) (lab : Lab) (aux : Option (ℕ × ℕ) × Option (ℕ × ℕ))
    (j : Fin 2) : ℝ :=
  match lab with
  | .erase w v =>
    if u.1 < w ∧ v < u.2 then gamma (physicalQ (masses u lab)) (observations u lab aux) j else 1
  | .term _ => 1

theorem observe_range (m : ℕ) (o : Option (ℕ × ℕ)) : 0 ≤ observe m o ∧ observe m o ≤ 1 := by
  cases o with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some a => exact NeighborOr.clip_range _

theorem masses_erase (u : State) (w v : ℕ) :
    masses u (.erase w v) = ![((w - u.1 : ℕ) : ℝ), ((u.2 - v : ℕ) : ℝ)] :=
  rfl

theorem weights_pos (u : State) (lab : Lab) (aux : Option (ℕ × ℕ) × Option (ℕ × ℕ)) (j : Fin 2) :
    0 < weights u lab aux j := by
  cases lab with
  | term b => exact one_pos
  | erase w v =>
    simp only [weights]
    split_ifs with h
    · have hm : ∀ k, 0 < masses u (.erase w v) k := Fin.forall_fin_two.2
        ⟨Nat.cast_pos.2 (Nat.sub_pos_of_lt h.1), Nat.cast_pos.2 (Nat.sub_pos_of_lt h.2)⟩
      exact gamma_pos (fun k => (physicalQ_pos hm k).le) (physicalQ_sum hm)
        (Fin.forall_fin_two.2 ⟨observe_range _ _, observe_range _ _⟩) j (physicalQ_pos hm j)
    · exact one_pos

theorem weights_of_not {u : State} (w v : ℕ) (aux : Option (ℕ × ℕ) × Option (ℕ × ℕ))
    (h : ¬ (u.1 < w ∧ v < u.2)) (j : Fin 2) : weights u (.erase w v) aux j = 1 := by
  simp only [weights, h, ↓reduceIte]

/-! ## An erased band at a pivot -/

section Band

variable {x : X} {u : State}

/-- **An erased band at a pivot**: it contains the pivot, and both of its children are
whole-atom subhosts, at least one of them nonempty. -/
theorem erase_facts (hx : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) :
    u.1 ≤ w ∧ w ≤ pivot u r ∧ pivot u r < v ∧ v ≤ u.2 ∧ (u.1 < w ∨ v < u.2) ∧
      valid A (u.1, w) x ∧ valid A (v, u.2) x := by
  obtain ⟨-, -, haw, hws, hsv, hvb, hwb, hvb', hor, -⟩ :=
    classify_erase hx (NeighborOr.start_pivot_mem hx r) h
  obtain ⟨-, hp2⟩ := NeighborOr.pivot_mem_geom u r
  have hhi := NeighborOr.lt_hi_of_valid hx hp2
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop hhi
  rw [stop_start hhi] at hsv
  exact ⟨haw, hws.trans hsp, hpt.trans_le hsv, hvb, hor, ⟨haw, hx.2.1, hwb⟩,
    ⟨by omega, hvb', hx.2.2⟩⟩

/-- **The geometry of a two-child band erasure**: the children have masses adding up to
`L - d`, at most `3L/4` each, admissible potentials, and lose at most `2 d √L` of
potential. -/
noncomputable def erasure (hx : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) (hl : u.1 < w) (hr : v < u.2) :
    ReciprocalWeightBudget.Erasure (rank u) ((v - w : ℕ) : ℝ) (phi A rec x u) where
  lengths := masses u (.erase w v)
  potentials := ![phi A rec x (u.1, w), phi A rec x (v, u.2)]
  parent_pos := by
    obtain ⟨-, hwp, hpv, -⟩ := erase_facts hx r h
    exact_mod_cast (by simp only [rank]; omega : 0 < rank u)
  erased_nonneg := Nat.cast_nonneg _
  lengths_pos := Fin.forall_fin_two.2
    ⟨Nat.cast_pos.2 (Nat.sub_pos_of_lt hl), Nat.cast_pos.2 (Nat.sub_pos_of_lt hr)⟩
  lengths_sum := by
    obtain ⟨haw, hwp, hpv, hvb, -⟩ := erase_facts hx r h
    have h' : (w - u.1) + (u.2 - v) + (v - w) = rank u := by simp only [rank]; omega
    have hc : ((w - u.1 : ℕ) : ℝ) + ((u.2 - v : ℕ) : ℝ) + ((v - w : ℕ) : ℝ) = (rank u : ℝ) := by
      rw [← Nat.cast_add, ← Nat.cast_add, h']
    simp only [masses_erase, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  contraction := by
    obtain ⟨h1, h2⟩ := band_contract hx r h
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [masses_erase, Matrix.cons_val_zero]
      exact_mod_cast h1
    · simp only [masses_erase, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact_mod_cast h2
  potential_nonneg := phi_nonneg u
  potential_bounds := by
    obtain ⟨-, -, -, -, -, hvl, hvr⟩ := erase_facts hx r h
    exact Fin.forall_fin_two.2 ⟨⟨phi_nonneg _, phi_le hvl⟩, ⟨phi_nonneg _, phi_le hvr⟩⟩
  loss := by
    have hloss := phi_loss hx (NeighborOr.start_pivot_mem hx r) h
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hloss

end Band

/-! ## Samples on a reached two-child fiber -/

section Samples

variable {x : X} {u : State}

variable (A rec) in
/-- The normalized sample `√(R / m)` of a child `[lo, lo + m)`: the exact radius `R` in
the child of the atom of a public uniform tick. -/
noncomputable def usample {N : ℕ} (lo m : ℕ) (σ : Seed N) (x : X) : ℝ :=
  Real.sqrt (((rad A rec (lo + m) x (A.start x (sampleTick σ lo m)) -
    A.start x (sampleTick σ lo m) : ℕ) : ℝ) / m)

open Classical in
theorem usample_range {N lo m : ℕ} (hv : valid A (lo, lo + m) x) (hm : 0 < m) (σ : Seed N) :
    0 ≤ usample A rec lo m σ x ∧ usample A rec lo m σ x ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  obtain ⟨h1, -⟩ := NeighborOr.sampleTick_mem σ (lo := lo) hm
  have hs := NeighborOr.start_ge hv h1
  have hr : rad A rec (lo + m) x (A.start x (sampleTick σ lo m)) ≤ lo + m :=
    Finset.sup_le fun _ he => (mem_filter.1 he).2.2.1
  dsimp only at hs
  rw [usample, Real.sqrt_le_one, div_le_one (by exact_mod_cast hm)]
  exact_mod_cast (by omega : rad A rec (lo + m) x (A.start x (sampleTick σ lo m)) -
    A.start x (sampleTick σ lo m) ≤ m)

/-- **Mean of the normalized sample**: `E √(R / m) = Φ / m^{3/2}`. -/
theorem usample_mean {N lo m : ℕ} (hv : valid A (lo, lo + m) x) (hm : 0 < m) (hmN : m ≤ N) :
    ∑ σ : Seed N, weight _ σ * usample A rec lo m σ x =
      phi A rec x (lo, lo + m) / (m * Real.sqrt m) := by
  refine (sample_expect' hv hm hmN
    fun s => Real.sqrt (((rad A rec (lo + m) x s - s : ℕ) : ℝ) / m)).trans ?_
  simp only [phi, Real.sqrt_div' _ (Nat.cast_nonneg m), ← mul_div_assoc, ← sum_div, div_div,
    mul_comm (Real.sqrt (m : ℝ))]

variable (A rec) in
/-- The two normalized samples of the children `[a, w)` and `[v, b)` of an erased band. -/
noncomputable def samples (u : State) (w v : ℕ) (t : Seed (rank u) × Seed (rank u)) (x : X) :
    Fin 2 → ℝ :=
  ![usample A rec u.1 (w - u.1) t.1 x, usample A rec v (u.2 - v) t.2 x]

/-- The left child, as a subhost `[lo, lo + m)`. -/
theorem valid_left' {w : ℕ} (haw : u.1 ≤ w) (hv : valid A (u.1, w) x) :
    valid A (u.1, u.1 + (w - u.1)) x := by
  rwa [Nat.add_sub_cancel' haw]

/-- The right child, as a subhost `[lo, lo + m)`. -/
theorem valid_right' {v : ℕ} (hvb : v ≤ u.2) (hv : valid A (v, u.2) x) :
    valid A (v, v + (u.2 - v)) x := by
  rwa [Nat.add_sub_cancel' hvb]

theorem samples_range (hx : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) (hl : u.1 < w) (hr : v < u.2)
    (t : Seed (rank u) × Seed (rank u)) (j : Fin 2) :
    0 ≤ samples A rec u w v t x j ∧ samples A rec u w v t x j ≤ 1 := by
  obtain ⟨haw, -, -, hvb, -, hvl, hvr⟩ := erase_facts hx r h
  revert j
  exact Fin.forall_fin_two.2 ⟨usample_range (valid_left' haw hvl) (Nat.sub_pos_of_lt hl) t.1,
    usample_range (valid_right' hvb hvr) (Nat.sub_pos_of_lt hr) t.2⟩

/-- **On a reached two-child fiber the public weights are the reciprocal weights of
the actual samples.** -/
theorem weights_reached (hx : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) (hl : u.1 < w) (hr : v < u.2)
    (t : Seed (rank u) × Seed (rank u)) (j : Fin 2) :
    weights u (.erase w v) (auxiliary A rec u r t x) j =
      gamma (physicalQ (masses u (.erase w v))) (samples A rec u w v t x) j := by
  have ha : auxiliary A rec u r t x = (some (childSample A rec u.1 (w - u.1) t.1 x),
      some (childSample A rec v (u.2 - v) t.2 x)) := by
    simp only [auxiliary, h, hl, hr, ↓reduceIte]
  have hs := samples_range hx r h hl hr t
  have ho : observations u (.erase w v) (auxiliary A rec u r t x) = samples A rec u w v t x := by
    rw [ha]
    funext k
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact NeighborOr.clip_eq (y := usample A rec u.1 (w - u.1) t.1 x) (hs 0).1 (hs 0).2
    · exact NeighborOr.clip_eq (y := usample A rec v (u.2 - v) t.2 x) (hs 1).1 (hs 1).2
  simp only [weights, hl, hr, and_self, ↓reduceIte, ho]

/-- **First moments**: `E U_i = Φ_i / M_i^{3/2}` under the public product seed. -/
theorem samples_mean (hx : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) (hl : u.1 < w) (hr : v < u.2) (j : Fin 2) :
    StochasticWeights.expect (weight (Seed (rank u) × Seed (rank u)))
        (fun t => samples A rec u w v t x j) =
      physicalF (masses u (.erase w v)) ![phi A rec x (u.1, w), phi A rec x (v, u.2)] j := by
  obtain ⟨haw, hwp, hpv, hvb, -, hvl, hvr⟩ := erase_facts hx r h
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have hm := usample_mean (rec := rec) (N := rank u) (valid_left' haw hvl)
      (Nat.sub_pos_of_lt hl) (by simp only [rank]; omega)
    rw [Nat.add_sub_cancel' haw] at hm
    simp only [StochasticWeights.expect, samples, Matrix.cons_val_zero, physicalF, masses_erase]
    exact (NeighborOr.expect_fst
      (fun σ : Seed (rank u) => usample A rec u.1 (w - u.1) σ x)).trans hm
  · have hm := usample_mean (rec := rec) (N := rank u) (valid_right' hvb hvr)
      (Nat.sub_pos_of_lt hr) (by simp only [rank]; omega)
    rw [Nat.add_sub_cancel' hvb] at hm
    simp only [StochasticWeights.expect, samples, Matrix.cons_val_one, Matrix.cons_val_zero,
      physicalF, masses_erase]
    exact (NeighborOr.expect_snd
      (fun σ : Seed (rank u) => usample A rec v (u.2 - v) σ x)).trans hm

/-- **Second moments**: `E U_i² ≤ E U_i`. -/
theorem samples_second (hx : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) (hl : u.1 < w) (hr : v < u.2) (j : Fin 2) :
    StochasticWeights.expect (weight (Seed (rank u) × Seed (rank u)))
        (fun t => samples A rec u w v t x j ^ 2) ≤
      physicalF (masses u (.erase w v)) ![phi A rec x (u.1, w), phi A rec x (v, u.2)] j := by
  rw [← samples_mean hx r h hl hr j]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ t)
  have hs := samples_range hx r h hl hr t j
  exact pow_le_of_le_one hs.1 hs.2 two_ne_zero

end Samples

/-! ## The continuation -/

variable {x : X} {u : State}

/-- A family bounded by the budget of an empty subhost has zero load. -/
theorem load_eq_zero {I : Type} [Fintype I] {B : ℝ} {w : State} (hw : rank w = 0)
    (F : Family X I) (y : X) (h : F.load y ≤ budget A rec B w y) : F.load y = 0 := by
  have hz : budget A rec B w y = 0 := by simp [budget, ReciprocalWeightBudget.budget, hw]
  exact le_antisymm (hz ▸ h) (F.load_nonneg y)

/-- **The continuation ledger** (`adv:erasure`): for every family of child vectors
bounded by the child budgets on valid inputs, the expected load of the actual
continuation at a primary seed is at most the parent budget minus `B Φ / (10 L)`.
No feasibility of the children is assumed. -/
theorem continuation_saved [Finite X] {I : Type} [Fintype I] {B : ℝ} (hB : 0 ≤ B)
    (h17 : 17 ≤ rank u) (child : State → Family X I)
    (hchild : ∀ w, rank w < rank u → ∀ y, valid A w y → (child w).load y ≤ budget A rec B w y)
    (r : Fin (qLen u)) (hx : valid A u x) :
    ∑ t : Seed (rank u) × Seed (rank u), weight _ t *
      (NeighborORRecursion.branchFamily (cip A rec) u (branch u (primary A rec u r x))
        (weights u (primary A rec u r x) (auxiliary A rec u r t x)) child).load x ≤
      budget A rec B u x - B * phi A rec x u / rank u / 10 := by
  let := Fintype.ofFinite X
  have hL : (0 : ℝ) < rank u := by exact_mod_cast (by omega : 0 < rank u)
  have hP := phi_le (rec := rec) hx
  have hpe := NeighborOr.pivot_eq u r
  have hrr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  unfold budget
  cases hprim : primary A rec u r x with
  | term b =>
    simp only [branch, NeighborORRecursion.branchFamily, NeighborORPreparation.zeroFamily_load,
      mul_zero, sum_const_zero]
    exact ReciprocalWeightBudget.terminal_continuation hL hP hB
  | erase w v =>
    obtain ⟨haw, hwp, hpv, hvb, hor, hvl, hvr⟩ := erase_facts hx r hprim
    simp only [branch, NeighborORRecursion.branchFamily]
    have hl := hchild _ (by simp only [rank]; omega) x hvl
    have hr := hchild _ (by simp only [rank]; omega) x hvr
    by_cases h0 : u.1 < w
    · by_cases h1 : v < u.2
      · let E := erasure hx r hprim h0 h1
        simp only [weights_reached hx r hprim h0 h1]
        have hl' : (child (u.1, w)).load x ≤ physicalChildProfile B E.lengths E.potentials 0 := hl
        have hr' : (child (v, u.2)).load x ≤ physicalChildProfile B E.lengths E.potentials 1 := hr
        by_cases hd : 8 * (v - w) ≤ rank u
        · have hcl := band_large hx r hprim hd
          have hq : ∀ j, 1 / 4 ≤ physicalQ E.lengths j := by
            refine ReciprocalWeightBudget.proportion_lower E (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
            · change (rank u : ℝ) ≤ 4 * ((w - u.1 : ℕ) : ℝ)
              exact_mod_cast hcl.1
            · change (rank u : ℝ) ≤ 4 * ((u.2 - v : ℕ) : ℝ)
              exact_mod_cast hcl.2
          exact NeighborORRecursion.small_continuation_expected_load E hB hq (weight _)
            (fun t => samples A rec u w v t x) (weight_nonneg _) (weight_sum _)
            (fun t => samples_range hx r hprim h0 h1 t) (samples_mean hx r hprim h0 h1)
            (samples_second hx r hprim h0 h1) _ _ _ _ x hl' hr'
        · have hd' : (rank u : ℝ) / 8 ≤ ((v - w : ℕ) : ℝ) := by
            have h8 : (rank u : ℝ) ≤ 8 * ((v - w : ℕ) : ℝ) := by
              exact_mod_cast (by omega : rank u ≤ 8 * (v - w))
            linarith
          exact NeighborOr.expect_le_const fun t =>
            NeighborContinuationCases.large_continuation_load E hB hd' hP
              (samples A rec u w v t x) (samples_range hx r hprim h0 h1 t) _ _ _ _ x hl' hr'
      · -- the right child is empty
        have he : v = u.2 := by omega
        simp only [weights_of_not (u := u) w v _ (fun h => h1 h.2)]
        have hz := load_eq_zero (by simp [rank, he]) _ x hr
        have hd' : (rank u : ℝ) / 8 ≤ ((v - w : ℕ) : ℝ) := by
          have h8 : (rank u : ℝ) ≤ 8 * ((v - w : ℕ) : ℝ) := by
            exact_mod_cast (by simp only [rank]; omega : rank u ≤ 8 * (v - w))
          linarith
        have hML : (rank (u.1, w) : ℝ) ≤ rank u - ((v - w : ℕ) : ℝ) := by
          have hc := (Nat.cast_le (α := ℝ)).2
            (by simp only [rank]; omega : rank (u.1, w) + (v - w) ≤ rank u)
          rw [Nat.cast_add] at hc
          linarith
        have hsave := ReciprocalWeightBudget.large_single_child hL hd' hP hB
          (Nat.cast_nonneg _) hML (phi_nonneg (A := A) (rec := rec) (x := x) (u.1, w))
        refine NeighborOr.expect_le_const fun t => (NeighborOr.unit_load_le _ _ _ _ x).trans ?_
        rw [hz, add_zero]
        exact hl.trans hsave
    · -- the left child is empty
      have he : w = u.1 := by omega
      simp only [weights_of_not (u := u) w v _ (fun h => h0 h.1)]
      have hz := load_eq_zero (by simp [rank, he]) _ x hl
      have hd' : (rank u : ℝ) / 8 ≤ ((v - w : ℕ) : ℝ) := by
        have h8 : (rank u : ℝ) ≤ 8 * ((v - w : ℕ) : ℝ) := by
          exact_mod_cast (by simp only [rank]; omega : rank u ≤ 8 * (v - w))
        linarith
      have hML : (rank (v, u.2) : ℝ) ≤ rank u - ((v - w : ℕ) : ℝ) := by
        have hc := (Nat.cast_le (α := ℝ)).2
          (by simp only [rank]; omega : rank (v, u.2) + (v - w) ≤ rank u)
        rw [Nat.cast_add] at hc
        linarith
      have hsave := ReciprocalWeightBudget.large_single_child hL hd' hP hB
        (Nat.cast_nonneg _) hML (phi_nonneg (A := A) (rec := rec) (x := x) (v, u.2))
      refine NeighborOr.expect_le_const fun t => (NeighborOr.unit_load_le _ _ _ _ x).trans ?_
      rw [hz, zero_add]
      exact hr.trans hsave

end MonoidProduct.HiddenAtoms.Cip
