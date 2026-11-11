import MonoidProduct.Tropical.PaidBlockValidation

set_option linter.style.header false

/-! # Whole-block validation charged to its own logical mass

Both incident hulls, not just the represented payload, are paid. The previous
hull has length at most twice the following block's mass. Public support caps
are checked before the validator; no unknown geometry is supplied for free.
-/
namespace MonoidProduct.DyadicNode.PaidValidationMass
open PaidBlockLocator MidpointHullSearch Tropical.LocalQuery PaidPhysicalPayload
open PaidBlockValidation
variable {L : ℕ}

/-- The original predecessor hull, with the first block represented by the
public left sentinel. This map is used only in correctness specifications. -/
noncomputable def predecessor (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) : Option (DyadicNode L) := if i = 0 then none else some (physicalHull S h (i - 1))

/-- The predecessor's physical source agrees with the paid boundary source. -/
theorem predecessor_cut (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S) :
    cut (predecessor S h i) = source (physicalBoundary S h i) := by
  cases i with
  | zero => rfl
  | succ i =>
    have hi' : i < hullCount S - 1 := by omega
    simp [predecessor, cut, physicalBoundary, hi', source]

/-- The full predecessor check is charged to the following block's own mass,
including the zero-query left sentinel. -/
theorem predecessorCost_le (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S) :
    predecessorCost (predecessor S h i) ≤
      48 * Tropical.WidthThree.fullDualConstant * Real.sqrt ((physicalFamily S h).mass i) := by
  have hC := Tropical.WidthThree.fullDualConstant_nonneg
  cases i with
  | zero => simp only [predecessor, ite_true, predecessorCost, Option.elim_none]; positivity
  | succ i =>
    have hh := (physicalFamily S h).left_incident_length_le_two_mass
      (show i < hullCount S - 1 by omega)
    rw [physicalFamily_hullLength] at hh
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
    have hs := sqrt_le_two_sqrt
      (physicalFamily S h |>.mass_pos (show i + 1 ≤ hullCount S - 1 by omega)).le hh
    simp only [predecessor, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      predecessorCost, Option.elim_some, widthFourSaturationConstant]
    nlinarith [mul_le_mul_of_nonneg_left hs hC]

/-- A true unknown block's total validation cost is bounded by its own mass.
The constant includes both incident hulls, the complete gap and output cleanup. -/
theorem cost_le (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S - 1) :
    cost (predecessor S h i) (physicalHull S h i) ≤
      272 * Tropical.WidthThree.fullDualConstant * Real.sqrt ((physicalFamily S h).mass i) := by
  classical
  have hC := Tropical.WidthThree.fullDualConstant_nonneg
  have hp := predecessorCost_le S h (show i < hullCount S by omega)
  have hD := (physicalFamily S h).mass_pos hi.le
  have hh := (physicalFamily S h).own_hull_length_le_two_mass hi.le
  rw [physicalFamily_hullLength] at hh
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
  have hs := sqrt_le_two_sqrt hD.le hh
  have hg := source_gap_length_le S h hi
  rw [← predecessor_cut S h (by omega)] at hg
  have hgs := sqrt_le_two_sqrt hD.le hg
  by_cases he : Geometry (predecessor S h i) (physicalHull S h i)
  · simp only [cost, ite_eq_left he, widthFourSaturationConstant]
    nlinarith [mul_le_mul_of_nonneg_left hs hC, mul_le_mul_of_nonneg_left hgs hC]
  · simp only [cost, ite_eq_right he]
    positivity

/-- Public left edge of the complete validation support, including predecessor. -/
def supportStart (p : Option (DyadicNode L)) : ℕ := p.elim 0 lo

/-- Public span of the complete claimed validation support. Malformed geometry
is separately rejected by the total validator. -/
def span (p : Option (DyadicNode L)) (u : DyadicNode L) : ℕ := u.hi - supportStart p

/-- The full support span of a true unknown block is at most twice its own
logical mass, including the predecessor hull rather than just the payload. -/
theorem span_le (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S - 1) :
    (span (predecessor S h i) (physicalHull S h i) : ℝ) ≤
      2 * (physicalFamily S h).mass i := by
  have hb := (physicalFamily S h).support_length_le_two_mass hi.le
  rw [(physicalFamily S h).physicalCut_succ hi] at hb
  cases i with
  | zero =>
    simpa only [span, predecessor, ite_true, supportStart, Option.elim_none,
      Nat.sub_zero, Tropical.PhysicalBlocks.HullFamily.supportLeft, sub_zero,
      physicalFamily] using hb
  | succ i =>
    have hs := (physicalFamily S h).separated i (i + 1) (by omega) hi.le
    have hp := (physicalHull S h i).lo_lt_hi
    have hnat : (physicalHull S h i).lo ≤ (physicalHull S h (i + 1)).hi := by
      change ((physicalHull S h i).hi : ℝ) ≤ (physicalHull S h (i + 1)).lo at hs
      have hn : (physicalHull S h i).hi ≤ (physicalHull S h (i + 1)).lo := by exact_mod_cast hs
      exact hp.le.trans (hn.trans (physicalHull S h (i + 1)).lo_lt_hi.le)
    simpa only [span, predecessor, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      supportStart, Option.elim_some, Nat.cast_sub hnat,
      Tropical.PhysicalBlocks.HullFamily.supportLeft, physicalFamily] using hb

/-- The actual queried finite support fits its public span. The predecessor
and following gap meet at a boundary, so no unrelated positions are included. -/
theorem supportSize_le_span (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hg : Geometry p u) : supportSize p u ≤ span p u := by
  have hsub : p.elim ∅ positions ∪ window L (cut p) u.hi ⊆
      window L (supportStart p) u.hi := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · cases p with
      | none => simp at hj
      | some v =>
        have hm := mem_positions_iff.mp hj
        have he : v.hi ≤ u.lo := hg.2
        exact mem_window.mpr ⟨hm.1, hm.2.trans_le (he.trans u.lo_lt_hi.le)⟩
    · have hm := mem_window.mp hj
      have hs : supportStart p ≤ cut p := by
        cases p with
        | none => exact le_rfl
        | some v => exact v.lo_lt_hi.le
      exact mem_window.mpr ⟨hs.trans hm.1, hm.2⟩
  exact (Finset.card_le_card hsub).trans (card_window_le L _ _)

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- The true original predecessor/current hull pair satisfies the entire
validator specification, with no separately assumed absence or minimality. -/
theorem intrinsic_valid {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    {i : ℕ} (hi : i < hullCount (Saturated letter x τ)) :
    Valid letter τ (predecessor (Saturated letter x τ) h i)
      (physicalHull (Saturated letter x τ) h i) x := by
  have hmin := physicalHull_minimal (Saturated letter x τ) h i
  have hheight : 0 < (physicalHull (Saturated letter x τ) h i).height := by
    by_contra hn
    exact not_saturated_leaf hL x τ _ (by omega) hmin.1
  refine ⟨⟨hheight, ?_⟩, ?_, hmin, ?_⟩
  · rw [predecessor_cut _ h hi]
    exact source_le_hull _ h hi
  · intro v hv
    by_cases hz : i = 0
    · simp [predecessor, hz] at hv
    · simp only [predecessor, ite_eq_right hz, Option.some.injEq] at hv
      rw [← hv]
      exact physicalHull_minimal _ h _
  · rw [predecessor_cut _ h hi]
    exact source_gap_hullFree _ h hi

/-- A true unknown block fits any public support budget at least twice its
logical mass. This discharges the extra budget gate for genuine labels. -/
theorem intrinsic_budget_accepts {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) {i B : ℕ}
    (hi : i < hullCount (Saturated letter x τ) - 1)
    (hB : 2 * (physicalFamily (Saturated letter x τ) h).mass i ≤ B) :
    budgeted letter τ B (predecessor (Saturated letter x τ) h i)
      (physicalHull (Saturated letter x τ) h i) x ≠ none := by
  rw [budgeted_ne_none_iff hL]
  have hv := intrinsic_valid hL τ x h (show i < hullCount (Saturated letter x τ) by omega)
  refine ⟨?_, hv⟩
  have hs := supportSize_le_span _ _ hv.1
  have hb := span_le (Saturated letter x τ) h hi
  have hc : (supportSize (predecessor (Saturated letter x τ) h i)
      (physicalHull (Saturated letter x τ) h i) : ℝ) ≤ B :=
    (Nat.cast_le.mpr hs).trans (hb.trans hB)
  exact_mod_cast hc

open Classical in
/-- True fixed retained labels give a complete validation profile at
`272 C₃ sqrt(D)`. The inputwise mass and ordinal are proof-side only. -/
theorem supported_intrinsic_validate {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, predecessor (Saturated letter (read x) τ) (h x) (i x) = p)
    (hu : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    Tropical.ExactHistory.HasSupportedProfile read
      (fun x => validate letter τ p u (read x)) (fun _ => support p u)
      (fun x => 272 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x)))  := by
  classical
  apply (supported_validate hL read τ p u).supportedProfile.mono ?_
    (fun _ => Set.Subset.refl _)
  intro x
  have hb := cost_le (Saturated letter (read x) τ) (h x) (hi x)
  rw [hp x, hu x] at hb
  exact hb

open Classical in
/-- The query-free public support gate preserves the genuine block's own-mass
profile; rejecting a claimed budget has zero load. -/
theorem supported_intrinsic_budgeted {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, predecessor (Saturated letter (read x) τ) (h x) (i x) = p)
    (hu : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    Tropical.ExactHistory.HasSupportedProfile read
      (fun x => budgeted letter τ B p u (read x)) (fun _ => support p u)
      (fun x => 272 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  apply (supported_budgeted hL read τ B p u).supportedProfile.mono ?_
    (fun _ => Set.Subset.refl _)
  intro x
  by_cases he : supportSize p u ≤ B
  · rw [ite_eq_left he]
    have hb := cost_le (Saturated letter (read x) τ) (h x) (hi x)
    rw [hp x, hu x] at hb
    exact hb
  · rw [ite_eq_right he]
    have := Tropical.WidthThree.fullDualConstant_nonneg
    positivity

end MonoidProduct.DyadicNode.PaidValidationMass
