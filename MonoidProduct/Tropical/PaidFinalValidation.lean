import MonoidProduct.Tropical.PaidFinalBlockMass

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Total validation and rich tables for the original final represented block.
Both incident hulls and both gaps are paid on their original supports. -/
namespace MonoidProduct.DyadicNode.PaidFinalValidation
open Tropical.LocalQuery Tropical.ExactHistory PaidPhysicalPayload
open PaidBlockValidation PaidBlockLocator
open PaidCanonical.Context
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

/-- Complete final-block support includes its predecessor and its original
suffix, rather than silently treating the retained last hull as free. -/
def support (p : Option (DyadicNode L)) : Set (Fin (2 ^ L)) :=
  p.elim ∅ (fun v => (v.positions : Set (Fin (2 ^ L)))) ∪ window L (cut p) (2 ^ L)

/-- A final candidate retains all canonical records and its complete path
table. Geometry, both minimal hulls, and both gap flags are checked first. -/
noncomputable def validate (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S) := by
  classical
  exact if h : Geometry p u then
    if predecessorTest letter τ p x = true ∧ minimalTest letter τ u x = true ∧
        (PaidCanonical.gap letter τ (cut p) u.lo x).2 ≠ none ∧
        (PaidCanonical.gap letter τ u.hi (2 ^ L) x).2 ≠ none then
      some (finalWithTable letter τ (cut p) u h.1 h.2 x)
    else none
  else none

/-- The semantic final-block specification includes a genuine predecessor,
genuine current hull, and no intervening or following intrinsic hull. -/
def Valid (letter : S → TMat 4) (τ : ℝ) (p : Option (DyadicNode L))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Prop :=
  PaidBlockValidation.Valid letter τ p u x ∧
    ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L u.hi (2 ^ L)

/-- The total rich validator accepts exactly the final-block specification,
rejecting false hull and gap claims on arbitrary original inputs. -/
theorem validate_ne_none_iff {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : validate letter τ p u x ≠ none ↔ Valid letter τ p u x := by
  classical
  have hp : predecessorTest letter τ p x = true ↔
      ∀ v, p = some v → MinimalSaturated letter x τ v := by
    cases p <;> simp [predecessorTest, minimalTest_exact hL]
  by_cases hg : Geometry p u
  · simp only [validate, dite_eq_left hg]
    simp only [PaidCanonical.gap, ne_eq, validatedGap_eq_none hL]
    simp [hp, minimalTest_exact hL, Valid, PaidBlockValidation.Valid, hg, and_assoc]
  · simp [validate, Valid, PaidBlockValidation.Valid, hg]

/-- Malformed public geometry is rejected without reading the input. -/
theorem validate_bad_geometry (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (hg : ¬ Geometry p u)
    (x : Fin (2 ^ L) → S) : validate letter τ p u x = none := by
  simp [validate, hg]

/-- On a valid final claim, the validator returns precisely the rich original
suffix records and their complete table. -/
theorem validate_eq {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : Valid letter τ p u x) :
    validate letter τ p u x = some (finalWithTable letter τ (cut p) u hv.1.1.1 hv.1.1.2 x) := by
  have hn := (validate_ne_none_iff hL τ p u x).mpr hv
  unfold validate at hn ⊢
  split <;> simp_all

/-- Every table returned on a valid claim is valid on the full original
suffix, including paths crossing the prefix, hull children and final tail. -/
theorem table_valid {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : Valid letter τ p u x) :
    (finalTable letter τ (cut p) u hv.1.1.1 hv.1.1.2 x).Valid τ letter
      (intervalWord x (cut p) (2 ^ L - cut p)
        (by have := hv.1.1.2; have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  apply (finalTiles_tiles (cut p) u hv.1.1.1 hv.1.1.2).foldTables_valid
    (fun b => (hL b).toIsUtri) le_rfl
  intro v hvv
  have hn : ¬ Saturated letter x τ v := by
    rcases List.mem_append.mp hvv with hp | ht
    · exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ _ hv.1.2.2.2 v
        ((mem_orderedCover _ _ v).mp hp)
    · obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hv.1.2.2.1
      rcases List.mem_cons.mp ht with he | ht
      · subst v; exact hl
      rcases List.mem_cons.mp ht with he | ht
      · subst v; exact hr
      exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ _ hv.2 v
        ((mem_orderedCover _ _ v).mp ht)
  simpa only [PaidCanonical.gapTileTable, PaidCanonical.tile,
    validatedTile_of_unsaturated letter τ v x hn, Option.getD_some] using
    PaidCanonical.tileTable_valid hL τ v x hn

/-- The full clean charge includes both minimal-hull checks, all canonical
suffix data, and the final rejection mask. Malformed geometry has zero charge. -/
noncomputable def cost (p : Option (DyadicNode L)) (u : DyadicNode L) : ℝ := by
  classical
  exact if Geometry p u then 2 * (predecessorCost p +
    6 * widthFourSaturationConstant * Real.sqrt (2 ^ u.height) +
    36 * Tropical.WidthThree.fullDualConstant * Real.sqrt ((2 ^ L - cut p : ℕ) : ℝ)) else 0

open Classical in
/-- Arbitrary fixed labels have a constructed factorization for total final
validation, with predecessor support and cleanup cost explicitly included. -/
theorem supported_validate {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validate letter τ p u (read x)) (support p) (cost p u) := by
  classical
  by_cases hg : Geometry p u
  · have hp : HasSupportedDual read (fun x => predecessorTest letter τ p (read x))
        (support p) (predecessorCost p) := by
      cases p with
      | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support none)
      | some v => exact (supported_minimalTest hL read τ v).support_mono Set.subset_union_left
    have hu := (supported_minimalTest hL read τ u).support_mono
      (show (u.positions : Set (Fin (2 ^ L))) ⊆ support p from by
        intro j hj
        have hj' := mem_positions_iff.mp hj
        exact Or.inr (mem_window.mpr ⟨hg.2.trans hj'.1, hj'.2.trans_le u.hi_le_length⟩))
    have hpay :=
      (FinalMass.supported_finalWithTable_local hL read τ (cut p) u hg.1 hg.2).support_mono
      (show (window L (cut p) (2 ^ L) : Set (Fin (2 ^ L))) ⊆ support p from Set.subset_union_right)
    have ho := ((hp.pair hu).pair hpay).output (fun x => validate letter τ p u (read x)) (by
      intro x y he
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      have hpred := congrArg Prod.fst he1
      have hmin := congrArg Prod.snd he1
      have hg' := congrArg (fun z => z.1.1) he2
      have hctx := congrArg (fun z => z.1.2) he2
      have ht := congrArg (fun z :
        (PaidCanonical.Context.Record L × PaidCanonical.Context.Record L) × Option (TMat 4) =>
          z.1.2)
        (Option.some.inj hctx)
      dsimp only at hpred hmin ht he2
      change PaidCanonical.gap letter τ (cut p) u.lo (read x) =
        PaidCanonical.gap letter τ (cut p) u.lo (read y) at hg'
      simp only [validate, dite_eq_left hg, hpred, hmin, hg', ht, he2])
    simpa only [cost, ite_eq_left hg] using ho
  · rw [cost, ite_eq_right hg]
    exact HasSupportedProfile.const read _
      (fun x y => by simp [validate_bad_geometry letter τ p u hg])
      (fun _ => support p)

/-- True final labels satisfy every validation clause, including both original
minimal hulls and the absence of any hull in the prefix gap or final tail. -/
theorem intrinsic_valid {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (h : 0 < hullCount (Saturated letter x τ))
    (u : DyadicNode L) (hq : PaidRightContext.discover letter τ x = some u) :
    Valid letter τ (PaidValidationMass.predecessor (Saturated letter x τ) h
      (hullCount (Saturated letter x τ) - 1)) u x := by
  have he := knownLast_eq_physical_last h (PaidRightContext.discover_sound hL τ x hq)
  refine ⟨?_, PaidRightContext.tail_hullFree hL τ x hq⟩
  rw [he]
  exact PaidValidationMass.intrinsic_valid hL τ x h (by omega)

/-- The complete final validator is charged to the final block's own mass,
including the predecessor, last hull, both gaps, and rejection cleanup. -/
theorem cost_le (P : DyadicNode L → Prop) (h : 0 < hullCount P) :
    cost (PaidValidationMass.predecessor P h (hullCount P - 1))
      (physicalHull P h (hullCount P - 1)) ≤
      336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily P h).mass (hullCount P - 1)) := by
  have hp := PaidValidationMass.predecessorCost_le P h (show hullCount P - 1 < hullCount P by omega)
  have hh := (physicalFamily P h).own_hull_length_le_two_mass le_rfl
  rw [physicalFamily_hullLength] at hh
  have hd := (physicalFamily P h).mass_pos le_rfl
  have hr := sqrt_le_two_sqrt hd.le hh
  have hs := FinalMass.suffix_length_le P h
  rw [← PaidValidationMass.predecessor_cut P h (by omega)] at hs
  have hsr := sqrt_le_two_sqrt hd.le hs
  have hc := Tropical.WidthThree.fullDualConstant_nonneg
  by_cases hg : Geometry (PaidValidationMass.predecessor P h (hullCount P - 1))
      (physicalHull P h (hullCount P - 1))
  · simp only [cost, ite_eq_left hg, widthFourSaturationConstant]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hr
    nlinarith [mul_le_mul_of_nonneg_left hr hc, mul_le_mul_of_nonneg_left hsr hc]
  · simp only [cost, ite_eq_right hg]
    positivity

open Classical in
/-- Genuine fixed predecessor/final-hull fibers carry the actual total
validator with a `336 C₃ sqrt(D)` own-mass profile on original support. -/
theorem supported_intrinsic_validate {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, PaidValidationMass.predecessor (Saturated letter (read x) τ) (h x)
      (hullCount (Saturated letter (read x) τ) - 1) = p)
    (hu : ∀ x, physicalHull (Saturated letter (read x) τ) (h x)
      (hullCount (Saturated letter (read x) τ) - 1) = u) :
    HasSupportedProfile read (fun x => validate letter τ p u (read x)) (fun _ => support p)
      (fun x => 336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass
          (hullCount (Saturated letter (read x) τ) - 1))) := by
  apply (supported_validate hL read τ p u).supportedProfile.mono ?_ (fun _ => Set.Subset.refl _)
  intro x
  have hb := cost_le (Saturated letter (read x) τ) (h x)
  rw [hp x, hu x] at hb
  exact hb

/-- The whole declared support stays in the original interval beginning at
the predecessor's left edge, including the public left-sentinel case. -/
theorem support_subset (p : Option (DyadicNode L)) :
    support p ⊆ (window L (PaidValidationMass.supportStart p) (2 ^ L) : Set (Fin (2 ^ L))) := by
  intro j hj
  rcases hj with hj | hj
  · cases p with
    | none => simp at hj
    | some v =>
      have hj' := mem_positions_iff.mp hj
      exact mem_window.mpr ⟨hj'.1, hj'.2.trans_le v.hi_le_length⟩
  · have hj' := mem_window.mp hj
    have hs : PaidValidationMass.supportStart p ≤ cut p := by
      cases p with
      | none => exact le_rfl
      | some v => exact v.lo_lt_hi.le
    exact mem_window.mpr ⟨hs.trans hj'.1, hj'.2⟩

/-- The complete final validation interval, including its predecessor hull,
has length at most twice the final block's own logical mass. -/
theorem support_span_le (P : DyadicNode L → Prop) (h : 0 < hullCount P) :
    ((2 ^ L - PaidValidationMass.supportStart
      (PaidValidationMass.predecessor P h (hullCount P - 1)) : ℕ) : ℝ) ≤
      2 * (physicalFamily P h).mass (hullCount P - 1) := by
  have hb := (physicalFamily P h).support_length_le_two_mass
    (i := hullCount P - 1) le_rfl
  rw [(physicalFamily P h).physicalCut_last, physicalFamily_N] at hb
  have he : ∀ i, (PaidValidationMass.supportStart
      (PaidValidationMass.predecessor P h i) : ℝ) = (physicalFamily P h).supportLeft i := by
    intro i
    cases i with
    | zero => simp [PaidValidationMass.predecessor, PaidValidationMass.supportStart]
    | succ i => simp [PaidValidationMass.predecessor, PaidValidationMass.supportStart,
        Tropical.PhysicalBlocks.HullFamily.supportLeft, physicalFamily]
  have hs : PaidValidationMass.supportStart
      (PaidValidationMass.predecessor P h (hullCount P - 1)) ≤ 2 ^ L := by
    generalize PaidValidationMass.predecessor P h (hullCount P - 1) = p
    cases p with
    | none => exact Nat.zero_le _
    | some v => exact v.lo_lt_hi.le.trans v.hi_le_length
  rw [Nat.cast_sub hs, he]
  exact hb

end MonoidProduct.DyadicNode.PaidFinalValidation
