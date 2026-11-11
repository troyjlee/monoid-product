import MonoidProduct.Tropical.PaidPhysicalPayload

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Total validation of a claimed predecessor and its following original hull.
The predecessor is queried, rather than supplied as trusted boundary advice.
The predecessor charge is explicit here; `PaidValidationMass` bounds the complete
charge by the following block's own logical mass.
-/
namespace MonoidProduct.DyadicNode.PaidBlockValidation
open Tropical.LocalQuery Tropical.ExactHistory PaidPhysicalPayload
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

/-- A minimal-hull test queries parent and children on the original tree.
Leaves are rejected without a query. -/
noncomputable def minimalTest (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Bool :=
  if h : 0 < u.height then
    saturationBit τ (u.product letter x) &&
      !saturationBit τ ((u.left h).product letter x) &&
      !saturationBit τ ((u.right h).product letter x)
  else false

/-- The actual three tests accept exactly intrinsic minimal saturated hulls. -/
theorem minimalTest_exact {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    minimalTest letter τ u x = true ↔ MinimalSaturated letter x τ u := by
  rw [minimalSaturated_iff_children hL x τ u]
  by_cases h : 0 < u.height
  · simp [minimalTest, h, saturationBit, widestSwitch, Saturated, and_assoc]
  · simp [minimalTest, h]

/-- Paid minimal-hull testing has original-node support and cost at most
`6 K₄ sqrt(length)`, including the final Boolean output mask. -/
theorem supported_minimalTest {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => minimalTest letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (6 * widthFourSaturationConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  have hK := widthFourSaturationConstant_nonneg
  by_cases h : 0 < u.height
  · have hl := (supported_widthFour_nodeSaturation hL read τ (u.left h)).support_mono
      (u.left_below h).2
    have hr := (supported_widthFour_nodeSaturation hL read τ (u.right h)).support_mono
      (u.right_below h).2
    have hp := ((supported_widthFour_nodeSaturation hL read τ u).pair hl).pair hr
    have ho := hp.output (fun x => minimalTest letter τ u (read x)) (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      simp only [minimalTest, dite_eq_left h, he.1.1, he.1.2, he.2])
    apply ho.cost_mono
    have hs : Real.sqrt (2 ^ (u.height - 1)) ≤ Real.sqrt (2 ^ u.height) :=
      Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    change 2 * (widthFourSaturationConstant * Real.sqrt (2 ^ u.height) +
      widthFourSaturationConstant * Real.sqrt (2 ^ (u.height - 1)) +
      widthFourSaturationConstant * Real.sqrt (2 ^ (u.height - 1))) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hs hK]
  · exact (HasSupportedProfile.const read _ (fun x y => by simp [minimalTest, h])
      (fun _ => (u.positions : Set (Fin (2 ^ L))))).mono
      (fun _ => by positivity) (fun _ => Set.Subset.refl _)

/-- A claimed left sentinel has source zero; a claimed predecessor uses its
actual right endpoint, never its midpoint. -/
def cut (p : Option (DyadicNode L)) : ℕ := p.elim 0 hi

/-- Public geometry is checked before any input query. The current hull must
be nonleaf and the predecessor must end before it begins. -/
def Geometry (p : Option (DyadicNode L)) (u : DyadicNode L) : Prop :=
  0 < u.height ∧ cut p ≤ u.lo

/-- Predecessor validation accepts the public left sentinel, or actually tests
the claimed original predecessor for intrinsic minimality. -/
noncomputable def predecessorTest (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) : Bool :=
  p.elim true (fun v => minimalTest letter τ v x)

/-- Total claimed-block output. Malformed geometry is rejected before the
paid branch. A successful branch validates both hull identities and the entire
intervening gap, and returns the actual capped gap-plus-current-hull matrix. -/
noncomputable def validate (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : Option (TMat 4) := by
  classical
  exact if h : Geometry p u then
    if predecessorTest letter τ p x && minimalTest letter τ u x then
      (payload letter τ (cut p) u h.1 x).2 else none
  else none

/-- Malformed public geometry returns rejection, independently of input. -/
theorem validate_bad_geometry (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (h : ¬ Geometry p u)
    (x : Fin (2 ^ L) → S) : validate letter τ p u x = none := by
  simp [validate, h]

/-- Semantic validity requires a real predecessor (or the left sentinel), a
real current hull, and no original minimal hull wholly between them. These are
correctness predicates, not promises supplied to the total validator. -/
def Valid (letter : S → TMat 4) (τ : ℝ) (p : Option (DyadicNode L))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Prop :=
  Geometry p u ∧ (∀ v, p = some v → MinimalSaturated letter x τ v) ∧
    MinimalSaturated letter x τ u ∧
    ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L (cut p) u.lo

/-- Successful validation is equivalent to the complete predecessor, hull,
and hull-free-gap specification. False claims are rejected on arbitrary inputs. -/
theorem validate_ne_none_iff {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    validate letter τ p u x ≠ none ↔ Valid letter τ p u x := by
  classical
  by_cases hg : Geometry p u
  · have hp : predecessorTest letter τ p x = true ↔
        ∀ v, p = some v → MinimalSaturated letter x τ v := by
      cases p <;> simp [predecessorTest, minimalTest_exact hL]
    by_cases ht : predecessorTest letter τ p x = true ∧ minimalTest letter τ u x = true
    · have hu := (minimalTest_exact hL τ u x).mp ht.2
      simp only [validate, dite_eq_left hg, Bool.and_eq_true, ht, and_self, ite_true]
      rw [payload, PaidCanonical.hull_exact hL τ u hg.1 x hu]
      change joinTiles τ (validatedGap letter τ (cut p) u.lo x) (some _) ≠ none ↔ _
      rw [ne_eq, joinTiles_eq_none]
      simp only [reduceCtorEq, or_false, validatedGap_eq_none hL]
      exact ⟨fun hgap => ⟨hg, hp.mp ht.1, hu, hgap⟩, fun hv => hv.2.2.2⟩
    · simp only [validate, dite_eq_left hg, Bool.and_eq_true, ht, ite_false, ne_eq,
        not_true_eq_false, false_iff]
      intro hv
      exact ht ⟨hp.mpr hv.2.1, (minimalTest_exact hL τ u x).mpr hv.2.2.1⟩
  · simp [validate_bad_geometry letter τ p u hg x, Valid, hg]

/-- On every accepted claim the returned value is exactly the capped original
interval product, including positive paths crossing the gap/hull boundary. -/
theorem validate_exact {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : Valid letter τ p u x) :
    validate letter τ p u x = some (Tropical.CappedProduct.cap τ
      (intervalProduct letter x (cut p) u.hi
        (hv.1.2.trans u.lo_lt_hi.le) u.hi_le_length)) := by
  have hp : predecessorTest letter τ p x = true := by
    cases p with
    | none => rfl
    | some v => exact (minimalTest_exact hL τ v x).mpr (hv.2.1 v rfl)
  simp only [validate, dite_eq_left hv.1, hp,
    (minimalTest_exact hL τ u x).mpr hv.2.2.1, Bool.and_self, ite_true]
  exact payload_exact hL τ _ _ hv.1.1 hv.1.2 x hv.2.2.2 hv.2.2.1

/-- The cost of checking the predecessor is retained explicitly; the public
left sentinel requires no oracle query. -/
noncomputable def predecessorCost (p : Option (DyadicNode L)) : ℝ :=
  p.elim 0 (fun v => 6 * widthFourSaturationConstant * Real.sqrt (2 ^ v.height))

/-- All queried records lie in the claimed predecessor or the following
original gap-plus-hull interval. -/
def support (p : Option (DyadicNode L)) (u : DyadicNode L) : Set (Fin (2 ^ L)) :=
  p.elim ∅ (fun v => (v.positions : Set (Fin (2 ^ L)))) ∪ window L (cut p) u.hi

/-- Complete clean validation charge, including the final answer mask.
Malformed public geometry has zero charge, before any input is inspected. -/
noncomputable def cost (p : Option (DyadicNode L)) (u : DyadicNode L) : ℝ := by
  classical
  exact if Geometry p u then 2 * (predecessorCost p +
    6 * widthFourSaturationConstant * Real.sqrt (2 ^ u.height) +
    (16 * Tropical.WidthThree.fullDualConstant * Real.sqrt ((u.lo - cut p : ℕ) : ℝ) +
      4 * Tropical.WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height))) else 0

/-- Total validation has a constructed supported clean factorization on every
input, without predecessor or current-hull truth promises. Its explicit cost
includes the predecessor, gap and hull queries and a final output mask. -/
theorem supported_validate {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validate letter τ p u (read x))
      (support p u) (cost p u) := by
  classical
  by_cases hg : Geometry p u
  · have hp : HasSupportedDual read (fun x => predecessorTest letter τ p (read x))
        (support p u) (predecessorCost p) := by
      cases p with
      | none =>
        exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support none u)
      | some v =>
        exact (supported_minimalTest hL read τ v).support_mono Set.subset_union_left
    have hu := (supported_minimalTest hL read τ u).support_mono
      (show (u.positions : Set (Fin (2 ^ L))) ⊆ support p u from by
        intro i hi
        apply Or.inr
        rw [Finset.mem_coe, mem_positions_iff] at hi
        exact mem_window.mpr ⟨hg.2.trans hi.1, hi.2⟩)
    have hpay := (supported_payload hL read τ (cut p) u hg.1 hg.2).support_mono
      (show (window L (cut p) u.hi : Set (Fin (2 ^ L))) ⊆ support p u from
        Set.subset_union_right)
    have hout := ((hp.pair hu).pair hpay).output
      (fun x => validate letter τ p u (read x)) (by
        intro x y he
        simp only [Prod.mk.injEq] at he
        simp only [validate, dite_eq_left hg, he.1.1, he.1.2, he.2])
    simpa only [cost, ite_eq_left hg] using hout
  · have hc := HasSupportedProfile.const read (fun x => validate letter τ p u (read x))
      (fun x y => by simp [validate_bad_geometry letter τ p u hg]) (fun _ => support p u)
    rw [cost, ite_eq_right hg]
    exact hc

/-- Public count of the entire declared query support, including the claimed
predecessor. This is computed from geometry without reading any input record. -/
def supportSize (p : Option (DyadicNode L)) (u : DyadicNode L) : ℕ :=
  ((p.elim ∅ positions) ∪ window L (cut p) u.hi).card

/-- Budgeted total validator. An oversized declared support is rejected before
running any of the original-input tests. -/
noncomputable def budgeted (letter : S → TMat 4) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  if supportSize p u ≤ B then validate letter τ p u x else none

/-- Budgeted acceptance is exactly semantic validity together with the public
support bound; it never silently discards predecessor support. -/
theorem budgeted_ne_none_iff {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (B : ℕ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    budgeted letter τ B p u x ≠ none ↔ supportSize p u ≤ B ∧ Valid letter τ p u x := by
  by_cases hb : supportSize p u ≤ B <;>
    simp [budgeted, hb, validate_ne_none_iff hL]

/-- The public support-budget guard costs no queries. Rejected budgets have
zero clean load; accepted budgets retain the entire constructed local profile. -/
theorem supported_budgeted {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => budgeted letter τ B p u (read x))
      (support p u) (if supportSize p u ≤ B then cost p u else 0) := by
  classical
  by_cases hb : supportSize p u ≤ B
  · simpa only [budgeted, ite_eq_left hb] using supported_validate hL read τ p u
  · simp only [budgeted, ite_eq_right hb]
    exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support p u)

end MonoidProduct.DyadicNode.PaidBlockValidation
