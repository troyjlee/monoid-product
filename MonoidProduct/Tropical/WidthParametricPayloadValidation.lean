import MonoidProduct.Tropical.WidthParametricPayload
import MonoidProduct.Tropical.PaidValidationMass

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Total arbitrary-width block validation from smaller-width retained outputs.
All tests read the original record oracle; predecessor and current hull claims
are checked on arbitrary inputs, and the final matrix projection is charged.
Stored path-table semantics and the full width recursion are not assumed. -/
namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation
open QuantumQueryComplexity DyadicNode Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ} (H : SmallerOutput S k)

/-- The strict-saturation projection is charged a norm-two mask on the two
retained shorter calls, giving coefficient four times the smaller coefficient. -/
noncomputable def saturationConstant : ℝ := 4 * H.coefficient

/-- The constructed saturation coefficient is nonnegative. -/
theorem saturationConstant_nonneg : 0 ≤ saturationConstant H :=
  mul_nonneg (by norm_num) H.nonneg

open Classical in
/-- Actual original-node saturation is determined by the retained validated
tile, with its norm-two output mask and unchanged original support. -/
theorem supported_nodeSaturation {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L)))
      (saturationConstant H * Real.sqrt (2 ^ u.height)) := by
  have ht := (supported_tile H hL read τ u).output
    (fun x => saturationBit τ (u.product letter (read x))) (by
      intro x y he
      have hv := congrArg Prod.snd he
      apply Bool.eq_iff_iff.mpr
      rw [saturationBit_product_eq_true, saturationBit_product_eq_true,
        ← validatedTile_eq_none, ← validatedTile_eq_none]
      exact congrArg (fun a => a = none) hv |>.to_iff)
  convert ht using 1; unfold saturationConstant; ring

/-- Retain the entire ordered gap transcript, retained hull-child records,
and their capped matrix multiplication. -/
noncomputable def payload (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (hu : 0 < u.height) (x : Fin (2 ^ L) → S) :=
  let g := WidthParametricPayload.gap H letter τ a u.lo x
  let h := WidthParametricPayload.hull H letter τ u hu x
  ((g, h), joinTiles τ g.2 h.2)

open Classical in
/-- A represented gap-plus-hull payload has original-interval support and
clean cost `16 C sqrt(gap length) + 4 C sqrt(hull length)`.
The final matrix is a readout of the retained smaller outputs. -/
theorem supported_payload {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (hu : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => payload H letter τ a u hu (read x))
      (window L a u.hi : Set (Fin (2 ^ L)))
      (16 * H.coefficient * Real.sqrt ((u.lo - a : ℕ) : ℝ) +
        4 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  classical
  have hg := (WidthParametricPayload.supported_gap H hL read τ a u.lo
    (u.lo_lt_hi.le.trans u.hi_le_length)).support_mono
    (show (window L a u.lo : Set (Fin (2 ^ L))) ⊆ window L a u.hi from by
      intro i hi
      rw [Finset.mem_coe, mem_window] at hi ⊢
      exact ⟨hi.1, hi.2.trans u.lo_lt_hi⟩)
  have hh := (WidthParametricPayload.supported_hull H hL read τ u hu).support_mono
    (show (u.positions : Set (Fin (2 ^ L))) ⊆ window L a u.hi from by
      intro i hi
      rw [Finset.mem_coe, mem_positions_iff] at hi
      exact mem_window.mpr ⟨ha.trans hi.1, hi.2⟩)
  have hp := hg.pair hh
  exact @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => payload H letter τ a u hu (read x)) _ _ hp (by
      intro x y
      constructor
      · intro h
        apply Prod.ext h
        exact congrArg (fun p => joinTiles τ p.1.2 p.2.2) h
      · exact fun h => congrArg Prod.fst h)

/-- Actual hull-free gap and minimality identify the exact represented
original interval matrix, including positive paths crossing the gap/hull split. -/
theorem payload_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (a : ℕ) (u : DyadicNode L) (hu : 0 < u.height)
    (ha : a ≤ u.lo) (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L a u.lo)
    (hull : MinimalSaturated letter x τ u) :
    (payload H letter τ a u hu x).2 =
      some (Tropical.CappedProduct.cap τ
        (intervalProduct letter x a u.hi (ha.trans u.lo_lt_hi.le) u.hi_le_length)) := by
  simp only [payload]
  rw [WidthParametricPayload.gap_exact H hL τ a u.lo ha
    (u.lo_lt_hi.le.trans u.hi_le_length) x hgap,
    WidthParametricPayload.hull_exact H hL τ u hu x hull]
  change some (Tropical.CappedProduct.cap τ
    (tmul (Tropical.CappedProduct.cap τ _) (Tropical.CappedProduct.cap τ _))) = _
  have hM : IsUtri (intervalProduct letter x a u.lo ha
      (u.lo_lt_hi.le.trans u.hi_le_length)) :=
    isUtri_linProd (fun s => (hL s).toIsUtri) _ _
  have hN : IsUtri (u.product letter x) :=
    isUtri_nodeProd (fun s => (hL s).toIsUtri) _ _ x
  rw [← Tropical.CappedProduct.cap_tmul τ hM hN]
  rw [intervalProduct_split letter x a u.lo u.hi ha u.lo_lt_hi.le u.hi_le_length,
    PaidRightContext.node_interval letter x u]

open Classical in
/-- A minimal-hull test queries parent and children on the original tree.
Leaves are rejected without a query. -/
noncomputable def minimalTest (letter : S → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Bool :=
  if h : 0 < u.height then
    saturationBit τ (u.product letter x) &&
      !saturationBit τ ((u.left h).product letter x) &&
      !saturationBit τ ((u.right h).product letter x)
  else false

/-- The actual three tests accept exactly intrinsic minimal saturated hulls. -/
theorem minimalTest_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    minimalTest letter τ u x = true ↔ MinimalSaturated letter x τ u := by
  classical
  rw [minimalSaturated_iff_children hL x τ u]
  by_cases h : 0 < u.height
  · simp [minimalTest, h, Bool.eq_false_iff, Saturated, and_assoc]
    rfl
  · simp [minimalTest, h]

/-- Paid minimal-hull testing has original-node support and cost at most
`24 C sqrt(length)`, including the final Boolean output mask. -/
theorem supported_minimalTest {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => minimalTest letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (6 * saturationConstant H * Real.sqrt (2 ^ u.height)) := by
  classical
  have hK := saturationConstant_nonneg H
  by_cases h : 0 < u.height
  · have hl := (supported_nodeSaturation H hL read τ (u.left h)).support_mono
      (u.left_below h).2
    have hr := (supported_nodeSaturation H hL read τ (u.right h)).support_mono
      (u.right_below h).2
    have hp := ((supported_nodeSaturation H hL read τ u).pair hl).pair hr
    have ho := hp.output (fun x => minimalTest letter τ u (read x)) (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      simp only [minimalTest, dite_eq_left h, he.1.1, he.1.2, he.2])
    apply ho.cost_mono
    have hs : Real.sqrt (2 ^ (u.height - 1)) ≤ Real.sqrt (2 ^ u.height) :=
      Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    change 2 * (saturationConstant H * Real.sqrt (2 ^ u.height) +
      saturationConstant H * Real.sqrt (2 ^ (u.height - 1)) +
      saturationConstant H * Real.sqrt (2 ^ (u.height - 1))) ≤ _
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
noncomputable def predecessorTest (letter : S → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) : Bool :=
  p.elim true (fun v => minimalTest letter τ v x)

/-- Total claimed-block output. Malformed geometry is rejected before the
paid branch. A successful branch validates both hull identities and the entire
intervening gap, and returns the actual capped gap-plus-current-hull matrix. -/
noncomputable def validate (letter : S → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : Option (TMat (k + 4)) := by
  classical
  exact if h : Geometry p u then
    if predecessorTest letter τ p x && minimalTest letter τ u x then
      (payload H letter τ (cut p) u h.1 x).2 else none
  else none

/-- Malformed public geometry returns rejection, independently of input. -/
theorem validate_bad_geometry (letter : S → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (h : ¬ Geometry p u)
    (x : Fin (2 ^ L) → S) : validate H letter τ p u x = none := by
  simp [validate, h]

/-- Semantic validity requires a real predecessor (or the left sentinel), a
real current hull, and no original minimal hull wholly between them. These are
correctness predicates, not promises supplied to the total validator. -/
def Valid (letter : S → TMat (k + 4)) (τ : ℝ) (p : Option (DyadicNode L))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Prop :=
  Geometry p u ∧ (∀ v, p = some v → MinimalSaturated letter x τ v) ∧
    MinimalSaturated letter x τ u ∧
    ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L (cut p) u.lo

/-- Successful validation is equivalent to the complete predecessor, hull,
and hull-free-gap specification. False claims are rejected on arbitrary inputs. -/
theorem validate_ne_none_iff {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    validate H letter τ p u x ≠ none ↔ Valid letter τ p u x := by
  classical
  by_cases hg : Geometry p u
  · have hp : predecessorTest letter τ p x = true ↔
        ∀ v, p = some v → MinimalSaturated letter x τ v := by
      cases p <;> simp [predecessorTest, minimalTest_exact hL]
    by_cases ht : predecessorTest letter τ p x = true ∧ minimalTest letter τ u x = true
    · have hu := (minimalTest_exact hL τ u x).mp ht.2
      simp only [validate, dite_eq_left hg, Bool.and_eq_true, ht, and_self, ite_true]
      rw [payload, WidthParametricPayload.hull_exact H hL τ u hg.1 x hu]
      change joinTiles τ (validatedGap letter τ (cut p) u.lo x) (some _) ≠ none ↔ _
      rw [ne_eq, joinTiles_eq_none]
      simp only [reduceCtorEq, or_false, validatedGap_eq_none hL]
      exact ⟨fun hgap => ⟨hg, hp.mp ht.1, hu, hgap⟩, fun hv => hv.2.2.2⟩
    · simp only [validate, dite_eq_left hg, Bool.and_eq_true, ht, ite_false, ne_eq,
        not_true_eq_false, false_iff]
      intro hv
      exact ht ⟨hp.mpr hv.2.1, (minimalTest_exact hL τ u x).mpr hv.2.2.1⟩
  · simp [validate_bad_geometry H letter τ p u hg x, Valid, hg]

/-- On every accepted claim the returned value is exactly the capped original
interval product, including positive paths crossing the gap/hull boundary. -/
theorem validate_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : Valid letter τ p u x) :
    validate H letter τ p u x = some (Tropical.CappedProduct.cap τ
      (intervalProduct letter x (cut p) u.hi
        (hv.1.2.trans u.lo_lt_hi.le) u.hi_le_length)) := by
  have hp : predecessorTest letter τ p x = true := by
    cases p with
    | none => rfl
    | some v => exact (minimalTest_exact hL τ v x).mpr (hv.2.1 v rfl)
  simp only [validate, dite_eq_left hv.1, hp,
    (minimalTest_exact hL τ u x).mpr hv.2.2.1, Bool.and_self, ite_true]
  exact payload_exact H hL τ _ _ hv.1.1 hv.1.2 x hv.2.2.2 hv.2.2.1

/-- The cost of checking the predecessor is retained explicitly; the public
left sentinel requires no oracle query. -/
noncomputable def predecessorCost (p : Option (DyadicNode L)) : ℝ :=
  p.elim 0 (fun v => 6 * saturationConstant H * Real.sqrt (2 ^ v.height))

/-- All queried records lie in the claimed predecessor or the following
original gap-plus-hull interval. -/
def support (p : Option (DyadicNode L)) (u : DyadicNode L) : Set (Fin (2 ^ L)) :=
  p.elim ∅ (fun v => (v.positions : Set (Fin (2 ^ L)))) ∪ window L (cut p) u.hi

/-- Complete clean validation charge, including the final answer mask.
Malformed public geometry has zero charge, before any input is inspected. -/
noncomputable def cost (p : Option (DyadicNode L)) (u : DyadicNode L) : ℝ := by
  classical
  exact if Geometry p u then 2 * (predecessorCost H p +
    6 * saturationConstant H * Real.sqrt (2 ^ u.height) +
    (16 * H.coefficient * Real.sqrt ((u.lo - cut p : ℕ) : ℝ) +
      4 * H.coefficient * Real.sqrt (2 ^ u.height))) else 0

/-- Total validation has a constructed supported clean factorization on every
input, without predecessor or current-hull truth promises. Its explicit cost
includes the predecessor, gap and hull queries and a final output mask. -/
theorem supported_validate {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validate H letter τ p u (read x))
      (support p u) (cost H p u) := by
  classical
  by_cases hg : Geometry p u
  · have hp : HasSupportedDual read (fun x => predecessorTest letter τ p (read x))
        (support p u) (predecessorCost H p) := by
      cases p with
      | none =>
        exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support none u)
      | some v =>
        exact (supported_minimalTest H hL read τ v).support_mono Set.subset_union_left
    have hu := (supported_minimalTest H hL read τ u).support_mono
      (show (u.positions : Set (Fin (2 ^ L))) ⊆ support p u from by
        intro i hi
        apply Or.inr
        rw [Finset.mem_coe, mem_positions_iff] at hi
        exact mem_window.mpr ⟨hg.2.trans hi.1, hi.2⟩)
    have hpay := (supported_payload H hL read τ (cut p) u hg.1 hg.2).support_mono
      (show (window L (cut p) u.hi : Set (Fin (2 ^ L))) ⊆ support p u from
        Set.subset_union_right)
    have hout := ((hp.pair hu).pair hpay).output
      (fun x => validate H letter τ p u (read x)) (by
        intro x y he
        simp only [Prod.mk.injEq] at he
        simp only [validate, dite_eq_left hg, he.1.1, he.1.2, he.2])
    simpa only [cost, ite_eq_left hg] using hout
  · have hc := HasSupportedProfile.const read (fun x => validate H letter τ p u (read x))
      (fun x y => by simp [validate_bad_geometry H letter τ p u hg]) (fun _ => support p u)
    rw [cost, ite_eq_right hg]
    exact hc

/-- Public count of the entire declared query support, including the claimed
predecessor. This is computed from geometry without reading any input record. -/
def supportSize (p : Option (DyadicNode L)) (u : DyadicNode L) : ℕ :=
  ((p.elim ∅ positions) ∪ window L (cut p) u.hi).card

/-- Budgeted total validator. An oversized declared support is rejected before
running any of the original-input tests. -/
noncomputable def budgeted (letter : S → TMat (k + 4)) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  if supportSize p u ≤ B then validate H letter τ p u x else none

/-- Budgeted acceptance is exactly semantic validity together with the public
support bound; it never silently discards predecessor support. -/
theorem budgeted_ne_none_iff {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (B : ℕ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    budgeted H letter τ B p u x ≠ none ↔ supportSize p u ≤ B ∧ Valid letter τ p u x := by
  by_cases hb : supportSize p u ≤ B <;>
    simp [budgeted, hb, validate_ne_none_iff H hL]

/-- The public support-budget guard costs no queries. Rejected budgets have
zero clean load; accepted budgets retain the entire constructed local profile. -/
theorem supported_budgeted {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => budgeted H letter τ B p u (read x))
      (support p u) (if supportSize p u ≤ B then cost H p u else 0) := by
  classical
  by_cases hb : supportSize p u ≤ B
  · simpa only [budgeted, ite_eq_left hb] using supported_validate H hL read τ p u
  · simp only [budgeted, ite_eq_right hb]
    exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support p u)

open PaidBlockLocator MidpointHullSearch PaidPhysicalPayload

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
    predecessorCost H (predecessor S h i) ≤
      48 * H.coefficient * Real.sqrt ((physicalFamily S h).mass i) := by
  have hC := H.nonneg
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
      predecessorCost, Option.elim_some, saturationConstant]
    nlinarith [mul_le_mul_of_nonneg_left hs hC]

/-- A true unknown block's total validation cost is bounded by its own mass.
The constant includes both incident hulls, the complete gap and output cleanup. -/
theorem cost_le (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S - 1) :
    cost H (predecessor S h i) (physicalHull S h i) ≤
      272 * H.coefficient * Real.sqrt ((physicalFamily S h).mass i) := by
  classical
  have hC := H.nonneg
  have hp := predecessorCost_le H S h (show i < hullCount S by omega)
  have hD := (physicalFamily S h).mass_pos hi.le
  have hh := (physicalFamily S h).own_hull_length_le_two_mass hi.le
  rw [physicalFamily_hullLength] at hh
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
  have hs := sqrt_le_two_sqrt hD.le hh
  have hg := source_gap_length_le S h hi
  rw [← predecessor_cut S h (by omega)] at hg
  have hgs := sqrt_le_two_sqrt hD.le hg
  by_cases he : Geometry (predecessor S h i) (physicalHull S h i)
  · simp only [cost, ite_eq_left he, saturationConstant]
    nlinarith [mul_le_mul_of_nonneg_left hs hC, mul_le_mul_of_nonneg_left hgs hC]
  · simp only [cost, ite_eq_right he]
    positivity

/-- The true original predecessor/current hull pair satisfies the entire
validator specification, with no separately assumed absence or minimality. -/
theorem intrinsic_valid {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (h : 0 < hullCount (Saturated letter x τ))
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

/-- For genuine unknown blocks, the total original-input validator has
clean cost `272 C sqrt(own mass)`, including predecessor queries. Truth is
proved from the intrinsic enumeration, not assumed by the validator itself. -/
theorem supported_validate_ownMass {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (P : DyadicNode L → Prop) (hp : 0 < hullCount P)
    {i : ℕ} (hi : i < hullCount P - 1) :
    HasSupportedDual read
      (fun x => validate H letter τ (predecessor P hp i) (physicalHull P hp i) (read x))
      (support (predecessor P hp i) (physicalHull P hp i))
      (272 * H.coefficient * Real.sqrt ((physicalFamily P hp).mass i)) :=
  (supported_validate H hL read τ _ _).cost_mono (cost_le H P hp hi)

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation
