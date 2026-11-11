import MonoidProduct.Tropical.ParametricDescriptorPayload

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Total validation retaining actual smaller-width block records

The validator retains both tested hull flags, the ordered original gap records,
and both current-hull child records. It also checks an externally claimed rich
output against those actual paid records, rather than trusting supplied fields.
Positive current-width gap/block paths are a later readout of this data.
-/
namespace MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich
open DyadicNode Tropical.ExactHistory DyadicNode.PaidBlockLocator
open WidthParametricPayload WidthParametricPayload.Validation
variable {L k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  (H : SmallerOutput σ k)

/-- The complete shorter-record payload: an ordered original gap transcript and
both original current-hull child tile records. -/
abbrev Records (L : ℕ) := List (PackedTile H L) ×
  (PackedTile H L × PackedTile H L)

/-- Retained validation flags, optional smaller-width records, and validated capped
matrix. Malformed public geometry has no records and a rejected matrix. -/
abbrev Output (L : ℕ) := ((Bool × Bool) × Option (Records H L)) × Option (TMat (k + 4))



/-- The actual total rich output uses only original input queries on the full
predecessor/gap/current support; no claimed record field is accepted as advice. -/
noncomputable def output (letter : σ → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) : Output H L := by
  classical
  exact if hg : Geometry p u then
    let d := payload H letter τ (cut p) u hg.1 x
    let a := predecessorTest letter τ p x
    let b := minimalTest letter τ u x
    (((a, b), some (d.1.1.1,
      (⟨u.left hg.1, d.1.2.1.1⟩, ⟨u.right hg.1, d.1.2.1.2⟩))),
      if a && b then d.2 else none)
  else (((false, false), none), none)

/-- The matrix projected from the rich output is the existing total validator,
so adding retained smaller-width records cannot make a false claim valid. -/
theorem matrix_eq_validate (letter : σ → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) :
    (output H letter τ p u x).2 = validate H letter τ p u x := by
  classical
  unfold output validate
  split <;> rfl

/-- Public geometry failure rejects before any smaller-width record is requested. -/
theorem bad_geometry (letter : σ → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (hg : ¬ Geometry p u)
    (x : Fin (2 ^ L) → σ) : output H letter τ p u x = (((false, false), none), none) := by
  simp only [output, dite_eq_right hg]

/-- When public geometry is sound, all retained records are precisely the
actual paid shorter transcripts on the original gap and two hull children. -/
theorem records_exact (letter : σ → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (hg : Geometry p u)
    (x : Fin (2 ^ L) → σ) :
    (output H letter τ p u x).1.2 =
      some ((WidthParametricPayload.gap H letter τ (cut p) u.lo x).1,
      (WidthParametricPayload.packedTile H letter τ (u.left hg.1) x,
        WidthParametricPayload.packedTile H letter τ (u.right hg.1) x)) := by
  simp only [output, dite_eq_left hg, payload, WidthParametricPayload.hull,
    WidthParametricPayload.packedTile]

/-- Matrix acceptance still means genuine predecessor/current minimality and
absence of any intervening original hull, on arbitrary inputs. -/
theorem accepted_iff {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) :
    (output H letter τ p u x).2 ≠ none ↔ Valid letter τ p u x := by
  rw [matrix_eq_validate, validate_ne_none_iff H hL]

variable {X : Type} [Fintype X] [DecidableEq X]

open Classical in
/-- Retaining smaller-width gap/hull-child records and flags uses the same complete
clean validation charge, including predecessor queries and one output mask. -/
theorem supported_output {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => output H letter τ p u (read x))
      (support p u) (cost H p u) := by
  classical
  by_cases hg : Geometry p u
  · have hp : HasSupportedDual read (fun x => predecessorTest letter τ p (read x))
        (support p u) (predecessorCost H p) := by
      cases p with
      | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support none u)
      | some v =>
        exact (supported_minimalTest H hL read τ v).support_mono Set.subset_union_left
    have hu := (supported_minimalTest H hL read τ u).support_mono
      (show (u.positions : Set (Fin (2 ^ L))) ⊆ support p u from by
        intro j hj
        apply Or.inr
        have he := mem_positions_iff.mp hj
        exact mem_window.mpr ⟨hg.2.trans he.1, he.2⟩)
    have hd := (supported_payload H hL read τ (cut p) u hg.1 hg.2).support_mono
      (show (window L (cut p) u.hi : Set (Fin (2 ^ L))) ⊆ support p u from
        Set.subset_union_right)
    have ho := ((hp.pair hu).pair hd).output (fun x => output H letter τ p u (read x)) (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      simp only [output, dite_eq_left hg, he.1.1, he.1.2, he.2])
    simpa only [cost, ite_eq_left hg] using ho
  · rw [cost, ite_eq_right hg]
    exact HasSupportedProfile.const read _ (fun x y => by
      rw [bad_geometry H letter τ p u hg, bad_geometry H letter τ p u hg]) (fun _ => support p u)

/-- Compare an externally claimed full shorter-record output with the actual
paid result, and require genuine block acceptance. This comparison reads no
additional original letters; malformed record claims simply fail. -/
noncomputable def checkClaim (letter : σ → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output H L)
    (x : Fin (2 ^ L) → σ) : Bool := by
  classical
  exact decide (output H letter τ p u x = claim ∧ (output H letter τ p u x).2 ≠ none)

/-- Claimed flags, matrix, tile labels, positions and raw shorter records are
accepted exactly when they match the actual rich output of a genuine block. -/
theorem checkClaim_eq_true_iff {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output H L)
    (x : Fin (2 ^ L) → σ) :
    checkClaim H letter τ p u claim x = true ↔
      output H letter τ p u x = claim ∧ Valid letter τ p u x := by
  simp only [checkClaim, decide_eq_true_eq, accepted_iff H hL]

/-- Full rich-claim comparison costs at most one final disagreement mask beyond
actual rich output; it has the same complete original validation support. -/
theorem supported_checkClaim {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output H L) :
    HasSupportedDual read (fun x => checkClaim H letter τ p u claim (read x))
      (support p u) (2 * cost H p u) := by
  classical
  exact (supported_output H hL read τ p u).output _ (fun x y he => by
    simp only [checkClaim, he])

open Classical in
/-- True fixed unknown-block labels give rich smaller-width validation at the same
`272 C sqrt(D)` profile as matrix validation. Inputwise indices are proof-side. -/
theorem supported_intrinsic_output {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, Validation.predecessor (Saturated letter (read x) τ) (h x) (i x) = p)
    (hu : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    HasSupportedProfile read (fun x => output H letter τ p u (read x))
      (fun _ => support p u) (fun x => 272 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  apply (supported_output H hL read τ p u).supportedProfile.mono ?_
    (fun _ => Set.Subset.refl _)
  intro x
  have hb := Validation.cost_le H (Saturated letter (read x) τ) (h x) (hi x)
  rw [hp x, hu x] at hb
  exact hb

/-- Reject a publicly excessive support before requesting any rich records. -/
noncomputable def budgetedOutput (letter : σ → TMat (k + 4)) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) : Output H L :=
  if supportSize p u ≤ B then output H letter τ p u x else (((false, false), none), none)

/-- The rich support-budget gate adds exactly the public support test to the
full semantic block-validity predicate. -/
theorem budgetedOutput_accepted_iff {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (B : ℕ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → σ) :
    (budgetedOutput H letter τ B p u x).2 ≠ none ↔
      supportSize p u ≤ B ∧ Valid letter τ p u x := by
  by_cases hb : supportSize p u ≤ B <;> simp [budgetedOutput, hb, accepted_iff H hL]

open Classical in
/-- The rich payload's public support gate has zero cost on rejection and
otherwise preserves its already constructed total supported factorization. -/
theorem supported_budgetedOutput {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => budgetedOutput H letter τ B p u (read x))
      (support p u) (if supportSize p u ≤ B then cost H p u else 0) := by
  classical
  by_cases hb : supportSize p u ≤ B
  · simpa only [budgetedOutput, ite_eq_left hb] using supported_output H hL read τ p u
  · simp only [budgetedOutput, ite_eq_right hb]
    exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support p u)

/-- A supplied rejected matrix can never pass full rich-record validation. -/
theorem checkClaim_rejected_matrix (letter : σ → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output H L)
    (hc : claim.2 = none) (x : Fin (2 ^ L) → σ) :
    checkClaim H letter τ p u claim x = false := by
  have hn : ¬ (output H letter τ p u x = claim ∧ (output H letter τ p u x).2 ≠ none) := by
    rintro ⟨he, ha⟩
    exact ha ((congrArg Prod.snd he).trans hc)
  simp only [checkClaim, decide_eq_false_iff_not, hn, not_false_eq_true]

end MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich

namespace MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor
open DyadicNode DyadicNode.PaidBlockLocator DyadicNode.PaidPrimaryHistory
open WidthParametricPayload WidthParametricPayload.Validation
open ParametricDescriptorPayload (labels labels_descriptor)
open Tropical.ExactHistory
variable {L k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ]
  [Fintype X] [DecidableEq X] (H : SmallerOutput σ k)

/-- Execute the total block validator only after decoding labels and checking
public geometry. Every malformed descriptor returns rejection before calls. -/
noncomputable def output (letter : σ → TMat (k + 4)) (τ : ℝ)
    (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) : Option (Output H L) := by
  classical
  exact match labels d with
  | none => none
  | some (p, u) => if Geometry p u then
      some (ParametricDescriptorPayloadRich.output H letter τ p u x)
    else none

/-- Malformed public labels are rejected without examining the word. -/
theorem output_bad_labels (letter : σ → TMat (k + 4)) (τ : ℝ)
    (d : Boundary L × Boundary L) (hd : labels d = none)
    (x : Fin (2 ^ L) → σ) : output H letter τ d x = none := by
  simp [output, hd]

/-- Malformed public geometry is rejected before the paid payload branch. -/
theorem output_bad_geometry (letter : σ → TMat (k + 4)) (τ : ℝ)
    (d : Boundary L × Boundary L) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hd : labels d = some (p, u)) (hg : ¬ Geometry p u)
    (x : Fin (2 ^ L) → σ) : output H letter τ d x = none := by
  simp [output, hd, hg]

/-- The exact queried validation support after public decoding. Rejected
labels and geometry have empty support. -/
noncomputable def support (d : Boundary L × Boundary L) : Set (Fin (2 ^ L)) := by
  classical
  exact match labels d with
  | none => ∅
  | some (p, u) => if Geometry p u then Validation.support p u else ∅

open Classical in
/-- On a literal descriptor fiber, the actual decoded matrix payload pays only
its own logical mass. There is no assumed local profile or free block label. -/
theorem supported_fiber {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (d : Boundary L × Boundary L)
    (hd : ∀ x, descriptor (Saturated letter (read x) τ) (h x) (i x) = d) :
    HasSupportedProfile read (fun x => output H letter τ d (read x))
      (fun _ => support d)
      (fun x => 272 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  by_cases hn : Nonempty X
  · obtain ⟨x₀⟩ := hn
    have he := labels_descriptor (Saturated letter (read x₀) τ) (h x₀) (hi x₀)
    rw [hd x₀] at he
    let p := predecessor (Saturated letter (read x₀) τ) (h x₀) (i x₀)
    let u := physicalHull (Saturated letter (read x₀) τ) (h x₀) (i x₀)
    have hlabels : labels d = some (p, u) := he
    have hp (x : X) : predecessor (Saturated letter (read x) τ) (h x) (i x) = p := by
      have hx := labels_descriptor (Saturated letter (read x) τ) (h x) (hi x)
      rw [hd x, hlabels] at hx
      exact (congrArg Prod.fst (Option.some.inj hx)).symm
    have hu (x : X) : physicalHull (Saturated letter (read x) τ) (h x) (i x) = u := by
      have hx := labels_descriptor (Saturated letter (read x) τ) (h x) (hi x)
      rw [hd x, hlabels] at hx
      exact (congrArg Prod.snd (Option.some.inj hx)).symm
    have hg : Geometry p u :=
      (intrinsic_valid hL τ (read x₀) (h x₀) (by have := hi x₀; omega)).1
    have hf : HasSupportedProfile read
        (fun x => ParametricDescriptorPayloadRich.output H letter τ p u (read x))
        (fun _ => Validation.support p u)
        (fun x => 272 * H.coefficient * Real.sqrt
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) :=
      (supported_output H hL read τ p u).supportedProfile.mono
      (fun x => by
        have hc := cost_le H (Saturated letter (read x) τ) (h x) (hi x)
        rw [hp x, hu x] at hc
        exact hc) (fun _ => Set.Subset.refl _)
    simpa only [output, hlabels, support, ite_eq_left hg] using
      (hf.ofKer (g := fun x =>
        some (ParametricDescriptorPayloadRich.output H letter τ p u (read x)))
        (fun x y => by simp))
  · have : IsEmpty X := ⟨fun x => hn ⟨x⟩⟩
    exact (HasSupportedProfile.const read _ (fun x => isEmptyElim x) (fun _ => support d)).mono
      (fun x => isEmptyElim x) (fun x => isEmptyElim x)

/-- Genuine nonfinal descriptors retain the actual checked shorter transcripts. -/
theorem output_descriptor {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    {i : ℕ} (hi : i < hullCount (Saturated letter x τ) - 1) :
    output H letter τ (descriptor (Saturated letter x τ) h i) x =
      some (ParametricDescriptorPayloadRich.output H letter τ
        (predecessor (Saturated letter x τ) h i)
        (physicalHull (Saturated letter x τ) h i) x) := by
  have hv := intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))
  simp only [output, labels_descriptor _ h hi, ite_eq_left hv.1]

open Classical in
/-- The actual containing-block doubling call and its decoded validated matrix
compose at `14608 C sqrt(D)`, with exactly the union of executed locator and
validation supports. Only the previously paid root context is fixed. -/
theorem supported_locator_payload {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    HasSupportedProfile read (fun x => (d x, output H letter τ (d x) (read x)))
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo) ∪ support (d x))
      (fun x => 14608 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  dsimp only
  have hib (x : X) : i x < hullCount (Saturated letter (read x) τ) := by
    have := hi x
    omega
  have hex (x : X) := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x)))
    (saturationBit_product_eq_true letter (read x) τ)
    (saturated_hereditary hL (read x) τ) (not_saturated_leaf hL (read x) τ)
    (hq x) (h x) (hib x) (hp x)
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => saturationConstant H * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (Validation.supported_nodeSaturation H hL read τ u).supportedProfile
  have hloc := doubling_supported_mass
    (fun x u => saturationBit τ (u.product letter (read x)))
    (fun x => Saturated letter (read x) τ)
    (fun x => saturationBit_product_eq_true letter (read x) τ)
    (fun x => saturated_hereditary hL (read x) τ)
    (fun x => not_saturated_leaf hL (read x) τ)
    q hq h c i hib hp (saturationConstant H) (saturationConstant_nonneg H)
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  have hf := hloc.ofKer
    (g := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x))
    (fun x y => by rw [hex x, hex y]; simp [descriptor])
  have hc := hf.descriptorCompose (g := fun x =>
    output H letter τ (descriptor (Saturated letter (read x) τ) (h x) (i x)) (read x))
    (t := fun x => support (descriptor (Saturated letter (read x) τ) (h x) (i x)))
    (d := fun x => 272 * H.coefficient *
      Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) (by
      intro a
      have ht := supported_fiber H hL
        (fun x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a} => read x.val)
        τ (fun x => h x.val) (fun x => i x.val) (fun x => hi x.val) a
        (fun x => x.property)
      have ha (x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a}) := x.property
      simp only [ha]
      exact ht)
  convert hc using 1 <;> (try rfl)
  funext x
  unfold saturationConstant
  ring

end MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor
