import MonoidProduct.Tropical.PaidValidationMass

set_option linter.style.header false

/-! # Total validation retaining actual canonical block records

The validator retains both tested hull flags, the ordered original gap records,
and both current-hull child records. It also checks an externally claimed rich
output against those actual paid records, rather than trusting supplied fields.
Positive current-width gap/block paths are a later readout of this data.
-/
namespace MonoidProduct.DyadicNode.PaidRichValidation
open Tropical.LocalQuery Tropical.ExactHistory PaidBlockValidation PaidPhysicalPayload
variable {L : ℕ}

/-- The complete shorter-record payload: an ordered original gap transcript and
both original current-hull child tile records. -/
abbrev Records (L : ℕ) := List (PaidCanonical.PackedTile L) ×
  (PaidCanonical.PackedTile L × PaidCanonical.PackedTile L)

/-- Retained validation flags, optional canonical records, and validated capped
matrix. Malformed public geometry has no records and a rejected matrix. -/
abbrev Output (L : ℕ) := ((Bool × Bool) × Option (Records L)) × Option (TMat 4)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The actual total rich output uses only original input queries on the full
predecessor/gap/current support; no claimed record field is accepted as advice. -/
noncomputable def output (letter : σ → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) : Output L := by
  classical
  exact if hg : Geometry p u then
    let d := payload letter τ (cut p) u hg.1 x
    let a := predecessorTest letter τ p x
    let b := minimalTest letter τ u x
    (((a, b), some (d.1.1.1,
      (⟨u.left hg.1, d.1.2.1.1⟩, ⟨u.right hg.1, d.1.2.1.2⟩))),
      if a && b then d.2 else none)
  else (((false, false), none), none)

/-- The matrix projected from the rich output is the existing total validator,
so adding retained canonical records cannot make a false claim valid. -/
theorem matrix_eq_validate (letter : σ → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) :
    (output letter τ p u x).2 = validate letter τ p u x := by
  classical
  unfold output validate
  split <;> rfl

/-- Public geometry failure rejects before any canonical record is requested. -/
theorem bad_geometry (letter : σ → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (hg : ¬ Geometry p u)
    (x : Fin (2 ^ L) → σ) : output letter τ p u x = (((false, false), none), none) := by
  simp only [output, dite_eq_right hg]

/-- When public geometry is sound, all retained records are precisely the
actual paid shorter transcripts on the original gap and two hull children. -/
theorem records_exact (letter : σ → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (hg : Geometry p u)
    (x : Fin (2 ^ L) → σ) :
    (output letter τ p u x).1.2 = some ((PaidCanonical.gap letter τ (cut p) u.lo x).1,
      (PaidCanonical.packedTile letter τ (u.left hg.1) x,
        PaidCanonical.packedTile letter τ (u.right hg.1) x)) := by
  simp only [output, dite_eq_left hg, payload, PaidCanonical.hull, PaidCanonical.packedTile]

/-- Matrix acceptance still means genuine predecessor/current minimality and
absence of any intervening original hull, on arbitrary inputs. -/
theorem accepted_iff {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) :
    (output letter τ p u x).2 ≠ none ↔ Valid letter τ p u x := by
  rw [matrix_eq_validate, validate_ne_none_iff hL]

variable {X : Type} [Fintype X]

open Classical in
/-- Retaining canonical gap/hull-child records and flags uses the same complete
clean validation charge, including predecessor queries and one output mask. -/
theorem supported_output {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => output letter τ p u (read x))
      (support p u) (cost p u) := by
  classical
  by_cases hg : Geometry p u
  · have hp : HasSupportedDual read (fun x => predecessorTest letter τ p (read x))
        (support p u) (predecessorCost p) := by
      cases p with
      | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support none u)
      | some v =>
        exact (supported_minimalTest hL read τ v).support_mono Set.subset_union_left
    have hu := (supported_minimalTest hL read τ u).support_mono
      (show (u.positions : Set (Fin (2 ^ L))) ⊆ support p u from by
        intro j hj
        apply Or.inr
        have he := mem_positions_iff.mp hj
        exact mem_window.mpr ⟨hg.2.trans he.1, he.2⟩)
    have hd := (supported_payload hL read τ (cut p) u hg.1 hg.2).support_mono
      (show (window L (cut p) u.hi : Set (Fin (2 ^ L))) ⊆ support p u from
        Set.subset_union_right)
    have ho := ((hp.pair hu).pair hd).output (fun x => output letter τ p u (read x)) (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      simp only [output, dite_eq_left hg, he.1.1, he.1.2, he.2])
    simpa only [cost, ite_eq_left hg] using ho
  · rw [cost, ite_eq_right hg]
    exact HasSupportedProfile.const read _ (fun x y => by
      rw [bad_geometry letter τ p u hg, bad_geometry letter τ p u hg]) (fun _ => support p u)

/-- Compare an externally claimed full shorter-record output with the actual
paid result, and require genuine block acceptance. This comparison reads no
additional original letters; malformed record claims simply fail. -/
noncomputable def checkClaim (letter : σ → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output L)
    (x : Fin (2 ^ L) → σ) : Bool := by
  classical
  exact decide (output letter τ p u x = claim ∧ (output letter τ p u x).2 ≠ none)

/-- Claimed flags, matrix, tile labels, positions and raw shorter records are
accepted exactly when they match the actual rich output of a genuine block. -/
theorem checkClaim_eq_true_iff {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output L)
    (x : Fin (2 ^ L) → σ) :
    checkClaim letter τ p u claim x = true ↔
      output letter τ p u x = claim ∧ Valid letter τ p u x := by
  simp only [checkClaim, decide_eq_true_eq, accepted_iff hL]

/-- Full rich-claim comparison costs at most one final disagreement mask beyond
actual rich output; it has the same complete original validation support. -/
theorem supported_checkClaim {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output L) :
    HasSupportedDual read (fun x => checkClaim letter τ p u claim (read x))
      (support p u) (2 * cost p u) := by
  classical
  exact (supported_output hL read τ p u).output _ (fun x y he => by
    simp only [checkClaim, he])

open Classical in
/-- True fixed unknown-block labels give rich canonical validation at the same
`272 C₃ sqrt(D)` profile as matrix validation. Inputwise indices are proof-side. -/
theorem supported_intrinsic_output {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, PaidValidationMass.predecessor (Saturated letter (read x) τ) (h x) (i x) = p)
    (hu : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    HasSupportedProfile read (fun x => output letter τ p u (read x))
      (fun _ => support p u) (fun x => 272 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  apply (supported_output hL read τ p u).supportedProfile.mono ?_
    (fun _ => Set.Subset.refl _)
  intro x
  have hb := PaidValidationMass.cost_le (Saturated letter (read x) τ) (h x) (hi x)
  rw [hp x, hu x] at hb
  exact hb

/-- Reject a publicly excessive support before requesting any rich records. -/
noncomputable def budgetedOutput (letter : σ → TMat 4) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → σ) : Output L :=
  if supportSize p u ≤ B then output letter τ p u x else (((false, false), none), none)

/-- The rich support-budget gate adds exactly the public support test to the
full semantic block-validity predicate. -/
theorem budgetedOutput_accepted_iff {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (B : ℕ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → σ) :
    (budgetedOutput letter τ B p u x).2 ≠ none ↔
      supportSize p u ≤ B ∧ Valid letter τ p u x := by
  by_cases hb : supportSize p u ≤ B <;> simp [budgetedOutput, hb, accepted_iff hL]

open Classical in
/-- The rich payload's public support gate has zero cost on rejection and
otherwise preserves its already constructed total supported factorization. -/
theorem supported_budgetedOutput {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => budgetedOutput letter τ B p u (read x))
      (support p u) (if supportSize p u ≤ B then cost p u else 0) := by
  classical
  by_cases hb : supportSize p u ≤ B
  · simpa only [budgetedOutput, ite_eq_left hb] using supported_output hL read τ p u
  · simp only [budgetedOutput, ite_eq_right hb]
    exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support p u)

/-- A supplied rejected matrix can never pass full rich-record validation. -/
theorem checkClaim_rejected_matrix (letter : σ → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (claim : Output L)
    (hc : claim.2 = none) (x : Fin (2 ^ L) → σ) :
    checkClaim letter τ p u claim x = false := by
  have hn : ¬ (output letter τ p u x = claim ∧ (output letter τ p u x).2 ≠ none) := by
    rintro ⟨he, ha⟩
    exact ha ((congrArg Prod.snd he).trans hc)
  simp only [checkClaim, decide_eq_false_iff_not, hn, not_false_eq_true]

end MonoidProduct.DyadicNode.PaidRichValidation
