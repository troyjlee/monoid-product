import MonoidProduct.Tropical.PaidCanonicalPayload
import MonoidProduct.Tropical.PaidRightContextPayload

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Paid original last-hull child records and ordered final-tail records. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context
open QuantumQueryComplexity DyadicNode Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

/-- A physical transcript with its validated capped matrix. -/
abbrev Record (L : ℕ) := List (PackedTile L) × Option (TMat 4)

/-- The two child records of a public hull; a leaf is explicitly rejected. -/
noncomputable def hull (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : Record L :=
  if h : 0 < u.height then
    ([packedTile letter τ (u.left h) x, packedTile letter τ (u.right h) x],
      (PaidCanonical.hull letter τ u h x).2)
  else ([], none)

/-- Full retained hull and tail transcripts, followed by their capped product.
The absent-discovery branch contains no invented node or shorter record. -/
noncomputable def payload (letter : S → TMat 4) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :
    Option ((Record L × Record L) × Option (TMat 4)) :=
  match q with
  | none => none
  | some u => some ((hull letter τ u x, gap letter τ u.hi (2 ^ L) x),
      joinTiles τ (hull letter τ u x).2 (gap letter τ u.hi (2 ^ L) x).2)

/-- Actual paid discovery retained literally beside the canonical payload. -/
noncomputable def context (letter : S → TMat 4) (τ : ℝ)
    (x : Fin (2 ^ L) → S) :=
  (PaidRightContext.discover letter τ x,
    payload letter τ (PaidRightContext.discover letter τ x) x)

/-- The rich hull has exactly the established total matrix projection. -/
theorem hull_matrix (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    (hull letter τ u x).2 = PaidRightContext.hull letter τ u x := by
  unfold hull PaidRightContext.hull
  split <;> rfl

/-- Forgetting retained transcripts recovers the exact total matrix payload. -/
theorem payload_matrix (letter : S → TMat 4) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :
    (payload letter τ q x).bind (fun p => p.2) =
      PaidRightContext.payload letter τ q x := by
  cases q with
  | none => rfl
  | some u => simp [payload, hull_matrix, gap, PaidRightContext.payload, PaidRightContext.tail]

/-- The discovered context projects to the capped original interval from the
actual last hull's left endpoint through the entire final tail. -/
theorem payload_interval {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : PaidRightContext.discover letter τ x = some u) :
    (payload letter τ (PaidRightContext.discover letter τ x) x).bind (fun p => p.2) =
      some (CappedProduct.cap τ (intervalProduct letter x u.lo (2 ^ L)
        (u.lo_lt_hi.le.trans u.hi_le_length) le_rfl)) := by
  rw [payload_matrix]
  exact PaidRightContext.payload_interval hL τ x hu

/-- Absence of rich context is exactly original-root unsaturation. -/
theorem payload_none_iff {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) :
    payload letter τ (PaidRightContext.discover letter τ x) x = none ↔
      ¬ Saturated letter x τ (root L) := by
  rw [← PaidRightContext.discover_none_iff hL τ x]
  cases PaidRightContext.discover letter τ x <;> simp [payload]

open Classical in
/-- Both actual child transcripts cost at most four canonical shorter-product
constants times the square root of the root length, including leaf rejection. -/
theorem supported_hull {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => hull letter τ u (read x)) Set.univ
      (4 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := WidthThree.fullDualConstant_nonneg
  by_cases h : 0 < u.height
  · have hp := (PaidCanonical.supported_hull hL read τ u h).support_mono
      (Set.subset_univ _)
    have hh := hp.ofKer (g := fun x => hull letter τ u (read x)) (by
      intro x y
      simp only [hull, dite_eq_left h, PaidCanonical.hull, packedTile]
      constructor
      · intro he
        apply Prod.ext
        · have hl := congrArg (fun p => p.1.1) he
          have hr := congrArg (fun p => p.1.2) he
          dsimp only at hl hr ⊢
          rw [hl, hr]
        · exact congrArg (fun p => p.2) he
      · intro he
        have hl := congrArg (fun p : Record L => p.1[0]?) he
        have hr := congrArg (fun p : Record L => p.1[1]?) he
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hl hr
        exact Prod.ext (Prod.ext hl hr) (congrArg (fun p : Record L => p.2) he))
    apply hh.cost_mono
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) u.height_le
  · exact (HasSupportedProfile.const read _ (fun x y => by simp [hull, h])
      (fun _ => Set.univ)).mono (fun _ => by positivity) (fun _ => Set.Subset.refl _)

open Classical in
/-- A fixed label's complete rich payload costs `20 K₃ sqrt(N)`. The final
capped multiplication is a readout of retained paid records, with no mask cost. -/
theorem supported_payload {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : Option (DyadicNode L)) :
    HasSupportedDual read (fun x => payload letter τ q (read x)) Set.univ
      (20 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := WidthThree.fullDualConstant_nonneg
  cases q with
  | none =>
    exact (HasSupportedProfile.const read _ (fun x y => rfl) (fun _ => Set.univ)).mono
      (fun _ => by positivity) (fun _ => Set.Subset.refl _)
  | some u =>
    have hg := (supported_gap hL read τ u.hi (2 ^ L) le_rfl).support_mono
      (Set.subset_univ _)
    have hg' := hg.cost_mono (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show ((2 ^ L - u.hi : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) by
        exact_mod_cast Nat.sub_le (2 ^ L) u.hi)) (by positivity))
    have hp := (supported_hull hL read τ u).pair hg'
    have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
      instDecidableEqProd _ _ _ (fun x => payload letter τ (some u) (read x)) _ _ hp (by
      intro x y
      constructor
      · intro he
        exact congrArg (fun p : Record L × Record L =>
          some (p, joinTiles τ p.1.2 p.2.2)) he
      · intro he
        exact congrArg Prod.fst (Option.some.inj he))
    apply hh.cost_mono
    ring_nf
    exact le_rfl

open Classical in
/-- Actual discovery followed by its reaching-fiber canonical payload is paid
at `(32 K₄ + 20 K₃) sqrt(N)`. The discovered label is never free advice. -/
theorem supported_context {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => context letter τ (read x)) (fun _ => Set.univ)
      (fun _ => (32 * widthFourSaturationConstant + 20 * WidthThree.fullDualConstant) *
        Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hf := PaidRightContext.supported_discover hL read τ
  have hh := hf.descriptorCompose
    (g := fun x => payload letter τ (PaidRightContext.discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 20 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ))
    (fun q => ((supported_payload hL
      (fiberRead read (fun x => PaidRightContext.discover letter τ (read x)) q)
        τ q).supportedProfile).ofKer
        (fun z w => by simp only [z.property, w.property]; rfl))
  exact hh.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)

end MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context
