import MonoidProduct.Tropical.PaidRightContext

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Exact capped last-hull and following-tail matrices, paid on retained-label fibers. -/
namespace MonoidProduct.DyadicNode.PaidRightContext
open QuantumQueryComplexity WindowHullSearch Tropical.LocalQuery Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ}

/-- Validate both children of a retained nonleaf and multiply their capped
matrices. A singleton cannot be a minimal saturated hull and is rejected. -/
noncomputable def hull (letter : S → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Option (TMat (k + 4)) :=
  if h : 0 < u.height then
    joinTiles τ (validatedTile letter τ (u.left h) x)
      (validatedTile letter τ (u.right h) x)
  else none

/-- Multiply the retained hull by its actual following tail in physical order. -/
noncomputable def payload (letter : S → TMat (k + 4)) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) : Option (TMat (k + 4)) :=
  match q with
  | none => none
  | some u => joinTiles τ (hull letter τ u x) (tail letter τ (some u) x)

/-- Retain the paid last-hull label and the capped matrix of hull plus tail. -/
noncomputable def context (letter : S → TMat (k + 4)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) :=
  (discover letter τ x, payload letter τ (discover letter τ x) x)

/-- Minimality makes the two child validations succeed, and their capped
multiplication is exactly the capped full hull matrix. -/
theorem hull_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : MinimalSaturated letter x τ u) :
    hull letter τ u x = some (Tropical.CappedProduct.cap τ (u.product letter x)) := by
  obtain ⟨_, h, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hu
  rw [hull, dite_eq_left h, joinTiles_validated_eq hL τ _ _ x hl hr, ← product_split letter x u h]

/-- The retained matrix is precisely the capped original hull product times
its original following interval. No current-width full product factor is used. -/
theorem payload_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : discover letter τ x = some u) :
    payload letter τ (discover letter τ x) x =
      some (Tropical.CappedProduct.cap τ (tmul (u.product letter x)
        (intervalProduct letter x u.hi (2 ^ L) u.hi_le_length le_rfl))) := by
  have ht := tail_exact hL τ x hu
  rw [hu] at ht ⊢
  rw [payload, hull_exact hL τ x (discover_sound hL τ x hu).1, ht]
  change some (Tropical.CappedProduct.cap τ (tmul
    (Tropical.CappedProduct.cap τ (u.product letter x))
    (Tropical.CappedProduct.cap τ _))) = _
  apply congrArg some
  apply (Tropical.CappedProduct.cap_tmul τ _ _).symm
  · exact isUtri_nodeProd (fun s => (hL s).toIsUtri) _ _ x
  · exact isUtri_linProd (fun s => (hL s).toIsUtri) _ _

private theorem supported_tile_root {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validatedTile letter τ u (read x)) Set.univ
      (widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  have h := (supported_widthFour_validatedTile hL read τ u).support_mono (Set.subset_univ _)
  apply h.cost_mono
  apply mul_le_mul_of_nonneg_left _ widthFourSaturationConstant_nonneg
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) u.height_le

/-- A public retained hull is validated from its two child tile factors at
cost at most `4 K₄ sqrt(N)`, including the rejection branch. -/
theorem supported_hull {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => hull letter τ u (read x)) Set.univ
      (4 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := widthFourSaturationConstant_nonneg
  by_cases h : 0 < u.height
  · have hf := supported_joinTiles (supported_tile_root hL read τ (u.left h))
      (supported_tile_root hL read τ (u.right h)) τ
    have he : (fun x => hull letter τ u (read x)) =
        (fun x => joinTiles τ (validatedTile letter τ (u.left h) (read x))
          (validatedTile letter τ (u.right h) (read x))) := by funext x; simp [hull, h]
    rw [he]
    convert hf using 1
    · simp
    · ring
  · have hc := HasSupportedProfile.const read (fun x => hull letter τ u (read x))
      (fun x y => by simp [hull, h]) (fun _ => Set.univ)
    exact hc.mono (fun _ => by positivity) (fun _ => Set.Subset.refl _)

/-- A fixed discovered label pays both the hull children and the public tail.
The total `40 K₄ sqrt(N)` includes the capped final multiplication mask. -/
theorem supported_payload {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (q : Option (DyadicNode L)) :
    HasSupportedDual read (fun x => payload letter τ q (read x)) Set.univ
      (40 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := widthFourSaturationConstant_nonneg
  cases q with
  | none =>
    exact (HasSupportedProfile.const read _ (fun x y => rfl) (fun _ => Set.univ)).mono
      (fun _ => by positivity) (fun _ => Set.Subset.refl _)
  | some u =>
    have hg := (supported_widthFour_validatedGap hL read τ u.hi (2 ^ L) le_rfl).support_mono
      (Set.subset_univ _)
    have hg' := hg.cost_mono (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show ((2 ^ L - u.hi : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) by
        exact_mod_cast Nat.sub_le (2 ^ L) u.hi))
      (show 0 ≤ 16 * widthFourSaturationConstant by positivity))
    have hf := supported_joinTiles (supported_hull hL read τ u) hg' τ
    convert hf using 1 <;> first | rfl | (simp <;> ring)

/-- Actual last-hull discovery followed by exact capped hull-plus-tail output
has unconditional pure-four-state clean cost `72 K₄ sqrt(N)`. The label is
retained literally, and payload factors are built on each reaching label fiber.
This is a matrix payload, not yet a canonical positive path certificate. -/
theorem supported_context {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => context letter τ (read x)) (fun _ => Set.univ)
      (fun _ => 72 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hf := supported_discover hL read τ
  have h := hf.descriptorCompose
    (g := fun x => payload letter τ (discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 40 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ))
    (fun q => ((supported_payload hL
      (fiberRead read (fun x => discover letter τ (read x)) q) τ q).supportedProfile).ofKer
        (fun z w => by simp only [z.property, w.property]; rfl))
  exact h.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)


/-- A node matrix agrees with its exact original half-open interval matrix. -/
theorem node_interval (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) (u : DyadicNode L) :
    u.product letter x = intervalProduct letter x u.lo u.hi u.lo_lt_hi.le u.hi_le_length := by
  have h := Tiles.tileProduct_eq (us := [u]) (show Tiles u.lo u.hi [u] from ⟨rfl, rfl⟩)
    u.hi_le_length letter x
  simpa only [tileProduct, tmul_tone] using h

/-- The accepted context is exactly the capped original interval from the last
hull's left endpoint to the padded word's end. -/
theorem payload_interval {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : discover letter τ x = some u) :
    payload letter τ (discover letter τ x) x =
      some (Tropical.CappedProduct.cap τ
        (intervalProduct letter x u.lo (2 ^ L)
          (u.lo_lt_hi.le.trans u.hi_le_length) le_rfl)) := by
  rw [payload_exact hL τ x hu, intervalProduct_split letter x u.lo u.hi (2 ^ L)
    u.lo_lt_hi.le u.hi_le_length le_rfl, ← node_interval letter x u]

/-- The widest switching bound uses only proper entries and is unchanged by capping. -/
theorem widest_cap (τ : ℝ) (M : TMat (k + 4)) :
    widestSwitch (Tropical.CappedProduct.cap τ M) = widestSwitch M := by
  unfold widestSwitch switchingBound
  congr 1
  all_goals apply Tropical.CappedProduct.cap_proper
  all_goals simp [Fin.ext_iff]

/-- The actual retained matrix remains saturated, because its original last
hull is saturated and right extension preserves the pure switching bound. -/
theorem payload_saturated {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : discover letter τ x = some u) :
    (τ : Trop) < widestSwitch (Tropical.CappedProduct.cap τ
      (tmul (u.product letter x)
        (intervalProduct letter x u.hi (2 ^ L) u.hi_le_length le_rfl))) := by
  rw [widest_cap]
  have hs := (discover_sound hL τ x hu).1.1
  obtain ⟨n, y, hy⟩ := nodeProd_eq_linProd letter x u.height u.prefix
  change u.product letter x = linProd letter n y at hy
  unfold Saturated at hs
  unfold widestSwitch
  rw [hy] at hs ⊢
  exact hs.trans_le (pure_linProd_switchingBound_tmul_right hL y
    (isUtri_linProd (fun s => (hL s).toIsUtri) _ _) (Fin.zero_le _))

/-- The retained top entry is present exactly for a positive original
hull-plus-tail path. This is an exact flag, not yet a returned path witness. -/
theorem payload_positive_iff (letter : S → TMat (k + 4)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) (u : DyadicNode L) :
    Tropical.CappedProduct.cap τ
        (intervalProduct letter x u.lo (2 ^ L)
          (u.lo_lt_hi.le.trans u.hi_le_length) le_rfl) 0 (Fin.last (k + 3)) ≠ ⊥ ↔
      (τ : Trop) < intervalProduct letter x u.lo (2 ^ L)
        (u.lo_lt_hi.le.trans u.hi_le_length) le_rfl 0 (Fin.last (k + 3)) :=
  Tropical.CappedProduct.cap_top_ne_bot_iff τ _

end MonoidProduct.DyadicNode.PaidRightContext
