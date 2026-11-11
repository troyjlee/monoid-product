import MonoidProduct.Tropical.OrderedGapCover
import MonoidProduct.Tropical.NodeProgramSupport
import MonoidProduct.Tropical.DyadicSearchPrograms

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Paid last-hull discovery and its following tail

The last intrinsic hull is discovered by an actual node program. Only after
retaining that label is the following original interval read. Its factors are
constructed on the reaching label fiber, so the input-dependent endpoint is
not free advice. This module covers the discovery and tail portion of the
right-boundary paragraph of `constant.tex`; it does not yet return witnesses.
-/

namespace MonoidProduct.DyadicNode.PaidRightContext
open QuantumQueryComplexity WindowHullSearch Tropical.LocalQuery Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ}

/-- The canonically last minimal hull of the original padded word. -/
noncomputable def discover (letter : S → TMat (k + 4)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) : Option (DyadicNode L) :=
  lastViaCover (fun u => saturationBit τ (u.product letter x)) 0 (2 ^ L)

/-- A retained boundary selects a public tail; the absent-hull branch performs
no tail queries and returns `none`. -/
noncomputable def tail (letter : S → TMat (k + 4)) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) : Option (TMat (k + 4)) :=
  match q with
  | none => none
  | some u => validatedGap letter τ u.hi (2 ^ L) x

/-- The paid descriptor retains the discovered node literally alongside its
validated following-tail matrix. -/
noncomputable def descriptor (letter : S → TMat (k + 4)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) :=
  (discover letter τ x, tail letter τ (discover letter τ x) x)

private theorem test_exact (letter : S → TMat (k + 4)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) (u : DyadicNode L) :
    saturationBit τ (u.product letter x) = true ↔ Saturated letter x τ u := by
  classical
  unfold saturationBit widestSwitch Saturated
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Successful discovery really is the globally last intrinsic minimal hull. -/
theorem discover_sound {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : discover letter τ x = some u) :
    Last (Saturated letter x τ) 0 (2 ^ L) u :=
  lastViaCover_sound _ (test_exact letter τ x) (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) _ _ hu

/-- The actual following tail contains no complete intrinsic minimal hull. -/
theorem tail_hullFree {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : discover letter τ x = some u) :
    ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L u.hi (2 ^ L) := by
  have hs := (last_valid_iff_detector _ (test_exact letter τ x)
    (saturated_hereditary hL x τ) 0 (2 ^ L) u).mp (discover_sound hL τ x hu)
  exact (lastViaCover_none_iff _ (test_exact letter τ x)
    (saturated_hereditary hL x τ) u.hi (2 ^ L)).mp hs.2.2

/-- Once discovered, the following-tail matrix equals the capped product of
that exact original interval, rather than a product in a rebuilt tree. -/
theorem tail_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : discover letter τ x = some u) :
    tail letter τ (discover letter τ x) x =
      some (Tropical.CappedProduct.cap τ
        (intervalProduct letter x u.hi (2 ^ L) u.hi_le_length le_rfl)) := by
  rw [hu]
  exact validatedGap_eq_cap hL τ _ _ u.hi_le_length le_rfl x (tail_hullFree hL τ x hu)

/-- Concrete pure-four-state discovery factors use the actual last-cover
program. Their root cost is `32 K₄ sqrt(N)`, not a supplied output factor. -/
theorem supported_discover {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => discover letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => 32 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  let test := fun (x : X) (u : DyadicNode L) => saturationBit τ (u.product letter (read x))
  have hn (u : DyadicNode L) : HasSupportedProfile read (fun x => test x u)
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_widthFour_nodeSaturation hL read τ u).supportedProfile
  have h := NodeProgram.supported_run_bound (lastCoverProgram L 0 (2 ^ L)) test
    (fun u _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ))
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hn)
    (fun _ => widthFourSaturationConstant *
      (16 * Real.sqrt ((window L 0 (2 ^ L)).card : ℝ))) (fun x => by
        rw [List.sum_map_mul_left]
        exact mul_le_mul_of_nonneg_left (lastCoverProgram_sqrt_bound (test x) _ _)
          widthFourSaturationConstant_nonneg)
  have hr := h.ofKer (g := fun x => discover letter τ (read x)) (fun x y => by
    simp only [run_lastCoverProgram, discover, test])
  refine hr.mono (fun _ => ?_) (fun _ => Set.subset_univ _)
  rw [card_window _ _ le_rfl]
  simp only [Nat.sub_zero]
  ring_nf
  exact le_rfl

/-- Last-hull discovery followed by the selected tail is genuinely paid:
`48 K₄ sqrt(N)` suffices without any assumed gap or discovery factor. The
second-stage gap factors are instantiated on the shared discovered-label
fiber and its literal endpoint, including unreachable labels. -/
theorem supported_descriptor {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => descriptor letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => 48 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := widthFourSaturationConstant_nonneg
  have hf := supported_discover hL read τ
  have ht : ∀ q, HasSupportedProfile
      (fiberRead read (fun x => discover letter τ (read x)) q)
      (fun z => tail letter τ (discover letter τ (read z.val)) (read z.val))
      (fun _ => Set.univ)
      (fun _ => 16 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
    intro q
    cases q with
    | none =>
      apply (HasSupportedProfile.const _ _ (fun z w => by
        simp only [z.property, w.property, tail]) (fun _ => Set.univ)).mono
      · intro z; positivity
      · intro z; exact Set.Subset.refl _
    | some u =>
      have hg := (supported_widthFour_validatedGap hL
        (fiberRead read (fun x => discover letter τ (read x)) (some u))
        τ u.hi (2 ^ L) le_rfl).supportedProfile
      have he := hg.ofKer (g := fun z =>
        tail letter τ (discover letter τ (read z.val)) (read z.val))
        (fun z w => by simp only [z.property, w.property, tail]; rfl)
      apply he.mono
      · intro z
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (2 ^ L) u.hi))
          (by positivity)
      · intro z; exact Set.subset_univ _
  have h := hf.descriptorCompose
    (g := fun x => tail letter τ (discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 16 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) ht
  exact h.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)


/-- No discovered hull is equivalent to an unsaturated original root. -/
theorem discover_none_iff {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) :
    discover letter τ x = none ↔ ¬ Saturated letter x τ (root L) := by
  rw [discover, lastViaCover_none_iff _ (test_exact letter τ x)
    (saturated_hereditary hL x τ)]
  constructor
  · intro hn hs
    obtain ⟨u, _, hu⟩ := exists_minimalSaturated_below hs
    exact hn ⟨u, hu, (positions_subset_window_iff u _ _).mpr ⟨Nat.zero_le _, u.hi_le_length⟩⟩
  · rintro hn ⟨u, hu, _⟩
    exact hn (saturated_hereditary hL x τ (below_root u) hu.1)

/-- The no-hull branch is a valid negative top-threshold answer on the whole root. -/
theorem root_negative {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (hn : discover letter τ x = none) :
    (root L).product letter x 0 (Fin.last (k + 3)) ≤ (τ : Trop) :=
  unsaturated_top_le hL x τ (root L) ((discover_none_iff hL τ x).mp hn)

end MonoidProduct.DyadicNode.PaidRightContext
