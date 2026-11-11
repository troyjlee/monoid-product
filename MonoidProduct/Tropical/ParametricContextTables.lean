import MonoidProduct.Tropical.ParametricFinalWitnessTables

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.LocalQuery.ParametricContextTables
open QuantumQueryComplexity DyadicNode WidthParametricPayload CappedProduct Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ} {H : SmallerOutput S k} (D : PathReadout H)

abbrev GapRecord (H : SmallerOutput S k) (L : ℕ) :=
  List (PackedTile H L) × Option (TMat (k + 4))
abbrev TileRecord (H : SmallerOutput S k) (n : ℕ) :=
  (H.Record n × H.Record n) × Option (TMat (k + 4))
abbrev HullRecord (H : SmallerOutput S k) (u : DyadicNode L) :=
  (TileRecord H (2 ^ (u.height - 1)) × TileRecord H (2 ^ (u.height - 1))) × Option (TMat (k + 4))
abbrev BlockRecord (H : SmallerOutput S k) (u : DyadicNode L) :=
  (GapRecord H L × HullRecord H u) × Option (TMat (k + 4))
abbrev FinalRecord (H : SmallerOutput S k) (u : DyadicNode L) :=
  (BlockRecord H u × GapRecord H L) × Option (TMat (k + 4))
abbrev SingleRecord (H : SmallerOutput S k) (u : DyadicNode L) :=
  FinalRecord H u × RetainedTable (k + 2) (2 ^ L - 0)

noncomputable abbrev finalTable := @ParametricFinalWitnessTables.table
noncomputable abbrev finalWithTable := @ParametricFinalWitnessTables.payloadWithTable

noncomputable def singleOutput (letter : S → TMat (k + 4)) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :
    Option (Σ u : DyadicNode L, SingleRecord H u) :=
  match q with
  | none => none
  | some u => if h : 0 < u.height then
      some ⟨u, finalWithTable D letter τ 0 u h (Nat.zero_le _) x⟩ else none

open Classical in
theorem supported_singleOutput {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : Option (DyadicNode L)) :
    HasSupportedDual read (fun x => singleOutput D letter τ q (read x)) Set.univ
      (36 * H.coefficient * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  have hC := H.nonneg
  cases q with
  | none =>
    exact (HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => Set.univ)).mono
      (fun _ => by positivity) (fun _ => Set.Subset.refl _)
  | some u =>
    by_cases h : 0 < u.height
    · have hh := (ParametricFinalWitnessTables.supported_payloadWithTable D hL read τ 0 u h
        (Nat.zero_le _)).support_mono (Set.subset_univ _)
      simpa only [Nat.sub_zero] using hh.ofKer (g := fun x => singleOutput D letter τ (some u)
    (read x))
        (fun x y => by
          simp only [singleOutput, dite_eq_left h]
          change _ ↔ (some ⟨u, finalWithTable D letter τ 0 u h (Nat.zero_le _) (read x)⟩ :
            Option (Σ v : DyadicNode L, SingleRecord H v)) = some ⟨u,
    finalWithTable D letter τ 0 u h (Nat.zero_le _) (read y)⟩
          simp only [Option.some.injEq]
          constructor
          · intro he
            exact congrArg (fun r : SingleRecord H u => (Sigma.mk u r)) he
          · intro he
            exact eq_of_heq (Sigma.mk.inj he).2)
    · exact (HasSupportedProfile.const read _ (fun _ _ => by simp [singleOutput, h])
        (fun _ => Set.univ)).mono (fun _ => by positivity) (fun _ => Set.Subset.refl _)

theorem singleContext_valid {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hu : PaidRightContext.discover letter τ x = some u)
    (hs : ∀ v, MinimalSaturated letter x τ v → v = u) :
    ∃ h : 0 < u.height, True ∧
      (finalTable D letter τ 0 u h (Nat.zero_le _) x).Valid τ letter
        (intervalWord x 0 (2 ^ L - 0) (by simp)) := by
  have hm := (PaidRightContext.discover_sound hL τ x hu).1
  obtain ⟨_, h, _, _⟩ := (minimalSaturated_iff_children hL x τ u).mp hm
  have hv : ParametricDescriptorPayloadFinal.Valid letter τ none u x := by
    refine ⟨⟨⟨h, Nat.zero_le _⟩, ?_, hm, ?_⟩, PaidRightContext.tail_hullFree hL τ x hu⟩
    · simp
    · rintro ⟨v, hv, hp⟩
      have he := hs v hv
      subst v
      have hb := (positions_subset_window_iff u _ _).mp hp
      have := u.lo_lt_hi
      simp only [Validation.cut] at hb
      omega
  exact ⟨h, trivial, ParametricFinalWitnessTables.table_valid D hL τ none u x hv⟩

open Classical WindowHullSearch Tropical.ExactHistory in
theorem supported_discover (H : SmallerOutput S k) {letter : S → TMat (k + 4)} (hL : ∀ s,
    IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => PaidRightContext.discover letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => 32 * (Validation.saturationConstant H) * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  let test := fun (x : X) (u : DyadicNode L) => saturationBit τ (u.product letter (read x))
  have hn (u : DyadicNode L) : HasSupportedProfile read (fun x => test x u)
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => (Validation.saturationConstant H) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (Validation.supported_nodeSaturation H hL read τ u).supportedProfile
  have h := NodeProgram.supported_run_bound (lastCoverProgram L 0 (2 ^ L)) test
    (fun u _ => (Validation.saturationConstant H) * Real.sqrt (u.positions.card : ℝ))
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hn)
    (fun _ => (Validation.saturationConstant H) *
      (16 * Real.sqrt ((window L 0 (2 ^ L)).card : ℝ))) (fun x => by
        rw [List.sum_map_mul_left]
        exact mul_le_mul_of_nonneg_left (lastCoverProgram_sqrt_bound (test x) _ _)
          (Validation.saturationConstant_nonneg H))
  have hr := h.ofKer (g := fun x => PaidRightContext.discover letter τ (read x)) (fun x y => by
    simp only [run_lastCoverProgram, PaidRightContext.discover, test])
  refine hr.mono (fun _ => ?_) (fun _ => Set.subset_univ _)
  rw [card_window _ _ le_rfl]
  simp only [Nat.sub_zero]
  ring_nf
  exact le_rfl


end MonoidProduct.Tropical.LocalQuery.ParametricContextTables
