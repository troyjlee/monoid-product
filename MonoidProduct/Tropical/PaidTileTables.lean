import MonoidProduct.Tropical.PaidTileLocalPaths
import MonoidProduct.Tropical.PaidGapPaths

set_option linter.style.header false

/-! # Complete retained tables decoded from paid unsaturated tiles -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical
open DyadicNode CappedProduct

/-- A total boundary-vector decoder using only public tile coordinates and paid
shorter records. Malformed or absent records receive a constant default. -/
noncomputable def tileBoundary {L : ℕ} (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height))
    (s t : Fin 4) : Fin (2 ^ u.height + 1) → Fin 4 :=
  match s.val, t.val with
  | 0, 1 => (adjacentTilePath (root u.height) r 0).getD (fun _ => s)
  | 1, 2 => (adjacentTilePath (root u.height) r 1).getD (fun _ => s)
  | 2, 3 => (adjacentTilePath (root u.height) r 2).getD (fun _ => s)
  | 0, 2 => (leadingTilePath (root u.height) r).getD (fun _ => s)
  | 1, 3 => (trailingTilePath (root u.height) r).getD (fun _ => s)
  | _, _ => fun _ => s

/-- Package an already paid matrix and its original local boundary vectors.
There is no input-word argument and no semantic optimal-path selection. -/
noncomputable def tileTable {L : ℕ} (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height))
    (M : TMat 4) : RetainedTable 2 (2 ^ u.height) where
  matrix := M
  path s t _ := tileBoundary u r s t

/-- The table retains the supplied matrix unchanged. -/
@[simp] theorem tileTable_matrix {L : ℕ} (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) (M : TMat 4) :
    (tileTable u r M).matrix = M := rfl

private theorem getD_correct {α : Type} {o : Option α} (d : α) (P : α → Prop)
    (hc : o ≠ none) (hs : ∀ p, o = some p → P p) : P (o.getD d) := by
  cases o with
  | none => exact (hc rfl).elim
  | some p => exact hs p rfl

variable {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}

/-- Every finite entry of a genuine unsaturated tile has the stored original
monotone path attaining its value, including the four diagonal constant paths.
Lower entries and the capped full top are absent. -/
theorem tileTable_valid {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hu : ¬ Saturated letter x τ u) :
    (tileTable u (shorter letter u x) (cap τ (u.product letter x))).Valid
      τ letter (fun i => x (u.localAddress i)) := by
  have hU : IsUtri (u.product letter x) := by
    rw [u.product_eq_linProd_localAddress]
    exact isUtri_linProd (fun a => (hL a).toIsUtri) _ _
  have ht : cap τ (u.product letter x) 0 3 = ⊥ :=
    cap_top_of_le (unsaturated_top_le hL x τ u hu)
  refine ⟨?_, ?_⟩
  · rw [tileTable_matrix, cappedLinProd_eq_cap (fun a => (hL a).toIsUtri),
      u.product_eq_linProd_localAddress]
  · intro s t hn
    change cap τ (u.product letter x) s t ≠ ⊥ at hn
    change tileBoundary u (shorter letter u x) s t ∈ _ ∧
      tpathWeight letter (fun i => x (u.localAddress i))
        (tileBoundary u (shorter letter u x) s t) = cap τ (u.product letter x) s t
    fin_cases s <;> fin_cases t
    all_goals try { exact (hn ht).elim }
    all_goals try {
      exact (hn ((isUtri_cap τ hU).below _ _ (by decide))).elim }
    all_goals try {
      simp only [tileBoundary]
      rw [cap_diag, hU.diag]
      exact ⟨mem_tpathMono.mpr ⟨rfl, rfl, fun _ => le_rfl⟩,
        by simp [tpathWeight, (hL _).toIsUtri.diag]⟩ }
    all_goals rw [cap_proper τ _ _ _ (by decide)] at hn ⊢
    · exact getD_correct _ _ (local_adjacent_complete hL u x 0 hn)
        (fun p hp => local_adjacent_correct hL u x 0 p hp)
    · exact getD_correct _ _ (local_leading_complete hL u x hn)
        (fun p hp => local_leading_correct hL u x p hp)
    · exact getD_correct _ _ (local_adjacent_complete hL u x 1 hn)
        (fun p hp => local_adjacent_correct hL u x 1 p hp)
    · exact getD_correct _ _ (local_trailing_complete hL u x hn)
        (fun p hp => local_trailing_correct hL u x p hp)
    · exact getD_correct _ _ (local_adjacent_complete hL u x 2 hn)
        (fun p hp => local_adjacent_correct hL u x 2 p hp)

/-- Decode an accepted paid tile, preserving explicit rejection of saturation. -/
noncomputable def retainedTile (u : DyadicNode L)
    (r : (ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) × Option (TMat 4)) :
    Option (RetainedTable 2 (2 ^ u.height)) :=
  r.2.map (tileTable u r.1)

/-- Genuine unsaturated paid records decode to the valid actual local table. -/
theorem retainedTile_of_unsaturated {letter : S → TMat 4}
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hu : ¬ Saturated letter x τ u) :
    retainedTile u (tile letter τ u x) =
      some (tileTable u (shorter letter u x) (cap τ (u.product letter x))) := by
  simp only [retainedTile, tile, validatedTile_of_unsaturated letter τ u x hu,
    Option.map_some]

/-- Every accepted table decoded from authentic paid records is valid on the
actual tile word. Acceptance itself rules out saturation. -/
theorem retainedTile_valid {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (R : RetainedTable 2 (2 ^ u.height))
    (hr : retainedTile u (tile letter τ u x) = some R) :
    R.Valid τ letter (fun i => x (u.localAddress i)) := by
  have hu : ¬ Saturated letter x τ u := by
    intro hs
    have hn := (validatedTile_eq_none letter τ u x).mpr hs
    simp only [retainedTile, tile, hn, Option.map_none] at hr
    cases hr
  rw [retainedTile_of_unsaturated τ u x hu] at hr
  cases Option.some.inj hr
  exact tileTable_valid hL τ u x hu

/-- The full paid transcript retains the complete table as free postprocessing. -/
noncomputable def tileWithTable (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  (tile letter τ u x, retainedTile u (tile letter τ u x))

open Classical QuantumQueryComplexity in
/-- Retaining all table paths preserves exactly the supported two-shorter-call
cost, without any additional original-input queries or disagreement mask. -/
theorem supported_tileWithTable {X : Type} [Fintype X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tileWithTable letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  apply (supported_tile hL read τ u).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (retainedTile u) he)
  · exact fun he => congrArg Prod.fst he

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
