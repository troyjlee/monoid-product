import MonoidProduct.Tropical.WidthParametricPathTables
import MonoidProduct.Tropical.WidthParametricPayload

set_option linter.style.header false

/-! # Paid smaller-output path decoding at arbitrary width

Only previous-width records carry the additional full-path specification.
Current-width retained paths are constructed, not assumed.
-/
namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
open CappedProduct DyadicNode QuantumQueryComplexity

variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}

/-- Additional previous-width witness readout for a paid output specification.
The decoder sees a record only; its correctness is proved separately on words. -/
structure PathReadout (H : SmallerOutput S k) where
  decode : {n : ℕ} → H.Record n → FullTable (k + 3) n
  valid : ∀ {n} {letter : S → TMat (k + 3)}, (∀ a, IsPure (letter a)) →
    ∀ x : Fin n → S, (decode (H.record letter x)).Valid letter x

variable {H : SmallerOutput S k} (D : PathReadout H)

/-- Decode an accepted tile using only its two paid shorter records and matrix.
Rejected saturated tiles remain explicit and cannot produce phantom paths. -/
def retainedTile {L : ℕ} (u : DyadicNode L)
    (r : (H.Record (2 ^ u.height) × H.Record (2 ^ u.height)) ×
      Option (TMat (k + 4))) : Option (RetainedTable (k + 2) (2 ^ u.height)) :=
  r.2.map (principalTable (D.decode r.1.1) (D.decode r.1.2))

/-- An actual unsaturated tile decodes to correct original local paths.
Only the two previous-width path-readout theorems are assumed. -/
theorem retainedTile_valid {L : ℕ} {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (R : RetainedTable (k + 2) (2 ^ u.height))
    (hr : retainedTile D u (tile H letter τ u x) = some R) :
    R.Valid τ letter (fun i => x (u.localAddress i)) := by
  have hu : ¬ Saturated letter x τ u := by
    intro hs
    have hn := (validatedTile_eq_none letter τ u x).mpr hs
    simp only [retainedTile, tile, hn, Option.map_none] at hr
    cases hr
  simp only [retainedTile, tile, validatedTile_of_unsaturated letter τ u x hu,
    Option.map_some] at hr
  cases Option.some.inj hr
  rw [u.product_eq_linProd_localAddress]
  apply principalTable_valid (fun a => (hL a).toIsUtri)
  · exact D.valid (fun a => (hL a).leadingPrincipal) _
  · exact D.valid (fun a => (hL a).trailingPrincipal) _
  · rw [← u.product_eq_linProd_localAddress]
    exact unsaturated_top_le hL x τ u hu

/-- Retain decoded vectors alongside the original paid tile transcript. -/
noncomputable def tileWithTable {L : ℕ} (letter : S → TMat (k + 4))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  (tile H letter τ u x, retainedTile D u (tile H letter τ u x))

open Classical in
/-- Adding word-independent decoded tables preserves the exact paid output
kernel and its supported cost, with no additional queries or output mask. -/
theorem supported_tileWithTable {X : Type} [Fintype X] {L : ℕ}
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tileWithTable D letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  apply (supported_tile H hL read τ u).ofKer
  intro x y
  exact ⟨fun h => Prod.ext h (congrArg (retainedTile D u) h),
    fun h => congrArg Prod.fst h⟩

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
