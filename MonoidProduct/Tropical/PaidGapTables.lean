import MonoidProduct.Tropical.PaidGapTableFold
import MonoidProduct.Tropical.PaidTileTables

set_option linter.style.header false

/-! # Complete paid original paths for accepted dyadic gaps -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical
open DyadicNode CappedProduct

variable {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}

/-- Read a total table from a paid tile's records and accepted matrix. The
fallback matrix is used only on rejected tiles, never as an accepted payload. -/
noncomputable def gapTileTable (u : DyadicNode L)
    (r : (ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) × Option (TMat 4)) :
    RetainedTable 2 (2 ^ u.height) :=
  tileTable u r.1 (r.2.getD (tone 4))

/-- A genuine hull-free original gap has a complete retained table assembled
from the paid tile records in public original order. The construction does not
choose any path from the original input word. -/
noncomputable def gapTable (letter : S → TMat 4) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S) : RetainedTable 2 (b - a) :=
  (foldTables τ (fun u => gapTileTable u (tile letter τ u x)) (orderedCover L a b)).cast
    (orderedCover_tiles a b hab hb).tableLength_eq

/-- The assembled table is correct on the actual original interval, including
any positive path that crosses a tile boundary. -/
theorem gapTable_valid {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b) :
    (gapTable letter τ a b hab hb x).Valid τ letter
      (intervalWord x a (b - a) (by omega)) := by
  apply (orderedCover_tiles a b hab hb).foldTables_valid
    (fun a => (hL a).toIsUtri) hb
  intro u hu
  have hn := maximalCover_unsaturated_of_no_minimalSaturated letter x τ
    (window L a b) hgap u ((mem_orderedCover a b u).mp hu)
  simpa only [gapTileTable, tile, validatedTile_of_unsaturated letter τ u x hn,
    Option.getD_some] using tileTable_valid hL τ u x hn

/-- Equal packed records on any public ordered tile list determine its entire
folded table, including every stored original boundary vector. -/
theorem packedTiles_determines_foldTables (letter : S → TMat 4) (τ : ℝ)
    (us : List (DyadicNode L)) (x y : Fin (2 ^ L) → S)
    (h : us.map (fun u => packedTile letter τ u x) =
      us.map (fun u => packedTile letter τ u y)) :
    foldTables τ (fun u => gapTileTable u (tile letter τ u x)) us =
      foldTables τ (fun u => gapTileTable u (tile letter τ u y)) us := by
  apply foldTables_congr
  intro u hu
  have he := (List.map_eq_map_iff.mp h) u hu
  have ht : tile letter τ u x = tile letter τ u y := by
    simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  exact congrArg (gapTileTable u) ht

/-- Equality of the paid ordered transcript fixes every complete original gap
path. This readout needs no inspection of the original letters. -/
theorem gap_determines_gapTable (letter : S → TMat 4) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x y : Fin (2 ^ L) → S)
    (h : gap letter τ a b x = gap letter τ a b y) :
    gapTable letter τ a b hab hb x = gapTable letter τ a b hab hb y := by
  apply congrArg (RetainedTable.cast (orderedCover_tiles a b hab hb).tableLength_eq)
  exact packedTiles_determines_foldTables letter τ _ x y (congrArg Prod.fst h)

/-- Acceptance of the actual paid gap validator suffices for complete table
correctness; no unsaturation of the entire gap is required. -/
theorem gapTable_valid_of_accepted {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S)
    (hacc : (gap letter τ a b x).2 ≠ none) :
    (gapTable letter τ a b hab hb x).Valid τ letter
      (intervalWord x a (b - a) (by omega)) := by
  apply gapTable_valid hL τ a b hab hb x
  intro hh
  exact hacc ((validatedGap_eq_none hL τ a b x).mpr hh)

/-- Retain the paid transcript together with the assembled complete gap table.
Validation remains explicit in the transcript; a rejected gap is not certified. -/
noncomputable def gapWithTable (letter : S → TMat 4) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S) :=
  (gap letter τ a b x, gapTable letter τ a b hab hb x)

open Classical QuantumQueryComplexity in
/-- Complete original gap paths, retained alongside their paid transcript,
have supported clean cost `16 fullDualConstant sqrt(b-a)`. There is no new
oracle assumption and no extra postprocessing disagreement mask. -/
theorem supported_gapWithTable {X : Type} [Fintype X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) :
    HasSupportedDual read (fun x => gapWithTable letter τ a b hab hb (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * WidthThree.fullDualConstant * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  apply (supported_gap hL read τ a b hb).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (gap_determines_gapTable letter τ a b hab hb (read x) (read y) he)
  · exact fun he => congrArg Prod.fst he

/-- A retained top entry supplies its stored genuine positive original-gap
path, with every boundary in its original position. -/
theorem gapTable_positive_path {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b)
    (hp : (gapTable letter τ a b hab hb x).matrix 0 3 ≠ ⊥) :
    (gapTable letter τ a b hab hb x).path 0 3 hp ∈ tpathMono (b - a) 0 3 ∧
    (τ : Trop) < tpathWeight letter (intervalWord x a (b - a) (by omega))
      ((gapTable letter τ a b hab hb x).path 0 3 hp) :=
  (gapTable_valid hL τ a b hab hb x hgap).positive_path (fun a => (hL a).toIsUtri) hp

/-- Acceptance and a retained top entry together certify the stored positive
path directly on the original gap word. -/
theorem gapTable_positive_path_of_accepted {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S)
    (hacc : (gap letter τ a b x).2 ≠ none)
    (hp : (gapTable letter τ a b hab hb x).matrix 0 3 ≠ ⊥) :
    (gapTable letter τ a b hab hb x).path 0 3 hp ∈ tpathMono (b - a) 0 3 ∧
    (τ : Trop) < tpathWeight letter (intervalWord x a (b - a) (by omega))
      ((gapTable letter τ a b hab hb x).path 0 3 hp) :=
  (gapTable_valid_of_accepted hL τ a b hab hb x hacc).positive_path
    (fun a => (hL a).toIsUtri) hp

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
