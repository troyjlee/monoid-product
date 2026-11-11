import MonoidProduct.Tropical.PaidGapTableFold
import MonoidProduct.Tropical.WidthParametricPathTablesPaid

set_option linter.style.header false

/-! # Complete paid original paths for accepted dyadic gaps -/
namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
open DyadicNode CappedProduct

variable {S : Type} [Fintype S] [DecidableEq S] {L k : ℕ}
variable {H : SmallerOutput S k} (D : PathReadout H)

/-- Read a total table from a paid tile's records and accepted matrix. The
fallback matrix is used only on rejected tiles, never as an accepted payload. -/
noncomputable def gapTileTable (u : DyadicNode L)
    (r : (H.Record (2 ^ u.height) × H.Record (2 ^ u.height)) × Option (TMat (k + 4))) :
    RetainedTable (k + 2) (2 ^ u.height) :=
  principalTable (D.decode r.1.1) (D.decode r.1.2) (r.2.getD (tone (k + 4)))

/-- A genuine hull-free original gap has a complete retained table assembled
from the paid tile records in public original order. The construction does not
choose any path from the original input word. -/
noncomputable def gapTable (letter : S → TMat (k + 4)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S) : RetainedTable (k + 2) (b - a) :=
  (foldTables τ (fun u => gapTileTable D u (tile H letter τ u x)) (orderedCover L a b)).cast
    (orderedCover_tiles a b hab hb).tableLength_eq

/-- The assembled table is correct on the actual original interval, including
any positive path that crosses a tile boundary. -/
theorem gapTable_valid {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b) :
    (gapTable D letter τ a b hab hb x).Valid τ letter
      (intervalWord x a (b - a) (by omega)) := by
  apply (orderedCover_tiles a b hab hb).foldTables_valid
    (fun a => (hL a).toIsUtri) hb
  intro u hu
  have hn := maximalCover_unsaturated_of_no_minimalSaturated letter x τ
    (window L a b) hgap u ((mem_orderedCover a b u).mp hu)
  have hv := retainedTile_valid D hL τ u x
    (gapTileTable D u (tile H letter τ u x))
  apply hv
  simp [retainedTile, gapTileTable, tile,
    validatedTile_of_unsaturated letter τ u x hn]

/-- Equal packed records on any public ordered tile list determine its entire
folded table, including every stored original boundary vector. -/
theorem packedTiles_determines_foldTables (letter : S → TMat (k + 4)) (τ : ℝ)
    (us : List (DyadicNode L)) (x y : Fin (2 ^ L) → S)
    (h : us.map (fun u => packedTile H letter τ u x) =
      us.map (fun u => packedTile H letter τ u y)) :
    foldTables τ (fun u => gapTileTable D u (tile H letter τ u x)) us =
      foldTables τ (fun u => gapTileTable D u (tile H letter τ u y)) us := by
  apply foldTables_congr
  intro u hu
  have he := (List.map_eq_map_iff.mp h) u hu
  have ht : tile H letter τ u x = tile H letter τ u y := by
    simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  exact congrArg (gapTileTable D u) ht

/-- Equality of the paid ordered transcript fixes every complete original gap
path. This readout needs no inspection of the original letters. -/
theorem gap_determines_gapTable (letter : S → TMat (k + 4)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x y : Fin (2 ^ L) → S)
    (h : gap H letter τ a b x = gap H letter τ a b y) :
    gapTable D letter τ a b hab hb x = gapTable D letter τ a b hab hb y := by
  apply congrArg (RetainedTable.cast (orderedCover_tiles a b hab hb).tableLength_eq)
  exact packedTiles_determines_foldTables D letter τ _ x y (congrArg Prod.fst h)

/-- Acceptance of the actual paid gap validator suffices for complete table
correctness; no unsaturation of the entire gap is required. -/
theorem gapTable_valid_of_accepted {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S)
    (hacc : (gap H letter τ a b x).2 ≠ none) :
    (gapTable D letter τ a b hab hb x).Valid τ letter
      (intervalWord x a (b - a) (by omega)) := by
  apply gapTable_valid D hL τ a b hab hb x
  intro hh
  exact hacc ((validatedGap_eq_none hL τ a b x).mpr hh)

/-- Retain the paid transcript together with the assembled complete gap table.
Validation remains explicit in the transcript; a rejected gap is not certified. -/
noncomputable def gapWithTable (letter : S → TMat (k + 4)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S) :=
  (gap H letter τ a b x, gapTable D letter τ a b hab hb x)

open Classical QuantumQueryComplexity in
/-- Complete original gap paths, retained alongside their paid transcript,
have supported clean cost `16 fullDualConstant sqrt(b-a)`. There is no new
oracle assumption and no extra postprocessing disagreement mask. -/
theorem supported_gapWithTable {X : Type} [Fintype X]
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) :
    HasSupportedDual read (fun x => gapWithTable D letter τ a b hab hb (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * H.coefficient * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  apply (supported_gap H hL read τ a b hb).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (gap_determines_gapTable D letter τ a b hab hb (read x) (read y) he)
  · exact fun he => congrArg Prod.fst he

/-- A retained top entry supplies its stored genuine positive original-gap
path, with every boundary in its original position. -/
theorem gapTable_positive_path {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b)
    (hp : (gapTable D letter τ a b hab hb x).matrix 0 (Fin.last (k + 3)) ≠ ⊥) :
    (gapTable D letter τ a b hab hb x).path 0 (Fin.last (k + 3)) hp ∈
      tpathMono (b - a) 0 (Fin.last (k + 3)) ∧
    (τ : Trop) < tpathWeight letter (intervalWord x a (b - a) (by omega))
      ((gapTable D letter τ a b hab hb x).path 0 (Fin.last (k + 3)) hp) :=
  (gapTable_valid D hL τ a b hab hb x hgap).positive_path (fun a => (hL a).toIsUtri) hp

/-- Acceptance and a retained top entry together certify the stored positive
path directly on the original gap word. -/
theorem gapTable_positive_path_of_accepted {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S)
    (hacc : (gap H letter τ a b x).2 ≠ none)
    (hp : (gapTable D letter τ a b hab hb x).matrix 0 (Fin.last (k + 3)) ≠ ⊥) :
    (gapTable D letter τ a b hab hb x).path 0 (Fin.last (k + 3)) hp ∈
      tpathMono (b - a) 0 (Fin.last (k + 3)) ∧
    (τ : Trop) < tpathWeight letter (intervalWord x a (b - a) (by omega))
      ((gapTable D letter τ a b hab hb x).path 0 (Fin.last (k + 3)) hp) :=
  (gapTable_valid_of_accepted D hL τ a b hab hb x hacc).positive_path
    (fun a => (hL a).toIsUtri) hp

/-- Acceptance certifies the complete original local table decoded from the
retained previous-width records. -/
theorem gapTileTable_valid_of_accepted {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (ha : (tile H letter τ u x).2 ≠ none) :
    (gapTileTable D u (tile H letter τ u x)).Valid τ letter
      (fun i => x (u.localAddress i)) := by
  apply retainedTile_valid D hL τ u x
  cases hm : (tile H letter τ u x).2 with
  | none => exact (ha hm).elim
  | some M => simp [retainedTile, gapTileTable, hm]

/-- The two public children tile their parent's original interval in order. -/
theorem children_tiles (u : DyadicNode L) (h : 0 < u.height) :
    Tiles u.lo u.hi [u.left h, u.right h] := by
  have hp : 2 ^ u.height = 2 ^ (u.height - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨?_, (child_endpoint_eq u h).symm, ?_⟩
  · simp only [lo, left]
    rw [hp]; ring
  · change (u.right h).hi = u.hi
    simp only [hi, right]
    rw [hp]; ring

/-- Compose both paid child tables in original order. This readout consults
only the child transcripts; rejected children are never certified. -/
noncomputable def hullTable (letter : S → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S) :
    RetainedTable (k + 2) (u.hi - u.lo) :=
  (foldTables τ (fun v => gapTileTable D v (tile H letter τ v x))
    [u.left h, u.right h]).cast (children_tiles u h).tableLength_eq

/-- Accepted child transcripts give a valid whole-hull table on its exact
original interval, including paths crossing the child boundary. -/
theorem hullTable_valid_of_accepted {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hl : (tile H letter τ (u.left h) x).2 ≠ none)
    (hr : (tile H letter τ (u.right h) x).2 ≠ none) :
    (hullTable D letter τ u h x).Valid τ letter
      (intervalWord x u.lo (u.hi - u.lo)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  apply (children_tiles u h).foldTables_valid (fun a => (hL a).toIsUtri) u.hi_le_length
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact gapTileTable_valid_of_accepted D hL τ _ x hl
  · exact gapTileTable_valid_of_accepted D hL τ _ x hr

/-- Minimal saturation supplies both accepted child tables without assuming
any current-width path oracle. -/
theorem hullTable_valid {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hu : MinimalSaturated letter x τ u) :
    (hullTable D letter τ u h x).Valid τ letter
      (intervalWord x u.lo (u.hi - u.lo)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hu
  apply hullTable_valid_of_accepted D hL τ u h x
  · exact fun he => hl ((validatedTile_eq_none letter τ (u.left h) x).mp he)
  · exact fun he => hr ((validatedTile_eq_none letter τ (u.right h) x).mp he)

/-- The full paid hull transcript determines every stored whole-hull path. -/
theorem hull_determines_hullTable (letter : S → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) (x y : Fin (2 ^ L) → S)
    (he : hull H letter τ u h x = hull H letter τ u h y) :
    hullTable D letter τ u h x = hullTable D letter τ u h y := by
  apply congrArg (RetainedTable.cast (children_tiles u h).tableLength_eq)
  apply foldTables_congr
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact congrArg (gapTileTable D _) (congrArg (fun p => p.1.1) he)
  · exact congrArg (gapTileTable D _) (congrArg (fun p => p.1.2) he)

/-- Retain the entire paid hull transcript beside its decoded complete table. -/
noncomputable def hullWithTable (letter : S → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S) :=
  (hull H letter τ u h x, hullTable D letter τ u h x)

open Classical QuantumQueryComplexity in
/-- Stored whole-hull paths preserve the full transcript's equality kernel,
support, and clean cost of four smaller-width coefficients times square root length. -/
theorem supported_hullWithTable {X : Type} [Fintype X]
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) :
    HasSupportedDual read (fun x => hullWithTable D letter τ u h (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  apply (supported_hull H hL read τ u h).ofKer
  intro x y
  exact ⟨fun he => Prod.ext he
    (hull_determines_hullTable D letter τ u h (read x) (read y) he),
    fun he => congrArg Prod.fst he⟩

/-- A finite retained top entry is witnessed by the stored positive original
whole-hull boundary vector, with no semantic path choice from the word. -/
theorem hullTable_positive_path {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hu : MinimalSaturated letter x τ u)
    (hp : (hullTable D letter τ u h x).matrix 0 (Fin.last (k + 3)) ≠ ⊥) :
    (hullTable D letter τ u h x).path 0 (Fin.last (k + 3)) hp ∈
      tpathMono (u.hi - u.lo) 0 (Fin.last (k + 3)) ∧
    (τ : Trop) < tpathWeight letter
      (intervalWord x u.lo (u.hi - u.lo)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega))
      ((hullTable D letter τ u h x).path 0 (Fin.last (k + 3)) hp) :=
  (hullTable_valid D hL τ u h x hu).positive_path (fun a => (hL a).toIsUtri) hp

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
