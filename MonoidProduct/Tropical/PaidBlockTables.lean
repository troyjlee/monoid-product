import MonoidProduct.Tropical.PaidGapTables
import MonoidProduct.Tropical.PaidRichValidation

set_option linter.style.header false

/-! # Complete retained original represented-block paths -/
namespace MonoidProduct.DyadicNode.PaidBlockTables
open Tropical Tropical.CappedProduct Tropical.LocalQuery
  PaidCanonical PaidPhysicalPayload PaidBlockLocator
variable {L : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- Contiguous public tile lists concatenate at their common endpoint. -/
theorem tiles_append {a b c : ℕ} {us vs : List (DyadicNode L)}
    (hu : Tiles a b us) (hv : Tiles b c vs) : Tiles a c (us ++ vs) := by
  induction us generalizing a with
  | nil => change a = b at hu; simpa [hu] using hv
  | cons u us ih => exact ⟨hu.1, ih hu.2⟩

/-- The two children tile precisely their parent's original interval. -/
theorem children_tiles (u : DyadicNode L) (h : 0 < u.height) :
    Tiles u.lo u.hi [u.left h, u.right h] := by
  have hp : 2 ^ u.height = 2 * 2 ^ (u.height - 1) := by
    conv_lhs => rw [show u.height = u.height - 1 + 1 by omega]
    rw [pow_succ, Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [lo, left, hp]; ring
  · exact (child_endpoint_eq u h).symm
  · change (u.right h).hi = u.hi
    simp only [hi, right, hp]; ring

/-- Original-order gap tiles followed by the current hull's two children. -/
def blockTiles (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) :=
  orderedCover L a u.lo ++ [u.left h, u.right h]

/-- The represented list is an exact tiling of the original gap-plus-hull interval. -/
theorem blockTiles_tiles (a : ℕ) (u : DyadicNode L) (h : 0 < u.height)
    (ha : a ≤ u.lo) : Tiles a u.hi (blockTiles a u h) :=
  tiles_append (orderedCover_tiles a u.lo ha (u.lo_lt_hi.le.trans u.hi_le_length))
    (children_tiles u h)

/-- Decode complete original block paths exclusively from the paid tile records. -/
noncomputable def table (letter : S → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) : RetainedTable 2 (u.hi - a) :=
  (foldTables τ (fun v => gapTileTable v (tile letter τ v x)) (blockTiles a u h)).cast
    (blockTiles_tiles a u h ha).tableLength_eq

/-- Genuine minimality and a hull-free gap certify every retained original path,
including paths crossing either child boundary or the gap/hull boundary. -/
theorem table_valid {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S)
    (hg : ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L a u.lo)
    (hu : MinimalSaturated letter x τ u) :
    (table letter τ a u h ha x).Valid τ letter
      (intervalWord x a (u.hi - a) (by have := u.hi_le_length; have := u.lo_lt_hi; omega)) := by
  apply (blockTiles_tiles a u h ha).foldTables_valid (fun s => (hL s).toIsUtri)
    u.hi_le_length
  intro v hv
  have hn : ¬ Saturated letter x τ v := by
    obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hu
    rcases List.mem_append.mp hv with hv | hv
    · exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ
        (window L a u.lo) hg v ((mem_orderedCover a u.lo v).mp hv)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hl
      · exact hr
  simpa only [gapTileTable, tile, validatedTile_of_unsaturated letter τ v x hn,
    Option.getD_some] using tileTable_valid hL τ v x hn

/-- Equal actual paid represented-block transcripts fix the entire stored table. -/
theorem payload_determines_table (letter : S → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x y : Fin (2 ^ L) → S)
    (he : payload letter τ a u h x = payload letter τ a u h y) :
    table letter τ a u h ha x = table letter τ a u h ha y := by
  apply congrArg (RetainedTable.cast (blockTiles_tiles a u h ha).tableLength_eq)
  apply packedTiles_determines_foldTables
  have hg := congrArg (fun z => z.1.1.1) he
  have hh := congrArg (fun z => z.1.2.1) he
  change (gap letter τ a u.lo x).1 = (gap letter τ a u.lo y).1 at hg
  change (tile letter τ (u.left h) x, tile letter τ (u.right h) x) =
    (tile letter τ (u.left h) y, tile letter τ (u.right h) y) at hh
  simp only [blockTiles, List.map_append, List.map_cons, List.map_nil]
  rw [show (orderedCover L a u.lo).map (fun v => packedTile letter τ v x) =
    (orderedCover L a u.lo).map (fun v => packedTile letter τ v y) from hg]
  have hl := congrArg Prod.fst hh
  have hr := congrArg Prod.snd hh
  dsimp only at hl hr
  simp only [packedTile, hl, hr]

/-- Retain the complete block table alongside its paid canonical transcript. -/
noncomputable def withTable (letter : S → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) :=
  (payload letter τ a u h x, table letter τ a u h ha x)

open Classical in
/-- Stored complete block paths preserve the paid original-support cost exactly,
without an extra disagreement mask. -/
theorem supported_withTable {X : Type} [Fintype X]
    {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => withTable letter τ a u h ha (read x))
      (window L a u.hi : Set (Fin (2 ^ L)))
      (16 * WidthThree.fullDualConstant * Real.sqrt ((u.lo - a : ℕ) : ℝ) +
        4 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  apply (supported_payload hL read τ a u h ha).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (payload_determines_table letter τ a u h ha _ _ he)
  · exact fun he => congrArg Prod.fst he

/-- A positive table entry supplies the stored genuine original block path. -/
theorem positive_path {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S)
    (hg : ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L a u.lo)
    (hu : MinimalSaturated letter x τ u)
    (hp : (table letter τ a u h ha x).matrix 0 3 ≠ ⊥) :
    (table letter τ a u h ha x).path 0 3 hp ∈ tpathMono (u.hi - a) 0 3 ∧
    (τ : Trop) < tpathWeight letter
      (intervalWord x a (u.hi - a) (by have := u.hi_le_length; have := u.lo_lt_hi; omega))
      ((table letter τ a u h ha x).path 0 3 hp) :=
  (table_valid hL τ a u h ha x hg hu).positive_path (fun s => (hL s).toIsUtri) hp

/-- Acceptance of the actual rich validator certifies the complete original
represented table, including its original boundary vectors. -/
theorem table_valid_of_rich_accepted {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hg : PaidBlockValidation.Geometry p u) (x : Fin (2 ^ L) → S)
    (ha : (PaidRichValidation.output letter τ p u x).2 ≠ none) :
    (table letter τ (PaidBlockValidation.cut p) u hg.1 hg.2 x).Valid τ letter
      (intervalWord x (PaidBlockValidation.cut p) (u.hi - PaidBlockValidation.cut p)
        (by have := hg.2; have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  have hv := (PaidRichValidation.accepted_iff hL τ p u x).mp ha
  exact table_valid hL τ _ u hg.1 hg.2 x hv.2.2.2 hv.2.2.1

open Classical in
/-- For true fixed unknown-block labels, retaining every original path costs
`40 C₃ sqrt(D)` on the actual represented interval. No ordinal is queried. -/
theorem supported_intrinsic_withTable {X : Type} [Fintype X]
    {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : ℕ) (u : DyadicNode L) (hu : 0 < u.height) (ha : a ≤ u.lo)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hs : ∀ x, source (physicalBoundary (Saturated letter (read x) τ) (h x) (i x)) = a)
    (hull : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    Tropical.ExactHistory.HasSupportedProfile read
      (fun x => withTable letter τ a u hu ha (read x))
      (fun _ => (window L a u.hi : Set (Fin (2 ^ L))))
      (fun x => 40 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  apply (supported_intrinsic_payload hL read τ a u hu ha h i hi hs hull).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (payload_determines_table letter τ a u hu ha _ _ he)
  · exact fun he => congrArg Prod.fst he

/-- Actual rich-output equality fixes the entire decoded represented table,
using its gap records and two labelled child records rather than matrix equality. -/
theorem richOutput_determines_table (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hg : PaidBlockValidation.Geometry p u) (x y : Fin (2 ^ L) → S)
    (he : PaidRichValidation.output letter τ p u x =
      PaidRichValidation.output letter τ p u y) :
    table letter τ (PaidBlockValidation.cut p) u hg.1 hg.2 x =
      table letter τ (PaidBlockValidation.cut p) u hg.1 hg.2 y := by
  apply congrArg (RetainedTable.cast (blockTiles_tiles _ u hg.1 hg.2).tableLength_eq)
  apply packedTiles_determines_foldTables
  have hr := congrArg (fun z => z.1.2) he
  rw [PaidRichValidation.records_exact letter τ p u hg x,
    PaidRichValidation.records_exact letter τ p u hg y] at hr
  have hr := Option.some.inj hr
  have hgap := congrArg Prod.fst hr
  have hl := congrArg (fun z => z.2.1) hr
  have hh := congrArg (fun z => z.2.2) hr
  dsimp only at hgap hl hh
  change (orderedCover L (PaidBlockValidation.cut p) u.lo).map
    (fun v => packedTile letter τ v x) =
    (orderedCover L (PaidBlockValidation.cut p) u.lo).map
    (fun v => packedTile letter τ v y) at hgap
  simp only [blockTiles, List.map_append, List.map_cons, List.map_nil, hgap, hl, hh]

/-- The validated rich output together with every stored original block path.
The geometry is public; acceptance still requires the actual paid validator. -/
noncomputable def richWithTable (letter : S → TMat 4) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hg : PaidBlockValidation.Geometry p u) (x : Fin (2 ^ L) → S) :=
  (PaidRichValidation.output letter τ p u x,
    table letter τ (PaidBlockValidation.cut p) u hg.1 hg.2 x)

open Classical in
/-- Retaining all current-width block paths preserves the complete rich
validation charge, including predecessor queries, without a new output mask. -/
theorem supported_richWithTable {X : Type} [Fintype X]
    {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hg : PaidBlockValidation.Geometry p u) :
    HasSupportedDual read (fun x => richWithTable letter τ p u hg (read x))
      (PaidBlockValidation.support p u) (PaidBlockValidation.cost p u) := by
  apply (PaidRichValidation.supported_output hL read τ p u).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (richOutput_determines_table letter τ p u hg _ _ he)
  · exact fun he => congrArg Prod.fst he

open Classical in
/-- Actual fixed unknown-block labels give fully validated rich output and
complete original path tables at `272 C₃ sqrt(D)` on the full validation support. -/
theorem supported_intrinsic_richWithTable {X : Type} [Fintype X]
    {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hg : PaidBlockValidation.Geometry p u)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, PaidValidationMass.predecessor (Saturated letter (read x) τ) (h x) (i x) = p)
    (hu : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    Tropical.ExactHistory.HasSupportedProfile read
      (fun x => richWithTable letter τ p u hg (read x))
      (fun _ => PaidBlockValidation.support p u)
      (fun x => 272 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  apply (PaidRichValidation.supported_intrinsic_output hL read τ p u h i hi hp hu).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (richOutput_determines_table letter τ p u hg _ _ he)
  · exact fun he => congrArg Prod.fst he

end MonoidProduct.DyadicNode.PaidBlockTables
