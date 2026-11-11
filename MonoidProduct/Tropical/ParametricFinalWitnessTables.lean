import MonoidProduct.Tropical.ParametricDescriptorPayloadFinal
import MonoidProduct.Tropical.ParametricWitnessAssembly

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Complete original final-suffix paths decoded solely from paid records. -/
namespace MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables
open DyadicNode CappedProduct WidthParametricPayload
open WidthParametricPayload.Validation
open ParametricDescriptorPayloadFinal
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X]
  {L k : ℕ} {H : SmallerOutput S k} (D : PathReadout H)

/-- Look up and decode a paid tile without inspecting any original letter.
Missing records receive a bottom table, which is never certified as accepted. -/
noncomputable def decodeTile (rs : List (PackedTile H L)) (u : DyadicNode L) :
    RetainedTable (k + 2) (2 ^ u.height) := by
  classical
  exact if h : ∃ r, (⟨u, r⟩ : PackedTile H L) ∈ rs then
    gapTileTable D u h.choose
  else ⟨fun _ _ => ⊥, fun s _ _ _ => s⟩

/-- Actual packed records decode to the corresponding retained local table. -/
theorem decodeTile_records (letter : S → TMat (k + 4)) (τ : ℝ)
    (us : List (DyadicNode L)) (x : Fin (2 ^ L) → S) (u : DyadicNode L)
    (hu : u ∈ us) :
    decodeTile D (us.map (fun v => packedTile H letter τ v x)) u =
      gapTileTable D u (tile H letter τ u x) := by
  classical
  have hex : ∃ r, (⟨u, r⟩ : PackedTile H L) ∈
      us.map (fun v => packedTile H letter τ v x) :=
    ⟨tile H letter τ u x, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  rw [decodeTile, dite_eq_left hex]
  obtain ⟨v, _, he⟩ := List.mem_map.mp hex.choose_spec
  have hv : v = u := congrArg Sigma.fst he
  subst v
  have hr : tile H letter τ u x = hex.choose := by
    simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  rw [hr]

/-- Public final geometry and paid records determine the complete suffix table.
The decoder has no original-word argument. -/
noncomputable def decode (τ : ℝ) (a : ℕ) (u : DyadicNode L)
    (h : 0 < u.height) (ha : a ≤ u.lo) (rs : List (PackedTile H L)) :
    RetainedTable (k + 2) (2 ^ L - a) :=
  (foldTables τ (decodeTile D rs) (PaidCanonical.Context.finalTiles a u h)).cast
    (PaidCanonical.Context.finalTiles_tiles a u h ha).tableLength_eq

/-- The actual final table is the word-independent decoder applied to paid records. -/
noncomputable def table (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) : RetainedTable (k + 2) (2 ^ L - a) :=
  decode D τ a u h ha (records H letter τ a u h x)

/-- Decoding the actual transcript agrees with folding its actual local tables. -/
theorem table_eq_fold (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) :
    table D letter τ a u h ha x =
      (foldTables τ (fun v => gapTileTable D v (tile H letter τ v x))
        (PaidCanonical.Context.finalTiles a u h)).cast
          (PaidCanonical.Context.finalTiles_tiles a u h ha).tableLength_eq := by
  apply congrArg (RetainedTable.cast
    (PaidCanonical.Context.finalTiles_tiles a u h ha).tableLength_eq)
  apply foldTables_congr
  intro v hv
  exact decodeTile_records D letter τ _ x v hv

/-- Every accepted final label decodes a valid complete original suffix table. -/
theorem table_valid {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : ParametricDescriptorPayloadFinal.Valid letter τ p u x) :
    (table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x).Valid τ letter
      (intervalWord x (cut p) (2 ^ L - cut p)
        (by have := hv.1.1.2; have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  rw [table_eq_fold]
  apply (PaidCanonical.Context.finalTiles_tiles (cut p) u hv.1.1.1 hv.1.1.2).foldTables_valid
    (fun s => (hL s).toIsUtri) le_rfl
  intro v hmem
  have hn : ¬ Saturated letter x τ v := by
    rcases List.mem_append.mp hmem with hp | ht
    · exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ _ hv.1.2.2.2 v
        ((mem_orderedCover _ _ v).mp hp)
    obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hv.1.2.2.1
    rcases List.mem_cons.mp ht with he | ht
    · subst v; exact hl
    rcases List.mem_cons.mp ht with he | ht
    · subst v; exact hr
    exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ _ hv.2 v
      ((mem_orderedCover _ _ v).mp ht)
  apply gapTileTable_valid_of_accepted D hL τ v x
  exact fun he => hn ((validatedTile_eq_none letter τ v x).mp he)

/-- A finite decoded top entry supplies the stored positive path on the exact
original suffix, including all crossings of gap and hull-child boundaries. -/
theorem table_positive_path {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : ParametricDescriptorPayloadFinal.Valid letter τ p u x)
    (hp : (table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x).matrix
      0 (Fin.last (k + 3)) ≠ ⊥) :
    (table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x).path 0 (Fin.last (k + 3)) hp ∈
      tpathMono (2 ^ L - cut p) 0 (Fin.last (k + 3)) ∧
    (τ : Trop) < tpathWeight letter
      (intervalWord x (cut p) (2 ^ L - cut p)
        (by have := hv.1.1.2; have := u.lo_lt_hi; have := u.hi_le_length; omega))
      ((table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x).path 0 (Fin.last (k + 3)) hp) :=
  (table_valid D hL τ p u x hv).positive_path (fun s => (hL s).toIsUtri) hp

/-- Attach complete original suffix tables to accepted validation records.
Rejected claims stay rejected; all decoding uses only the paid transcript. -/
noncomputable def retain (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (r : Option (List (PackedTile H L) × Option (TMat (k + 4)))) :
    Option (RetainedTable (k + 2) (2 ^ L - cut p)) := by
  classical
  exact if h : Geometry p u then r.map (fun z => decode D τ (cut p) u h.1 h.2 z.1)
    else none

/-- Total final records retained beside their decoded original paths. -/
noncomputable def validateWithTable (letter : S → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  let r := ParametricDescriptorPayloadFinal.validate H letter τ p u x
  (r, retain D τ p u r)

open Classical in
/-- Keeping all original suffix paths preserves the paid validator's equality
kernel, original support, and exact cost, without another disagreement mask. -/
theorem supported_validateWithTable {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validateWithTable D letter τ p u (read x))
      (ParametricDescriptorPayloadFinal.support p)
      (ParametricDescriptorPayloadFinal.cost H p u) := by
  apply (ParametricDescriptorPayloadFinal.supported_validate H hL read τ p u).ofKer
  intro x y
  exact ⟨fun he => Prod.ext he (congrArg (retain D τ p u) he),
    fun he => congrArg Prod.fst he⟩

/-- Accepted final validation returns precisely the complete valid suffix table. -/
theorem retain_validated {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : ParametricDescriptorPayloadFinal.Valid letter τ p u x) :
    (validateWithTable D letter τ p u x).2 =
      some (table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x) := by
  classical
  simp only [validateWithTable, validate_exact H hL τ p u x hv, retain,
    dite_eq_left hv.1.1, Option.map_some, table]

/-- The positive flag in the paid matrix selects the same decoded table,
so no separately chosen semantic witness is needed. -/
theorem table_matrix {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : ParametricDescriptorPayloadFinal.Valid letter τ p u x) :
    (ParametricDescriptorPayloadFinal.validate H letter τ p u x).bind (fun z => z.2) =
      some (table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x).matrix := by
  rw [validate_exact H hL τ p u x hv, (table_valid D hL τ p u x hv).1,
    cappedLinProd_eq_cap (fun s => (hL s).toIsUtri)]
  rfl

open Classical PaidPhysicalPayload PaidBlockLocator in
/-- Complete retained original final paths keep the validator's explicit
`336 C sqrt(own mass)` charge, with no additional query cost. -/
theorem supported_validateWithTable_ownMass
    {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (P : DyadicNode L → Prop) (h : 0 < hullCount P) :
    HasSupportedDual read
      (fun x => validateWithTable D letter τ (predecessor P h (hullCount P - 1))
        (physicalHull P h (hullCount P - 1)) (read x))
      (ParametricDescriptorPayloadFinal.support (predecessor P h (hullCount P - 1)))
      (336 * H.coefficient * Real.sqrt ((physicalFamily P h).mass (hullCount P - 1))) :=
  (supported_validateWithTable D hL read τ _ _).cost_mono
    (ParametricDescriptorPayloadFinal.cost_le H P h)

/-- Acceptance itself supplies the complete suffix correctness predicate;
no external hull-free-prefix or hull-free-tail promise is required. -/
theorem accepted_table_valid {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S)
    (ha : ParametricDescriptorPayloadFinal.validate H letter τ p u x ≠ none) :
    ∃ hb : cut p ≤ 2 ^ L, ∃ R : RetainedTable (k + 2) (2 ^ L - cut p),
      (validateWithTable D letter τ p u x).2 = some R ∧
      R.Valid τ letter (intervalWord x (cut p) (2 ^ L - cut p) (by omega)) := by
  have hv := (ParametricDescriptorPayloadFinal.validate_ne_none_iff H hL τ p u x).mp ha
  have hb : cut p ≤ 2 ^ L := hv.1.1.2.trans (u.lo_lt_hi.le.trans u.hi_le_length)
  exact ⟨hb, table D letter τ (cut p) u hv.1.1.1 hv.1.1.2 x,
    retain_validated D hL τ p u x hv, table_valid D hL τ p u x hv⟩

/-- Equal full suffix payloads determine the same ordered paid tile records. -/
theorem payload_determines_records (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (x y : Fin (2 ^ L) → S)
    (he : ParametricDescriptorPayloadFinal.payload H letter τ a u h x =
      ParametricDescriptorPayloadFinal.payload H letter τ a u h y) :
    records H letter τ a u h x = records H letter τ a u h y := by
  have hg := congrArg (fun z => z.1.1.1.1.1) he
  have ht := congrArg (fun z => z.1.2.1) he
  have hl := congrArg (fun z => z.1.1.1.2.1.1) he
  have hr := congrArg (fun z => z.1.1.1.2.1.2) he
  change (gap H letter τ a u.lo x).1 = (gap H letter τ a u.lo y).1 at hg
  change (gap H letter τ u.hi (2 ^ L) x).1 =
    (gap H letter τ u.hi (2 ^ L) y).1 at ht
  simp only [records, PaidCanonical.Context.finalTiles, PaidCanonical.Context.tiles,
    List.map_append, List.map_cons]
  change (gap H letter τ a u.lo x).1 ++
    packedTile H letter τ (u.left h) x :: packedTile H letter τ (u.right h) x ::
    (gap H letter τ u.hi (2 ^ L) x).1 = _
  unfold packedTile
  dsimp only [ParametricDescriptorPayloadFinal.payload, Validation.payload, hull] at hl hr
  rw [hg, ht, hl, hr]
  rfl

/-- Retain all decoded final paths beside the full, unmasked suffix payload. -/
noncomputable def payloadWithTable (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo) (x : Fin (2 ^ L) → S) :=
  (ParametricDescriptorPayloadFinal.payload H letter τ a u h x, table D letter τ a u h ha x)

open Classical in
/-- Complete suffix paths retain the full payload's exact equality kernel and
`36 C sqrt(suffix length)` cost on its original suffix support. -/
theorem supported_payloadWithTable {letter : S → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => payloadWithTable D letter τ a u h ha (read x))
      (window L a (2 ^ L) : Set (Fin (2 ^ L)))
      (36 * H.coefficient * Real.sqrt ((2 ^ L - a : ℕ) : ℝ)) := by
  apply (ParametricDescriptorPayloadFinal.supported_payload H hL read τ a u h ha).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (decode D τ a u h ha)
      (payload_determines_records letter τ a u h (read x) (read y) he))
  · exact fun he => congrArg Prod.fst he

end MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables
