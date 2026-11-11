import MonoidProduct.Tropical.PaidCanonicalContext
import MonoidProduct.Tropical.PaidGapTables

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Complete original right-context tables decoded from paid canonical transcripts. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context
open QuantumQueryComplexity DyadicNode CappedProduct Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

/-- The two original hull children followed by the ordered original final tail. -/
def tiles (u : DyadicNode L) (h : 0 < u.height) : List (DyadicNode L) :=
  u.left h :: u.right h :: orderedCover L u.hi (2 ^ L)

/-- These public pieces tile exactly the original hull-plus-tail interval. -/
theorem tiles_tiles (u : DyadicNode L) (h : 0 < u.height) :
    Tiles u.lo (2 ^ L) (tiles u h) := by
  have hp : 2 ^ u.height = 2 * 2 ^ (u.height - 1) := by
    conv_lhs => rw [show u.height = (u.height - 1) + 1 by omega]
    rw [pow_succ, Nat.mul_comm]
  have hl : (u.left h).lo = u.lo := by simp [lo, left, hp]; ring
  have hm : (u.right h).lo = (u.left h).hi := by simp [lo, hi, left, right]
  have hr : (u.right h).hi = u.hi := by simp [hi, right, hp]; ring
  exact ⟨hl, hm, hr ▸ orderedCover_tiles u.hi (2 ^ L) u.hi_le_length le_rfl⟩

/-- A complete context table formed solely by decoding paid tile records and
composing their retained matrices and vectors in original physical order. -/
noncomputable def table (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S) :
    RetainedTable 2 (2 ^ L - u.lo) :=
  (foldTables τ (fun v => gapTileTable v (tile letter τ v x)) (tiles u h)).cast
    (tiles_tiles u h).tableLength_eq

/-- Actual last-hull discovery makes every context component an unsaturated
original tile, including both hull children and every tile of the final tail. -/
theorem tiles_unsaturated {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (u : DyadicNode L) (h : 0 < u.height)
    (hu : PaidRightContext.discover letter τ x = some u) :
    ∀ v ∈ tiles u h, ¬ Saturated letter x τ v := by
  obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp
    (PaidRightContext.discover_sound hL τ x hu).1
  intro v hv
  rcases List.mem_cons.mp hv with he | hv
  · subst v; exact hl
  rcases List.mem_cons.mp hv with he | hv
  · subst v; exact hr
  exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ _
    (PaidRightContext.tail_hullFree hL τ x hu) v ((mem_orderedCover _ _ v).mp hv)

/-- The decoded context table is valid on the exact original interval, not
on a rebuilt tree or an abstract word with relocated source addresses. -/
theorem table_valid {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (u : DyadicNode L) (h : 0 < u.height)
    (hu : PaidRightContext.discover letter τ x = some u) :
    (table letter τ u h x).Valid τ letter
      (intervalWord x u.lo (2 ^ L - u.lo)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  apply (tiles_tiles u h).foldTables_valid (fun a => (hL a).toIsUtri) le_rfl
  intro v hv
  have hn := tiles_unsaturated hL τ x u h hu v hv
  simpa only [gapTileTable, tile, validatedTile_of_unsaturated letter τ v x hn,
    Option.getD_some] using tileTable_valid hL τ v x hn

/-- Equal rich context payloads give identical complete context tables.
All path choices therefore depend only on already paid records. -/
theorem payload_determines_table (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) (x y : Fin (2 ^ L) → S)
    (he : payload letter τ (some u) x = payload letter τ (some u) y) :
    table letter τ u h x = table letter τ u h y := by
  have hh := congrArg (fun p : (Record L × Record L) × Option (TMat 4) => p.1)
    (Option.some.inj he)
  have hc := congrArg (fun p : Record L × Record L => p.1.1) hh
  have hg := congrArg (fun p : Record L × Record L => p.2.1) hh
  have ht : (tiles u h).map (fun v => packedTile letter τ v x) =
      (tiles u h).map (fun v => packedTile letter τ v y) := by
    change (hull letter τ u x).1 = (hull letter τ u y).1 at hc
    simp only [hull, dite_eq_left h] at hc
    change (orderedCover L u.hi (2 ^ L)).map _ =
      (orderedCover L u.hi (2 ^ L)).map _ at hg
    exact congrArg₂ List.append hc hg
  apply congrArg (RetainedTable.cast (tiles_tiles u h).tableLength_eq)
  apply foldTables_congr
  intro v hv
  have hv' := (List.map_eq_map_iff.mp ht) v hv
  have he' : tile letter τ v x = tile letter τ v y := by
    simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hv'
  exact congrArg (gapTileTable v) he'

/-- A public optional hull label selects a complete original context table;
absent labels and invalid leaf claims receive no table. -/
noncomputable def tableOutput (letter : S → TMat 4) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :
    Option (Σ u : DyadicNode L, RetainedTable 2 (2 ^ L - u.lo)) :=
  match q with
  | none => none
  | some u => if h : 0 < u.height then some ⟨u, table letter τ u h x⟩ else none

/-- Actual successful discovery returns the table for that same original hull;
minimality supplies the nonleaf proof, rather than assuming a public label valid. -/
theorem tableOutput_discovered {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (u : DyadicNode L)
    (hu : PaidRightContext.discover letter τ x = some u) :
    ∃ h : 0 < u.height,
      tableOutput letter τ (PaidRightContext.discover letter τ x) x =
        some ⟨u, table letter τ u h x⟩ := by
  obtain ⟨_, h, _, _⟩ := (minimalSaturated_iff_children hL x τ u).mp
    (PaidRightContext.discover_sound hL τ x hu).1
  exact ⟨h, by simp [hu, tableOutput, h]⟩

/-- The complete path table's matrix agrees with the separately retained
capped context matrix. Thus the existing positive flag selects this same table. -/
theorem table_matrix {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (u : DyadicNode L) (h : 0 < u.height)
    (hu : PaidRightContext.discover letter τ x = some u) :
    (payload letter τ (PaidRightContext.discover letter τ x) x).bind (fun p => p.2) =
      some (table letter τ u h x).matrix := by
  rw [payload_interval hL τ x hu, (table_valid hL τ x u h hu).1,
    cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)]
  rfl

/-- Rich canonical records retained together with every decoded context path. -/
noncomputable def payloadWithTable (letter : S → TMat 4) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :=
  (payload letter τ q x, tableOutput letter τ q x)

open Classical in
/-- Full context paths add no clean cost to the fixed-label rich payload. -/
theorem supported_payloadWithTable {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : Option (DyadicNode L)) :
    HasSupportedDual read (fun x => payloadWithTable letter τ q (read x)) Set.univ
      (20 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  apply (supported_payload hL read τ q).ofKer
  intro x y
  constructor
  · intro he
    apply Prod.ext he
    cases q with
    | none => rfl
    | some u =>
      change tableOutput letter τ (some u) (read x) =
        tableOutput letter τ (some u) (read y)
      by_cases h : 0 < u.height
      · simp only [tableOutput, dite_eq_left h]
        exact congrArg (fun R => some (Sigma.mk u R))
          (payload_determines_table letter τ u h (read x) (read y) he)
      · simp [tableOutput, h]
  · exact fun he => congrArg Prod.fst he

/-- Actual paid last-hull discovery with its rich records and complete table. -/
noncomputable def contextWithTable (letter : S → TMat 4) (τ : ℝ)
    (x : Fin (2 ^ L) → S) :=
  (PaidRightContext.discover letter τ x,
    payloadWithTable letter τ (PaidRightContext.discover letter τ x) x)

open Classical in
/-- Discovery and every retained original context path cost
`(32 K₄ + 20 K₃) sqrt(N)`, with label-specific factors built on reaching fibers. -/
theorem supported_contextWithTable {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => contextWithTable letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => (32 * widthFourSaturationConstant + 20 * WidthThree.fullDualConstant) *
        Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hf := PaidRightContext.supported_discover hL read τ
  have hh := hf.descriptorCompose
    (g := fun x => payloadWithTable letter τ
      (PaidRightContext.discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 20 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ))
    (fun q => ((supported_payloadWithTable hL
      (fiberRead read (fun x => PaidRightContext.discover letter τ (read x)) q)
        τ q).supportedProfile).ofKer
        (fun z w => by simp only [z.property, w.property]; rfl))
  exact hh.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)

/-- A positive decoded context entry returns its stored positive original
path, including crossings between the hull children and the final tail. -/
theorem table_positive_path {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (u : DyadicNode L) (h : 0 < u.height)
    (hu : PaidRightContext.discover letter τ x = some u)
    (hp : (table letter τ u h x).matrix 0 3 ≠ ⊥) :
    (table letter τ u h x).path 0 3 hp ∈ tpathMono (2 ^ L - u.lo) 0 3 ∧
    (τ : Trop) < tpathWeight letter
      (intervalWord x u.lo (2 ^ L - u.lo)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega))
      ((table letter τ u h x).path 0 3 hp) :=
  (table_valid hL τ x u h hu).positive_path (fun a => (hL a).toIsUtri) hp

/-- Concatenating contiguous public tilings preserves the exact original interval. -/
theorem tiles_append {a b c : ℕ} {us vs : List (DyadicNode L)}
    (hu : Tiles a b us) (hv : Tiles b c vs) : Tiles a c (us ++ vs) := by
  induction us generalizing a with
  | nil => change a = b at hu; simpa [hu] using hv
  | cons u us ih => exact ⟨hu.1, ih hu.2⟩

/-- Public tile list for the final represented block, including its prefix gap. -/
def finalTiles (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) :=
  orderedCover L a u.lo ++ tiles u h

/-- The final represented block covers exactly its original suffix interval. -/
theorem finalTiles_tiles (a : ℕ) (u : DyadicNode L) (h : 0 < u.height)
    (ha : a ≤ u.lo) : Tiles a (2 ^ L) (finalTiles a u h) :=
  tiles_append (orderedCover_tiles a u.lo ha (u.lo_lt_hi.le.trans u.hi_le_length))
    (tiles_tiles u h)

/-- Complete original final-block table from the prefix gap and retained right
context; setting the prefix endpoint to zero includes the single-block case. -/
noncomputable def finalTable (letter : S → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) : RetainedTable 2 (2 ^ L - a) :=
  (foldTables τ (fun v => gapTileTable v (tile letter τ v x)) (finalTiles a u h)).cast
    (finalTiles_tiles a u h ha).tableLength_eq

/-- A hull-free prefix and actual last-hull discovery validate every retained
path of the final represented original block. -/
theorem finalTable_valid {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (τ : ℝ) (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) (hu : PaidRightContext.discover letter τ x = some u)
    (hg : ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L a u.lo) :
    (finalTable letter τ a u h ha x).Valid τ letter
      (intervalWord x a (2 ^ L - a)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  apply (finalTiles_tiles a u h ha).foldTables_valid (fun b => (hL b).toIsUtri) le_rfl
  intro v hv
  have hn : ¬ Saturated letter x τ v := by
    rcases List.mem_append.mp hv with hv | hv
    · exact maximalCover_unsaturated_of_no_minimalSaturated letter x τ _ hg v
        ((mem_orderedCover _ _ v).mp hv)
    · exact tiles_unsaturated hL τ x u h hu v hv
  simpa only [gapTileTable, tile, validatedTile_of_unsaturated letter τ v x hn,
    Option.getD_some] using tileTable_valid hL τ v x hn

/-- Equality of the prefix and context transcripts fixes the full final table. -/
theorem finalTable_determined (letter : S → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x y : Fin (2 ^ L) → S)
    (hg : gap letter τ a u.lo x = gap letter τ a u.lo y)
    (hp : payload letter τ (some u) x = payload letter τ (some u) y) :
    finalTable letter τ a u h ha x = finalTable letter τ a u h ha y := by
  apply congrArg (RetainedTable.cast (finalTiles_tiles a u h ha).tableLength_eq)
  apply foldTables_congr
  intro v hv
  apply congrArg (gapTileTable v)
  have hh := congrArg (fun p : (Record L × Record L) × Option (TMat 4) => p.1)
    (Option.some.inj hp)
  have hc := congrArg (fun p : Record L × Record L => p.1.1) hh
  change (hull letter τ u x).1 = (hull letter τ u y).1 at hc
  simp only [hull, dite_eq_left h, List.cons.injEq] at hc
  rcases List.mem_append.mp hv with hv | hv
  · have he := (List.map_eq_map_iff.mp (congrArg Prod.fst hg)) v hv
    simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  · rcases List.mem_cons.mp hv with he | hv
    · subst v
      simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hc.1
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hc.2.1
    have ht := congrArg (fun p : Record L × Record L => p.2.1) hh
    have he := (List.map_eq_map_iff.mp ht) v hv
    simpa only [packedTile, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he

/-- All paid final-block data, retaining its complete original path table. -/
noncomputable def finalWithTable (letter : S → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) :=
  ((gap letter τ a u.lo x, payload letter τ (some u) x), finalTable letter τ a u h ha x)

open Classical in
/-- A fixed public final-block label pays all prefix and context records at
`36 K₃ sqrt(N)`. This factor can be used on discovery fibers; it does not assert
that discovery itself is free or that the final logical block length is N. -/
theorem supported_finalWithTable {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => finalWithTable letter τ a u h ha (read x)) Set.univ
      (36 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := WidthThree.fullDualConstant_nonneg
  have hg := (supported_gap hL read τ a u.lo
    (u.lo_lt_hi.le.trans u.hi_le_length)).support_mono (Set.subset_univ _)
  have hg' := hg.cost_mono (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (show ((u.lo - a : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) by
      exact_mod_cast (Nat.sub_le u.lo a).trans (u.lo_lt_hi.le.trans u.hi_le_length)))
    (by positivity))
  have hp := hg'.pair (supported_payload hL read τ (some u))
  have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => finalWithTable letter τ a u h ha (read x)) _ _ hp (by
      intro x y
      constructor
      · intro he
        exact Prod.ext he (finalTable_determined letter τ a u h ha (read x) (read y)
          (congrArg Prod.fst he) (congrArg Prod.snd he))
      · exact fun he => congrArg Prod.fst he)
  apply hh.cost_mono
  ring_nf
  exact le_rfl

/-- The final block's positive top returns a retained original positive path.
For `a = 0` this is the entire padded original word in the single-hull case. -/
theorem finalTable_positive_path {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (τ : ℝ) (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo)
    (x : Fin (2 ^ L) → S) (hu : PaidRightContext.discover letter τ x = some u)
    (hg : ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L a u.lo)
    (hp : (finalTable letter τ a u h ha x).matrix 0 3 ≠ ⊥) :
    (finalTable letter τ a u h ha x).path 0 3 hp ∈ tpathMono (2 ^ L - a) 0 3 ∧
    (τ : Trop) < tpathWeight letter
      (intervalWord x a (2 ^ L - a)
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega))
      ((finalTable letter τ a u h ha x).path 0 3 hp) :=
  (finalTable_valid hL τ a u h ha x hu hg).positive_path (fun b => (hL b).toIsUtri) hp

/-- If the discovered hull is the only minimal saturated hull, the prefix
is hull-free and the decoded single-block table is valid on the entire input. -/
theorem singleBlock_valid {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hu : PaidRightContext.discover letter τ x = some u)
    (hs : ∀ v, MinimalSaturated letter x τ v → v = u) :
    (finalTable letter τ 0 u h (Nat.zero_le _) x).Valid τ letter
      (intervalWord x 0 (2 ^ L - 0) (by simp)) := by
  apply finalTable_valid hL τ 0 u h (Nat.zero_le _) x hu
  rintro ⟨v, hv, hvp⟩
  have he := hs v hv
  subst v
  obtain ⟨i, hi⟩ := u.positions_nonempty
  have hl := (mem_positions_iff.mp hi).1
  have hr := (mem_window.mp (hvp hi)).2
  omega

/-- Total full-word candidate assembled from a discovered hull and its paid
prefix. No table is returned for absent labels or invalid leaf claims. -/
noncomputable def singleOutput (letter : S → TMat 4) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :
    Option ((Record L × Option ((Record L × Record L) × Option (TMat 4))) ×
      RetainedTable 2 (2 ^ L - 0)) :=
  match q with
  | none => none
  | some u => if h : 0 < u.height then
      some (finalWithTable letter τ 0 u h (Nat.zero_le _) x) else none

open Classical in
/-- Fixed-label whole-word candidates pay their prefix and context at root
cost, without assuming the prefix hull-free for the total cost construction. -/
theorem supported_singleOutput {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : Option (DyadicNode L)) :
    HasSupportedDual read (fun x => singleOutput letter τ q (read x)) Set.univ
      (36 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := WidthThree.fullDualConstant_nonneg
  cases q with
  | none =>
    exact (HasSupportedProfile.const read _ (fun x y => rfl) (fun _ => Set.univ)).mono
      (fun _ => by positivity) (fun _ => Set.Subset.refl _)
  | some u =>
    by_cases h : 0 < u.height
    · apply (supported_finalWithTable hL read τ 0 u h (Nat.zero_le _)).ofKer
      intro x y
      simp only [singleOutput, dite_eq_left h, Option.some.injEq]
    · exact (HasSupportedProfile.const read _ (fun x y => by simp [singleOutput, h])
        (fun _ => Set.univ)).mono (fun _ => by positivity) (fun _ => Set.Subset.refl _)

/-- The actual discovered label and its full-word candidate records and table. -/
noncomputable def singleContext (letter : S → TMat 4) (τ : ℝ)
    (x : Fin (2 ^ L) → S) :=
  (PaidRightContext.discover letter τ x,
    singleOutput letter τ (PaidRightContext.discover letter τ x) x)

open Classical in
/-- Actual discovery and the complete single-block candidate cost
`(32 K₄ + 36 K₃) sqrt(N)`, with no free discovered-label assumption. -/
theorem supported_singleContext {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => singleContext letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => (32 * widthFourSaturationConstant + 36 * WidthThree.fullDualConstant) *
        Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hf := PaidRightContext.supported_discover hL read τ
  have hh := hf.descriptorCompose
    (g := fun x => singleOutput letter τ
      (PaidRightContext.discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 36 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ))
    (fun q => ((supported_singleOutput hL
      (fiberRead read (fun x => PaidRightContext.discover letter τ (read x)) q)
        τ q).supportedProfile).ofKer
        (fun z w => by simp only [z.property, w.property]; rfl))
  exact hh.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)

/-- A uniquely discovered intrinsic hull gives a returned full-word table
whose every stored finite-entry path is valid on the entire original input. -/
theorem singleContext_valid {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hu : PaidRightContext.discover letter τ x = some u)
    (hs : ∀ v, MinimalSaturated letter x τ v → v = u) :
    ∃ h : 0 < u.height,
      (singleContext letter τ x).2 =
        some (finalWithTable letter τ 0 u h (Nat.zero_le _) x) ∧
      (finalTable letter τ 0 u h (Nat.zero_le _) x).Valid τ letter
        (intervalWord x 0 (2 ^ L - 0) (by simp)) := by
  obtain ⟨_, h, _, _⟩ := (minimalSaturated_iff_children hL x τ u).mp
    (PaidRightContext.discover_sound hL τ x hu).1
  exact ⟨h, by simp [singleContext, singleOutput, hu, h], singleBlock_valid hL τ u h x hu hs⟩

end MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context
