import MonoidProduct.Tropical.OrderedGapCover

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Paid canonical shorter records for original four-state gap tiles

The actual two canonical three-state products are retained with total tile
validation. An ordered gap retains every such record, its original node label,
and the capped interval matrix. All records are paid from full original input
queries; no matrix-only oracle or free shorter witness is assumed. This supplies
canonical shorter witnesses, not yet a canonical four-state positive path.
-/

namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical

open QuantumQueryComplexity DyadicNode

variable {S X : Type} [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] {L : ℕ}

/-- The complete canonical three-state output type at a fixed word length. -/
abbrev ShortRecord (m : ℕ) :=
  TMat 3 × ((MaxRecord m × MaxRecord m) × WithBot WidthThree.PairScore)

/-- A node's two actual canonical previous-width products, with raw weights
and earliest local transition addresses, mapped to original addresses by the node. -/
noncomputable def shorter (letter : S → TMat 4) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height) :=
  (WidthThree.canonicalWidthThree (fun a => leadingPrincipal (letter a))
      (fun i => x (u.localAddress i)),
    WidthThree.canonicalWidthThree (fun a => trailingPrincipal (letter a))
      (fun i => x (u.localAddress i)))

/-- The paid node record retains both canonical shorter witnesses even when
validation rejects the tile as saturated. -/
noncomputable def tile (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) := (shorter letter u x, validatedTile letter τ u x)

/-- Two canonical shorter outputs determine total tile validation. -/
theorem shorter_determines_tile {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (x y : Fin (2 ^ L) → S) (h : shorter letter u x = shorter letter u y) :
    tile letter τ u x = tile letter τ u y := by
  apply Prod.ext h
  apply validatedTile_eq_of_previous hL
  · simpa only [u.product_eq_linProd_localAddress, shorter,
      WidthThree.canonicalWidthThree] using congrArg Prod.fst (congrArg Prod.fst h)
  · simpa only [u.product_eq_linProd_localAddress, shorter,
      WidthThree.canonicalWidthThree] using congrArg Prod.fst (congrArg Prod.snd h)

open Classical in
/-- Retaining canonical shorter witnesses and total validation costs exactly
the sum of the two constructed shorter duals, without a postprocessing mask. -/
theorem supported_tile {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tile letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  have hl := supported_nodeWord u read
    (WidthThree.hasDual_canonicalWidthThree (fun a => (hL a).leadingPrincipal)
      (2 ^ u.height))
  have hr := supported_nodeWord u read
    (WidthThree.hasDual_canonicalWidthThree (fun a => (hL a).trailingPrincipal)
      (2 ^ u.height))
  have hp := hl.pair hr
  have ht := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => tile letter τ u (read x)) _ _ hp (by
    intro x y
    constructor
    · exact shorter_determines_tile hL τ u (read x) (read y)
    · exact fun h => congrArg Prod.fst h)
  convert ht using 1
  push_cast
  ring

/-- Packing the original node label keeps the dependent local record length
explicit when records from differently sized tiles share one ordered list. -/
abbrev PackedTile (L : ℕ) := Σ u : DyadicNode L,
  (ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) × Option (TMat 4)

/-- A packed record identifies both the exact original tile and its paid data. -/
noncomputable def packedTile (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : PackedTile L := ⟨u, tile letter τ u x⟩

open Classical in
/-- The original node label is public, so packing it incurs no clean load. -/
theorem supported_packedTile {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => packedTile letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  apply (supported_tile hL read τ u).ofKer
  intro x y
  simp [packedTile]

/-- Ordered canonical tile transcript and the total capped gap answer. Rejected
tiles remain explicit; their records are never substituted by negative matrices. -/
noncomputable def gap (letter : S → TMat 4) (τ : ℝ) (a b : ℕ)
    (x : Fin (2 ^ L) → S) :=
  ((orderedCover L a b).map (fun u => packedTile letter τ u x),
    validatedGap letter τ a b x)

/-- Every total gap matrix is a readout of the retained ordered records. -/
theorem gap_matrix_readout (letter : S → TMat 4) (τ : ℝ) (a b : ℕ)
    (x : Fin (2 ^ L) → S) :
    (gap letter τ a b x).2 =
      foldTiles τ ((gap letter τ a b x).1.map (fun p => p.2.2)) := by
  simp [gap, validatedGap, packedTile, tile, List.map_map, Function.comp_def]

open Classical in
/-- The entire canonical shorter transcript and actual capped gap answer cost
`16 fullDualConstant sqrt(b-a)`, on precisely the original gap window. Only
canonical three-state factors are used, and no per-tile output mask is paid. -/
theorem supported_gap {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a b : ℕ) (hb : b ≤ 2 ^ L) :
    HasSupportedDual read (fun x => gap letter τ a b (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * WidthThree.fullDualConstant * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  let cost : DyadicNode L → ℝ := fun u =>
    2 * WidthThree.fullDualConstant * Real.sqrt (u.positions.card : ℝ)
  have ht : ∀ u ∈ orderedCover L a b, HasSupportedDual read
      (fun x => packedTile letter τ u (read x)) (window L a b : Set (Fin (2 ^ L)))
      (cost u) := by
    intro u hu
    have hsub := (mem_maximalCover.mp ((mem_orderedCover a b u).mp hu)).1
    simpa only [cost, card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_packedTile hL read τ u).support_mono hsub
  have hp := supported_list (fun u x => packedTile letter τ u (read x)) cost
    (window L a b : Set (Fin (2 ^ L))) (orderedCover L a b) ht
  have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqList _ _ _ (fun x => gap letter τ a b (read x)) _ _ hp (by
      intro x y
      constructor
      · intro h
        apply Prod.ext h
        rw [gap_matrix_readout, gap_matrix_readout]
        exact congrArg (fun ps : List (PackedTile L) => foldTiles τ (ps.map (fun p => p.2.2))) h
      · exact fun h => congrArg Prod.fst h)
  apply hh.cost_mono
  have hs : ((orderedCover L a b).map cost).sum =
      ∑ u ∈ maximalCover (window L a b), cost u := by
    rw [← orderedCover_toFinset L a b, List.sum_toFinset _ (orderedCover_nodup L a b)]
  rw [hs]
  simp only [cost, ← Finset.mul_sum]
  have hbound := mul_le_mul_of_nonneg_left
    (maximalCover_sum_sqrt_length_le (L := L) a b hb)
    (show 0 ≤ 2 * WidthThree.fullDualConstant by
      exact mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)
  nlinarith

/-- On a genuine hull-free gap, the matrix accompanying the paid canonical
shorter records is exactly the capped original interval product. -/
theorem gap_exact {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b) :
    (gap letter τ a b x).2 =
      some (CappedProduct.cap τ (intervalProduct letter x a b hab hb)) :=
  validatedGap_eq_cap hL τ a b hab hb x hgap

/-- A public nonleaf hull retains both children's paid shorter records and
combines their validated capped matrices. Parent saturation is a separate check. -/
noncomputable def hull (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S) :=
  ((tile letter τ (u.left h) x, tile letter τ (u.right h) x),
    joinTiles τ (validatedTile letter τ (u.left h) x)
      (validatedTile letter τ (u.right h) x))

open Classical in
/-- The two canonical child outputs pay for the full retained hull payload.
Both vector families vanish outside the original hull, at clean cost
`4 fullDualConstant sqrt(length)`. No current-width matrix oracle is used. -/
theorem supported_hull {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) :
    HasSupportedDual read (fun x => hull letter τ u h (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  have hl := (supported_tile hL read τ (u.left h)).support_mono (u.left_below h).2
  have hr := (supported_tile hL read τ (u.right h)).support_mono (u.right_below h).2
  have hp := hl.pair hr
  have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => hull letter τ u h (read x)) _ _ hp (by
      intro x y
      constructor
      · intro he
        apply Prod.ext he
        exact congrArg (fun p => joinTiles τ p.1.2 p.2.2) he
      · exact fun he => congrArg Prod.fst he)
  apply hh.cost_mono
  have hs : Real.sqrt (2 ^ (u.height - 1)) ≤ Real.sqrt (2 ^ u.height) := by
    apply Real.sqrt_le_sqrt
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  change 2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ (u.height - 1)) +
    2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ (u.height - 1)) ≤ _
  have hc := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * WidthThree.fullDualConstant from
      mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)
  linarith

/-- A genuinely minimal saturated hull's retained canonical child payload
contains exactly the capped actual full hull product. -/
theorem hull_exact {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hu : MinimalSaturated letter x τ u) :
    (hull letter τ u h x).2 = some (CappedProduct.cap τ (u.product letter x)) := by
  obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hu
  exact (joinTiles_validated_eq hL τ _ _ x hl hr).trans
    (congrArg (fun M => some (CappedProduct.cap τ M)) (product_split letter x u h).symm)

/-- A finite paid leading two-transition record certifies its exact raw
four-state letter weights at strictly increasing original physical addresses. -/
theorem leading_pair_authentic (letter : S → TMat 4) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (i j : Fin (2 ^ u.height)) (v w : ℝ)
    (hr : (shorter letter u x).1.2.2 =
      (WidthThree.pairScore i j v w : WithBot WidthThree.PairScore)) :
    u.localAddress i < u.localAddress j ∧
      letter (x (u.localAddress i)) 0 1 = (v : Trop) ∧
      letter (x (u.localAddress j)) 1 2 = (w : Trop) := by
  have hh := (WidthThree.canonicalPairRecord_eq_iff
    (fun i => leadingPrincipal (letter (x (u.localAddress i))) 0 1)
    (fun j => leadingPrincipal (letter (x (u.localAddress j))) 1 2) i j v w).mp hr
  exact ⟨u.localAddress_strictMono hh.1, hh.2.1, hh.2.2.1⟩

/-- A finite paid trailing two-transition record certifies its exact raw
four-state letter weights at strictly increasing original physical addresses. -/
theorem trailing_pair_authentic (letter : S → TMat 4) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (i j : Fin (2 ^ u.height)) (v w : ℝ)
    (hr : (shorter letter u x).2.2.2 =
      (WidthThree.pairScore i j v w : WithBot WidthThree.PairScore)) :
    u.localAddress i < u.localAddress j ∧
      letter (x (u.localAddress i)) 1 2 = (v : Trop) ∧
      letter (x (u.localAddress j)) 2 3 = (w : Trop) := by
  have hh := (WidthThree.canonicalPairRecord_eq_iff
    (fun i => trailingPrincipal (letter (x (u.localAddress i))) 0 1)
    (fun j => trailingPrincipal (letter (x (u.localAddress j))) 1 2) i j v w).mp hr
  exact ⟨u.localAddress_strictMono hh.1, hh.2.1, hh.2.2.1⟩

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
