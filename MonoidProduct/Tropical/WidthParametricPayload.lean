import MonoidProduct.Tropical.OrderedGapCover
import MonoidProduct.Tropical.WidthFourCanonicalFull

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Width-parametric paid smaller-output payloads

Two actual smaller-width outputs are retained with total tile validation.
Ordered gaps keep each record, its original node label, and the capped interval
matrix. The smaller-width interface assumes only a paid output and matrix
readout; generic records need not contain canonical paths. Concrete canonical
three- and four-state instances are supplied separately. No current-width
solver or recurrence is assumed.
-/

namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload

open QuantumQueryComplexity DyadicNode

variable {S X : Type} [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] {L : ℕ}

/-- A smaller-width output specification. Only its actual clean factor and
matrix readout are assumed; no current-width recursion or path theorem is a premise.
Canonical records may be used as the output without discarding their witnesses. -/
structure SmallerOutput (S : Type) [Fintype S] [DecidableEq S] (k : ℕ) where
  Record : ℕ → Type
  record : {m : ℕ} → (S → TMat (k + 3)) → (Fin m → S) → Record m
  coefficient : ℝ
  nonneg : 0 ≤ coefficient
  factor : ∀ {m} {letter : S → TMat (k + 3)}, (∀ a, IsPure (letter a)) →
    letI : DecidableEq (Record m) := Classical.decEq _;
    HasDual (record (m := m) letter) (coefficient * Real.sqrt m)
  determines : ∀ {m} {letter : S → TMat (k + 3)} (x y : Fin m → S),
    record letter x = record letter y → linProd letter m x = linProd letter m y

variable {k : ℕ} (H : SmallerOutput S k)

/-- A node's two actual smaller-width outputs, sampled at its original addresses. -/
noncomputable def shorter (letter : S → TMat (k + 4)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : H.Record (2 ^ u.height) × H.Record (2 ^ u.height) :=
  (H.record (fun a => leadingPrincipal (letter a))
      (fun i => x (u.localAddress i)),
    H.record (fun a => trailingPrincipal (letter a))
      (fun i => x (u.localAddress i)))

/-- The paid node record retains both smaller outputs even when
validation rejects the tile as saturated. -/
noncomputable def tile (letter : S → TMat (k + 4)) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) := (shorter H letter u x, validatedTile letter τ u x)

/-- Two smaller outputs determine total tile validation. -/
theorem shorter_determines_tile {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (x y : Fin (2 ^ L) → S) (h : shorter H letter u x = shorter H letter u y) :
    tile H letter τ u x = tile H letter τ u y := by
  apply Prod.ext h
  apply validatedTile_eq_of_previous hL
  · rw [u.product_eq_linProd_localAddress, u.product_eq_linProd_localAddress]
    exact H.determines _ _ (congrArg Prod.fst h)
  · rw [u.product_eq_linProd_localAddress, u.product_eq_linProd_localAddress]
    exact H.determines _ _ (congrArg Prod.snd h)

open Classical in
/-- Retaining smaller outputs and total validation costs exactly
the sum of the two constructed shorter duals, without a postprocessing mask. -/
theorem supported_tile {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tile H letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  classical
  have hl := supported_nodeWord u read
    (H.factor (fun a => (hL a).leadingPrincipal))
  have hr := supported_nodeWord u read
    (H.factor (fun a => (hL a).trailingPrincipal))
  have hp := hl.pair hr
  have ht := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => tile H letter τ u (read x)) _ _ hp (by
    intro x y
    constructor
    · exact shorter_determines_tile H hL τ u (read x) (read y)
    · exact fun h => congrArg Prod.fst h)
  convert ht using 1
  push_cast
  ring

/-- Packing the original node label keeps the dependent local record length
explicit when records from differently sized tiles share one ordered list. -/
abbrev PackedTile (L : ℕ) := Σ u : DyadicNode L,
  (H.Record (2 ^ u.height) × H.Record (2 ^ u.height)) × Option (TMat (k + 4))

/-- A packed record identifies both the exact original tile and its paid data. -/
noncomputable def packedTile (letter : S → TMat (k + 4)) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : PackedTile H L := ⟨u, tile H letter τ u x⟩

open Classical in
/-- The original node label is public, so packing it incurs no clean load. -/
theorem supported_packedTile {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => packedTile H letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  classical
  apply (supported_tile H hL read τ u).ofKer
  intro x y
  simp [packedTile]

/-- Ordered retained tile transcript and the total capped gap answer. Rejected
tiles remain explicit; their records are never substituted by negative matrices. -/
noncomputable def gap (letter : S → TMat (k + 4)) (τ : ℝ) (a b : ℕ)
    (x : Fin (2 ^ L) → S) :=
  ((orderedCover L a b).map (fun u => packedTile H letter τ u x),
    validatedGap letter τ a b x)

/-- Every total gap matrix is a readout of the retained ordered records. -/
theorem gap_matrix_readout (letter : S → TMat (k + 4)) (τ : ℝ) (a b : ℕ)
    (x : Fin (2 ^ L) → S) :
    (gap H letter τ a b x).2 =
      foldTiles τ ((gap H letter τ a b x).1.map (fun p => p.2.2)) := by
  simp [gap, validatedGap, packedTile, tile, List.map_map, Function.comp_def]

open Classical in
/-- The entire smaller-output transcript and actual capped gap answer cost
`16 coefficient sqrt(b-a)`, on precisely the original gap window. Only
smaller-width factors are used, and no per-tile output mask is paid. -/
theorem supported_gap {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a b : ℕ) (hb : b ≤ 2 ^ L) :
    HasSupportedDual read (fun x => gap H letter τ a b (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * H.coefficient * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  let cost : DyadicNode L → ℝ := fun u =>
    2 * H.coefficient * Real.sqrt (u.positions.card : ℝ)
  have ht : ∀ u ∈ orderedCover L a b, HasSupportedDual read
      (fun x => packedTile H letter τ u (read x)) (window L a b : Set (Fin (2 ^ L)))
      (cost u) := by
    intro u hu
    have hsub := (mem_maximalCover.mp ((mem_orderedCover a b u).mp hu)).1
    simpa only [cost, card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_packedTile H hL read τ u).support_mono hsub
  have hp := supported_list (fun u x => packedTile H letter τ u (read x)) cost
    (window L a b : Set (Fin (2 ^ L))) (orderedCover L a b) ht
  have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqList _ _ _ (fun x => gap H letter τ a b (read x)) _ _ hp (by
      intro x y
      constructor
      · intro h
        apply Prod.ext h
        rw [gap_matrix_readout, gap_matrix_readout]
        exact congrArg (fun ps : List (PackedTile H L) => foldTiles τ (ps.map (fun p => p.2.2))) h
      · exact fun h => congrArg Prod.fst h)
  apply hh.cost_mono
  have hs : ((orderedCover L a b).map cost).sum =
      ∑ u ∈ maximalCover (window L a b), cost u := by
    rw [← orderedCover_toFinset L a b, List.sum_toFinset _ (orderedCover_nodup L a b)]
  rw [hs]
  simp only [cost, ← Finset.mul_sum]
  have hbound := mul_le_mul_of_nonneg_left
    (maximalCover_sum_sqrt_length_le (L := L) a b hb)
    (show 0 ≤ 2 * H.coefficient by
      exact mul_nonneg (by norm_num) H.nonneg)
  nlinarith

/-- On a genuine hull-free gap, the matrix accompanying the paid smaller
outputs is exactly the capped original interval product. -/
theorem gap_exact {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b) :
    (gap H letter τ a b x).2 =
      some (CappedProduct.cap τ (intervalProduct letter x a b hab hb)) :=
  validatedGap_eq_cap hL τ a b hab hb x hgap

/-- A public nonleaf hull retains both children's paid shorter records and
combines their validated capped matrices. Parent saturation is a separate check. -/
noncomputable def hull (letter : S → TMat (k + 4)) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S) :=
  ((tile H letter τ (u.left h) x, tile H letter τ (u.right h) x),
    joinTiles τ (validatedTile letter τ (u.left h) x)
      (validatedTile letter τ (u.right h) x))

open Classical in
/-- The two retained child outputs pay for the full retained hull payload.
Both vector families vanish outside the original hull, at clean cost
`4 coefficient sqrt(length)`. No current-width matrix oracle is used. -/
theorem supported_hull {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) :
    HasSupportedDual read (fun x => hull H letter τ u h (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  classical
  have hl := (supported_tile H hL read τ (u.left h)).support_mono (u.left_below h).2
  have hr := (supported_tile H hL read τ (u.right h)).support_mono (u.right_below h).2
  have hp := hl.pair hr
  have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => hull H letter τ u h (read x)) _ _ hp (by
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
  change 2 * H.coefficient * Real.sqrt (2 ^ (u.height - 1)) +
    2 * H.coefficient * Real.sqrt (2 ^ (u.height - 1)) ≤ _
  have hc := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * H.coefficient from
      mul_nonneg (by norm_num) H.nonneg)
  linarith

/-- A genuinely minimal saturated hull's retained retained child payload
contains exactly the capped actual full hull product. -/
theorem hull_exact {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hu : MinimalSaturated letter x τ u) :
    (hull H letter τ u h x).2 = some (CappedProduct.cap τ (u.product letter x)) := by
  obtain ⟨_, _, hl, hr⟩ := (minimalSaturated_iff_children hL x τ u).mp hu
  exact (joinTiles_validated_eq hL τ _ _ x hl hr).trans
    (congrArg (fun M => some (CappedProduct.cap τ M)) (product_split letter x u h).symm)

open Classical in
/-- Projecting away the retained shorter records is not free: the total
validated tile alone is charged one norm-two mask, hence `4 C sqrt(length)`. -/
theorem supported_validatedTile {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validatedTile letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  have h := (supported_tile H hL read τ u).output
    (fun x => validatedTile letter τ u (read x))
    (fun _ _ he => congrArg Prod.snd he)
  convert h using 1; ring

/-- A claimed tile is checked against the actual paid transcript, including
all shorter records and the rejection flag. No claimed data is trusted. -/
noncomputable def checkedTile (letter : S → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode L)
    (claim : (H.Record (2 ^ u.height) × H.Record (2 ^ u.height)) ×
      Option (TMat (k + 4))) (x : Fin (2 ^ L) → S) := by
  classical
  exact (tile H letter τ u x, decide (tile H letter τ u x = claim))

open Classical in
/-- Keeping the actual tile beside its claim-comparison bit has exactly the
same equality kernel. Validation adds no mask when the transcript is retained. -/
theorem supported_checkedTile {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L)
    (claim : (H.Record (2 ^ u.height) × H.Record (2 ^ u.height)) ×
      Option (TMat (k + 4))) :
    HasSupportedDual read (fun x => checkedTile H letter τ u claim (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * H.coefficient * Real.sqrt (2 ^ u.height)) := by
  apply (supported_tile H hL read τ u).ofKer
  intro x y
  simp only [checkedTile, Prod.mk.injEq]
  exact ⟨fun h => ⟨h, by rw [h]⟩, fun h => h.1⟩

/-- Constructed canonical three-state outputs instantiate the smaller-width
hypothesis for four-state payloads, retaining earliest addresses and raw weights. -/
noncomputable def canonicalThree : SmallerOutput S 0 where
  Record m := TMat 3 × ((MaxRecord m × MaxRecord m) × WithBot WidthThree.PairScore)
  record := WidthThree.canonicalWidthThree
  coefficient := WidthThree.fullDualConstant
  nonneg := WidthThree.fullDualConstant_nonneg
  factor := by
    classical
    intro m letter h
    convert WidthThree.hasDual_canonicalWidthThree h m using 1
  determines := fun _ _ h => congrArg Prod.fst h

/-- Constructed full canonical four-state outputs instantiate the hypothesis
for five-state payloads. This uses the paid canonical coefficient, not the
smaller value-only coefficient, and assumes no five-state solver. -/
noncomputable def canonicalFour : SmallerOutput S 1 where
  Record m := _
  record := fun letter x => WidthFourCanonical.canonicalWidthFour letter x
  coefficient := WidthFourCanonical.canonicalDualConstant
  nonneg := WidthFourCanonical.canonicalDualConstant_nonneg
  factor := by
    classical
    intro m letter h
    convert WidthFourCanonical.hasDual_canonicalWidthFour h m using 1
  determines := fun _ _ h => congrArg Prod.fst h

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
