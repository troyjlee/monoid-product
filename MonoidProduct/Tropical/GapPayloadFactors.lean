import MonoidProduct.Tropical.SaturationFactorsWidthFour
import MonoidProduct.Tropical.CappedProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Validated original-node gap payloads

A total tile answer rejects saturated tiles with `none`. On every accepted tile
it returns the actual capped matrix, not a negative decision for the whole gap.
Two previous-width products determine this answer. The factors use one final
norm-two mask and retain the exact original full-record support. Pure four-state
letters have unconditional factors via the canonical three-state construction.
This is the tile step of the hull/gap paragraph of `constant.tex`, not yet the
ordered public-cover transcript or the full width induction.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity
open scoped BigOperators

variable {I S X A B : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A] [DecidableEq B]

/-- A determined finite-range output uses one norm-two disagreement mask,
even when its ambient output type is infinite. Both physical supports remain
unchanged and both loads at most double. -/
theorem HasSupportedDual.output {read : X → I → S} {f : X → A}
    {support : Set I} {C : ℝ} (hf : HasSupportedDual read f support C)
    (g : X → B) (hdet : ∀ x y, f x = f y → g x = g y) :
    HasSupportedDual read g support (2 * C) := by
  classical
  let R := Set.range g
  let : Fintype R := Fintype.ofFinite _
  let g₀ : X → R := fun x => ⟨g x, x, rfl⟩
  have hd : ∀ x y, f x = f y → g₀ x = g₀ y :=
    fun x y h => Subtype.ext (hdet x y h)
  obtain ⟨K, hK, Q, hQ, hQs⟩ := hf
  let P := ExactHistory.maskOutput Q g₀ hd
  refine ⟨K × Option R, inferInstance,
    P.ofKer (fun x y => Subtype.ext_iff), ⟨?_, ?_⟩, ?_⟩
  · intro x
    change (∑ i, ∑ p, P.u x i p * P.u x i p) ≤ _
    rw [ExactHistory.maskOutput_sum_u_sq]
    exact mul_le_mul_of_nonneg_left (hQ.1 x) (by norm_num)
  · intro x
    change (∑ i, ∑ p, P.v x i p * P.v x i p) ≤ _
    rw [ExactHistory.maskOutput_sum_v_sq]
    exact mul_le_mul_of_nonneg_left (hQ.2 x) (by norm_num)
  · intro x i p hi
    obtain ⟨hu, hv⟩ := hQs x i p.1 hi
    change P.u x i p = 0 ∧ P.v x i p = 0
    simp [P, ExactHistory.maskOutput, hu, hv]

variable {k L : ℕ}

/-- Two principal restrictions determine the capped unitriangular matrix when
both full entries are below threshold. No full top value is supplied as data. -/
theorem cap_eq_of_principals {M N : TMat (k + 4)} {τ : ℝ}
    (hMU : IsUtri M) (hNU : IsUtri N)
    (hl : leadingPrincipal M = leadingPrincipal N)
    (hr : trailingPrincipal M = trailingPrincipal N)
    (hM : M 0 (Fin.last (k + 3)) ≤ (τ : Trop))
    (hN : N 0 (Fin.last (k + 3)) ≤ (τ : Trop)) :
    CappedProduct.cap τ M = CappedProduct.cap τ N := by
  funext i j
  refine Fin.cases ?_ (fun s => ?_) i
  · refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [CappedProduct.cap_top_of_le hM, CappedProduct.cap_top_of_le hN]
    · rw [CappedProduct.cap_proper, CappedProduct.cap_proper]
      · exact congrFun (congrFun hl 0) t
      all_goals simp
  · refine Fin.cases ?_ (fun t => ?_) j
    · rw [CappedProduct.cap_proper, CappedProduct.cap_proper]
      · rw [hMU.below _ _ (Fin.succ_pos s), hNU.below _ _ (Fin.succ_pos s)]
      all_goals simp
    · rw [CappedProduct.cap_proper, CappedProduct.cap_proper]
      · exact congrFun (congrFun hr s) t
      all_goals simp

/-- A total gap-tile result: saturation is rejected explicitly; an accepted
node carries its actual capped product matrix. -/
noncomputable def validatedTile (letter : S → TMat (k + 4))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Option (TMat (k + 4)) :=
  if saturationBit τ (u.product letter x) then none
  else some (CappedProduct.cap τ (u.product letter x))

/-- A tile is rejected exactly when it is saturated. -/
@[simp] theorem validatedTile_eq_none (letter : S → TMat (k + 4))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    validatedTile letter τ u x = none ↔ DyadicNode.Saturated letter x τ u := by
  simp [validatedTile, widestSwitch, DyadicNode.Saturated]

/-- Every unsaturated tile returns its actual capped matrix. This does not
assert that a product of several accepted tiles is negative. -/
theorem validatedTile_of_unsaturated (letter : S → TMat (k + 4))
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hu : ¬ DyadicNode.Saturated letter x τ u) :
    validatedTile letter τ u x = some (CappedProduct.cap τ (u.product letter x)) := by
  simpa [validatedTile, widestSwitch, DyadicNode.Saturated] using hu

/-- Equal previous-width node products determine the total validated tile,
including its rejection flag and every accepted proper matrix entry. -/
theorem validatedTile_eq_of_previous {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u : DyadicNode L)
    (x y : Fin (2 ^ L) → S)
    (hl : u.product (fun a => leadingPrincipal (letter a)) x =
      u.product (fun a => leadingPrincipal (letter a)) y)
    (hr : u.product (fun a => trailingPrincipal (letter a)) x =
      u.product (fun a => trailingPrincipal (letter a)) y) :
    validatedTile letter τ u x = validatedTile letter τ u y := by
  have hbit : saturationBit τ (u.product letter x) =
      saturationBit τ (u.product letter y) := by
    simp only [saturationBit, widestSwitch_product (fun a => (hL a).toIsUtri), hl, hr]
  unfold validatedTile
  rw [hbit]
  split
  · rfl
  · next hy =>
      congr 1
      apply cap_eq_of_principals
      · exact isUtri_nodeProd (fun a => (hL a).toIsUtri) _ _ x
      · exact isUtri_nodeProd (fun a => (hL a).toIsUtri) _ _ y
      · simpa only [DyadicNode.product,
          leadingPrincipal_nodeProd (fun a => (hL a).toIsUtri)] using hl
      · simpa only [DyadicNode.product,
          trailingPrincipal_nodeProd (fun a => (hL a).toIsUtri)] using hr
      · apply DyadicNode.unsaturated_top_le hL x τ u
        intro hx
        exact hy (hbit ▸ (saturationBit_product_eq_true letter x τ u).mpr hx)
      · apply DyadicNode.unsaturated_top_le hL y τ u
        exact fun hs => hy ((saturationBit_product_eq_true letter y τ u).mpr hs)

/-- Two genuine previous-width full node factors give total validated matrix
payloads at cost `2(C+D)` on the same promise domain and original addresses. -/
theorem supported_validatedTile {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) {C D : ℝ}
    (hl : HasSupportedDual read
      (fun x => u.product (fun a => leadingPrincipal (letter a)) (read x))
      (u.positions : Set (Fin (2 ^ L))) C)
    (hr : HasSupportedDual read
      (fun x => u.product (fun a => trailingPrincipal (letter a)) (read x))
      (u.positions : Set (Fin (2 ^ L))) D) :
    HasSupportedDual read (fun x => validatedTile letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L))) (2 * (C + D)) := by
  classical
  apply (hl.pair hr).output
  intro x y h
  exact validatedTile_eq_of_previous hL τ u (read x) (read y)
    (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Unconditional total four-state tile factors. Canonical three-state
records are retained until the final matrix/rejection mask, giving coefficient
`4 * WidthThree.fullDualConstant`, with no smaller-width oracle premise. -/
theorem supported_widthFour_validatedTile {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validatedTile letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (widthFourSaturationConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  have hl := supported_nodeWord u read
    (WidthThree.hasDual_canonicalWidthThree (fun a => (hL a).leadingPrincipal)
      (2 ^ u.height))
  have hr := supported_nodeWord u read
    (WidthThree.hasDual_canonicalWidthThree (fun a => (hL a).trailingPrincipal)
      (2 ^ u.height))
  have hout := @HasSupportedDual.output _ S X _ _ _ _ _ _ _ _
    (instDecidableEqProd) _ _ _ _ _ (hl.pair hr)
    (fun x => validatedTile letter τ u (read x)) (by
      intro x y h
      apply validatedTile_eq_of_previous hL
      · simpa only [u.product_eq_linProd_localAddress, WidthThree.canonicalWidthThree] using
          congrArg Prod.fst (congrArg Prod.fst h)
      · simpa only [u.product_eq_linProd_localAddress, WidthThree.canonicalWidthThree] using
          congrArg Prod.fst (congrArg Prod.snd h))
  convert hout using 1
  unfold widthFourSaturationConstant
  push_cast
  ring

/-- The payload accepted from a hull-free original tile is exactly its capped
matrix. The no-hull condition refers to the fixed original tree. -/
theorem validatedTile_of_hullFree {letter : S → TMat (k + 4)}
    (τ : ℝ) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hfree : ¬ ∃ v, v.Below u ∧ DyadicNode.MinimalSaturated letter x τ v) :
    validatedTile letter τ u x = some (CappedProduct.cap τ (u.product letter x)) := by
  apply validatedTile_of_unsaturated
  exact fun hs => hfree (DyadicNode.exists_minimalSaturated_below hs)

/-- Enlarging a declared support does not change any vectors or clean loads. -/
theorem HasSupportedDual.support_mono {read : X → I → S} {f : X → A}
    {U V : Set I} {C : ℝ} (hf : HasSupportedDual read f U C) (hUV : U ⊆ V) :
    HasSupportedDual read f V C := by
  obtain ⟨K, hK, Q, hc, hs⟩ := hf
  exact ⟨K, hK, Q, hc, fun x i p hi => hs x i p (fun h => hi (hUV h))⟩

/-- Multiply two accepted capped tile matrices in order; a rejected tile
propagates as rejection and is never interpreted as a negative matrix. -/
noncomputable def joinTiles (τ : ℝ) (a b : Option (TMat (k + 4))) :
    Option (TMat (k + 4)) := do
  let M ← a
  let N ← b
  return CappedProduct.mul τ M N

/-- Accepted unsaturated original tiles compose to the capped actual ordered
matrix product. Cross-tile positive top entries are retained exactly. -/
theorem joinTiles_validated_eq {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (u v : DyadicNode L)
    (x : Fin (2 ^ L) → S)
    (hu : ¬ DyadicNode.Saturated letter x τ u)
    (hv : ¬ DyadicNode.Saturated letter x τ v) :
    joinTiles τ (validatedTile letter τ u x) (validatedTile letter τ v x) =
      some (CappedProduct.cap τ (tmul (u.product letter x) (v.product letter x))) := by
  rw [validatedTile_of_unsaturated letter τ u x hu,
    validatedTile_of_unsaturated letter τ v x hv]
  change some (CappedProduct.cap τ (tmul
    (CappedProduct.cap τ (u.product letter x))
    (CappedProduct.cap τ (v.product letter x)))) = _
  exact congrArg some (CappedProduct.cap_tmul τ
    (isUtri_nodeProd (fun a => (hL a).toIsUtri) u.height u.prefix x)
    (isUtri_nodeProd (fun a => (hL a).toIsUtri) v.height v.prefix x)).symm

/-- Two physical tile factors yield a total ordered capped payload with
support their union and clean cost `2(C+D)`. Any common exact-history promise
is allowed through `X` and `read`; no boundary data are queried for free. -/
theorem supported_joinTiles {read : X → I → S}
    {f g : X → Option (TMat (k + 4))} {U V : Set I} {C D : ℝ}
    (hf : HasSupportedDual read f U C) (hg : HasSupportedDual read g V D) (τ : ℝ) :
    HasSupportedDual read (fun x => joinTiles τ (f x) (g x)) (U ∪ V) (2 * (C + D)) := by
  classical
  have h := (hf.support_mono Set.subset_union_left).pair
    (hg.support_mono Set.subset_union_right)
  apply h.output
  intro x y hxy
  obtain ⟨hfxy, hgxy⟩ := Prod.mk.inj hxy
  rw [hfxy, hgxy]

/-- Equality-kernel transport preserves both loads and the declared physical
support, without paying a postprocessing mask. -/
theorem HasSupportedDual.ofKer {read : X → I → S} {f : X → A} {g : X → B}
    {U : Set I} {C : ℝ} (hf : HasSupportedDual read f U C)
    (hker : ∀ x y, f x = f y ↔ g x = g y) : HasSupportedDual read g U C := by
  obtain ⟨K, hK, Q, hc, hs⟩ := hf
  exact ⟨K, hK, Q.ofKer hker, hc, hs⟩

/-- Retaining a public list of exact answers costs the sum of the individual
clean loads. There is no amplification or output mask per additional tile. -/
theorem supported_list {J : Type} {read : X → I → S} (answer : J → X → A)
    (cost : J → ℝ) (U : Set I) (js : List J)
    (h : ∀ j ∈ js, HasSupportedDual read (answer j) U (cost j)) :
    HasSupportedDual read (fun x => js.map (fun j => answer j x)) U
      (js.map cost).sum := by
  classical
  induction js with
  | nil =>
      refine ⟨Empty, inferInstance, DualPairOn.const read _ (fun _ _ => rfl),
        DualPairOn.const_isCostLe _, ?_⟩
      intro x i p
      exact p.elim
  | cons j js ih =>
      have hj := h j (List.mem_cons_self ..)
      have ht := ih (fun a ha => h a (List.mem_cons_of_mem j ha))
      exact (hj.pair ht).ofKer (fun x y => by simp)

/-- Fold accepted tile matrices in their supplied original order. A single
rejected tile rejects the full payload; the empty payload is the identity. -/
noncomputable def foldTiles (τ : ℝ) : List (Option (TMat (k + 4))) →
    Option (TMat (k + 4))
  | [] => some (tone (k + 4))
  | M :: Ms => joinTiles τ M (foldTiles τ Ms)

/-- A public ordered tile list has clean matrix-payload cost twice the sum
of tile costs, with just one final output mask. The common domain `X` retains
all supplied history and boundary promises literally. -/
theorem supported_foldTiles {J : Type} {read : X → I → S}
    (answer : J → X → Option (TMat (k + 4))) (cost : J → ℝ)
    (U : Set I) (js : List J) (τ : ℝ)
    (h : ∀ j ∈ js, HasSupportedDual read (answer j) U (cost j)) :
    HasSupportedDual read
      (fun x => foldTiles τ (js.map (fun j => answer j x))) U
      (2 * (js.map cost).sum) := by
  classical
  apply (supported_list answer cost U js h).output
  intro x y hxy
  exact congrArg (foldTiles τ) hxy

/-- Increase a clean bound without changing the concrete supported factors. -/
theorem HasSupportedDual.cost_mono {read : X → I → S} {f : X → A}
    {U : Set I} {C D : ℝ} (hf : HasSupportedDual read f U C) (hCD : C ≤ D) :
    HasSupportedDual read f U D := by
  obtain ⟨K, hK, Q, hc, hs⟩ := hf
  exact ⟨K, hK, Q, ⟨fun x => (hc.1 x).trans hCD,
    fun x => (hc.2 x).trans hCD⟩, hs⟩

/-- A duplicate-free enumeration of the public maximal dyadic cover gives
an unconditional total four-state capped payload at `16 K₄ √(b-a)`, where
`K₄ = widthFourSaturationConstant`. The matrices are multiplied in the supplied
list order. Invalid (saturated) tiles explicitly reject; no hull-free promise
or uncharged hidden boundary is assumed by this clean factor theorem. -/
theorem supported_widthFour_coverPayload {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (a b : ℕ) (hb : b ≤ 2 ^ L) (js : List (DyadicNode L))
    (hn : js.Nodup) (hcover : js.toFinset = DyadicNode.maximalCover
      (DyadicNode.window L a b)) :
    HasSupportedDual read
      (fun x => foldTiles τ (js.map (fun u => validatedTile letter τ u (read x))))
      (DyadicNode.window L a b : Set (Fin (2 ^ L)))
      (16 * widthFourSaturationConstant * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  let cost : DyadicNode L → ℝ := fun u =>
    widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)
  have ht : ∀ u ∈ js, HasSupportedDual read
      (fun x => validatedTile letter τ u (read x))
      (DyadicNode.window L a b : Set (Fin (2 ^ L))) (cost u) := by
    intro u hu
    have hmem : u ∈ DyadicNode.maximalCover (DyadicNode.window L a b) := by
      rw [← hcover]
      exact List.mem_toFinset.mpr hu
    have hsub : u.positions ⊆ DyadicNode.window L a b :=
      (DyadicNode.mem_maximalCover.mp hmem).1
    have ht := (supported_widthFour_validatedTile hL read τ u).support_mono hsub
    simpa only [cost, DyadicNode.card_positions, Nat.cast_pow, Nat.cast_ofNat] using ht
  apply (supported_foldTiles _ cost _ js τ ht).cost_mono
  have hs : (js.map cost).sum = ∑ u ∈ DyadicNode.maximalCover
      (DyadicNode.window L a b), cost u := by
    rw [← hcover, List.sum_toFinset _ hn]
  rw [hs]
  simp only [cost, ← Finset.mul_sum]
  have hbnd := mul_le_mul_of_nonneg_left
    (DyadicNode.maximalCover_sum_sqrt_length_le (L := L) a b hb)
    widthFourSaturationConstant_nonneg
  nlinarith

/-- The actual ordered matrix product of original nodes in a public list.
This definition does not rebuild any recursive dyadic tree. -/
noncomputable def tileProduct (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) : List (DyadicNode L) → TMat (k + 4)
  | [] => tone (k + 4)
  | u :: us => tmul (u.product letter x) (tileProduct letter x us)

/-- Products of original pure nodes remain unitriangular. -/
theorem isUtri_tileProduct {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → S)
    (js : List (DyadicNode L)) : IsUtri (tileProduct letter x js) := by
  induction js with
  | nil => exact isUtri_tone
  | cons u us ih => exact (isUtri_nodeProd (fun a => (hL a).toIsUtri)
      u.height u.prefix x).tmul ih

/-- On a list of unsaturated original tiles, the assembled answer is exactly
the capped actual ordered product, including the empty gap. No assertion that
the whole gap is negative is made or needed. -/
theorem foldTiles_validated_eq {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (js : List (DyadicNode L))
    (hunsat : ∀ u ∈ js, ¬ DyadicNode.Saturated letter x τ u) :
    foldTiles τ (js.map (fun u => validatedTile letter τ u x)) =
      some (CappedProduct.cap τ (tileProduct letter x js)) := by
  induction js with
  | nil => simp [foldTiles, tileProduct]
  | cons u us ih =>
      simp only [List.map_cons, foldTiles]
      rw [validatedTile_of_unsaturated letter τ u x (hunsat u (List.mem_cons_self ..)),
        ih (fun v hv => hunsat v (List.mem_cons_of_mem u hv))]
      change some (CappedProduct.cap τ (tmul
        (CappedProduct.cap τ (u.product letter x))
        (CappedProduct.cap τ (tileProduct letter x us)))) = _
      exact congrArg some (CappedProduct.cap_tmul τ
        (isUtri_nodeProd (fun a => (hL a).toIsUtri) u.height u.prefix x)
        (isUtri_tileProduct hL x us)).symm

/-- A hull-free public cover is accepted as the exact capped ordered tile
product. The no-hull claim is used only for this semantic theorem, not for the
total clean-cost construction, which rejects invalid tiles explicitly. -/
theorem foldTiles_cover_eq {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (W : Finset (Fin (2 ^ L))) (js : List (DyadicNode L))
    (hc : js.toFinset = DyadicNode.maximalCover W)
    (hgap : ¬ ∃ u, DyadicNode.MinimalSaturated letter x τ u ∧ u.positions ⊆ W) :
    foldTiles τ (js.map (fun u => validatedTile letter τ u x)) =
      some (CappedProduct.cap τ (tileProduct letter x js)) := by
  apply foldTiles_validated_eq hL
  intro u hu
  apply DyadicNode.maximalCover_unsaturated_of_no_minimalSaturated letter x τ W hgap
  rw [← hc]
  exact List.mem_toFinset.mpr hu

/-- The capped multiplication stage rejects precisely when either operand
was rejected; it never rejects a valid matrix because its top is bottom. -/
@[simp] theorem joinTiles_eq_none (τ : ℝ) (a b : Option (TMat (k + 4))) :
    joinTiles τ a b = none ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [joinTiles]

/-- Total validation of a public tile list rejects exactly when some tile
is saturated. In particular an accepted list may still have a positive
cross-tile top entry, which remains in its capped matrix payload. -/
@[simp] theorem foldTiles_validated_eq_none (letter : S → TMat (k + 4))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (js : List (DyadicNode L)) :
    foldTiles τ (js.map (fun u => validatedTile letter τ u x)) = none ↔
      ∃ u ∈ js, DyadicNode.Saturated letter x τ u := by
  induction js with
  | nil => simp [foldTiles]
  | cons u us ih => simp [foldTiles, ih]

end MonoidProduct.Tropical.LocalQuery
