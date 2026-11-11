import MonoidProduct.Tropical.GapPayloadFactors
import MonoidProduct.Tropical.DyadicWindowSearchCover
import Mathlib.Data.List.Sort

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Original-order assembly of public gap covers

Sorting the public geometric cover needs no word observations. Its tiles form
an exact contiguous original interval, so multiplying accepted tile payloads
in this order computes the actual capped interval product. An unsorted cover
has the same cost but need not have the same noncommutative product.
-/

namespace MonoidProduct.DyadicNode

open WindowHullSearch MonoidProduct.Tropical.LocalQuery

variable {L : ℕ}

/-- The publicly computed maximal cover, sorted by original left endpoint. -/
def orderedCover (L a b : ℕ) : List (DyadicNode L) :=
  (publicCover L a b).mergeSort (fun u v => u.lo ≤ v.lo)

/-- Sorting preserves exactly the genuine public maximal-cover nodes. -/
@[simp] theorem mem_orderedCover (a b : ℕ) (u : DyadicNode L) :
    u ∈ orderedCover L a b ↔ u ∈ maximalCover (window L a b) := by
  simp [orderedCover]

/-- The sorted public cover contains no repeated tile. -/
theorem orderedCover_nodup (L a b : ℕ) : (orderedCover L a b).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (publicCover_nodup L a b)

/-- Sorting does not change the underlying maximal-cover set. -/
theorem orderedCover_toFinset (L a b : ℕ) :
    (orderedCover L a b).toFinset = maximalCover (window L a b) := by
  ext u; simp

/-- Sorted maximal tiles are separated as full original intervals. -/
theorem orderedCover_pairwise (L a b : ℕ) :
    (orderedCover L a b).Pairwise (fun u v => u.hi ≤ v.lo) := by
  have ho : (orderedCover L a b).Pairwise (fun u v => u.lo ≤ v.lo) := by
    simpa [orderedCover] using List.pairwise_mergeSort
      (le := fun u v : DyadicNode L => decide (u.lo ≤ v.lo))
      (fun u v w huv hvw => by simp only [decide_eq_true_eq] at *; omega)
      (fun u v => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (publicCover L a b)
  have hn := orderedCover_nodup L a b
  apply (ho.and hn).imp_of_mem
  intro u v hu hv huv
  exact hi_le_lo_of_disjoint_of_lo_le
    (maximalCover_pairwise_disjoint (window L a b)
      ((mem_orderedCover a b u).mp hu) ((mem_orderedCover a b v).mp hv) huv.2)
    huv.1

/-- Exact endpoint-contiguous tiling in original left-to-right order. -/
def Tiles (a b : ℕ) : List (DyadicNode L) → Prop
  | [] => a = b
  | u :: us => u.lo = a ∧ Tiles u.hi b us

/-- Exact tilings have ordered outer endpoints. -/
theorem Tiles.le {a b : ℕ} {us : List (DyadicNode L)} (h : Tiles a b us) : a ≤ b := by
  induction us generalizing a with
  | nil => change a = b at h; exact h.le
  | cons u us ih =>
      change u.lo = a ∧ Tiles u.hi b us at h
      have := ih h.2
      have := u.lo_lt_hi
      omega

/-- Separated interval tiles covering precisely a window have no internal gaps
and their first/last endpoints equal that window's endpoints. -/
theorem tiles_of_cover {a b : ℕ} {us : List (DyadicNode L)}
    (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (horder : us.Pairwise (fun u v => u.hi ≤ v.lo))
    (hbound : ∀ u ∈ us, a ≤ u.lo ∧ u.hi ≤ b)
    (hcover : ∀ i : Fin (2 ^ L), a ≤ i.val ∧ i.val < b ↔
      ∃ u ∈ us, i ∈ u.positions) : Tiles a b us := by
  induction us generalizing a with
  | nil =>
      change a = b
      by_contra hn
      have hi : a < 2 ^ L := (show a < b by omega).trans_le hb
      obtain ⟨u, hu, _⟩ := (hcover ⟨a, hi⟩).mp ⟨le_rfl, (show a < b by omega)⟩
      simp at hu
  | cons u us ih =>
      obtain ⟨ha, hub⟩ := hbound u (List.mem_cons_self ..)
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp horder
      have hua : u.lo = a := by
        have hi : a < 2 ^ L := (ha.trans_lt u.lo_lt_hi).trans_le (hub.trans hb)
        obtain ⟨v, hv, hiv⟩ := (hcover ⟨a, hi⟩).mp ⟨le_rfl, (ha.trans_lt u.lo_lt_hi).trans_le hub⟩
        have hvb : v.lo ≤ a ∧ a < v.hi := mem_positions_iff.mp hiv
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · have hh := hhead v hv
          have := u.lo_lt_hi
          omega
      refine ⟨hua, ih hub htail ?_ ?_⟩
      · intro v hv
        exact ⟨hhead v hv, (hbound v (List.mem_cons_of_mem u hv)).2⟩
      · intro i
        constructor
        · intro hi
          obtain ⟨v, hv, hiv⟩ := (hcover i).mp ⟨ha.trans (u.lo_lt_hi.le.trans hi.1), hi.2⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · have := (mem_positions_iff.mp hiv).2
            omega
          · exact ⟨v, hv, hiv⟩
        · rintro ⟨v, hv, hiv⟩
          have hvp := mem_positions_iff.mp hiv
          have hvb := hbound v (List.mem_cons_of_mem u hv)
          exact ⟨(hhead v hv).trans hvp.1, hvp.2.trans_le hvb.2⟩

/-- The sorted public maximal cover tiles the original window exactly. -/
theorem orderedCover_tiles (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L) :
    Tiles a b (orderedCover L a b) := by
  apply tiles_of_cover hab hb (orderedCover_pairwise L a b)
  · intro u hu
    exact (positions_subset_window_iff u a b).mp
      ((mem_maximalCover.mp ((mem_orderedCover a b u).mp hu)).1)
  · intro i
    rw [← mem_window, ← biUnion_maximalCover (window L a b), Finset.mem_biUnion]
    simp

section Products

variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}

/-- The actual matrix product of an original public interval, in its original order. -/
noncomputable def intervalProduct (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L) : TMat (k + 4) :=
  linProd letter (b - a) (intervalWord x a (b - a) (by omega))

/-- Splitting a public original interval respects actual noncommutative multiplication. -/
theorem intervalProduct_split (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) (a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b)
    (hb : b ≤ 2 ^ L) :
    intervalProduct letter x a b (hac.trans hcb) hb =
      tmul (intervalProduct letter x a c hac (hcb.trans hb))
        (intervalProduct letter x c b hcb hb) := by
  unfold intervalProduct
  calc
    _ = linProd letter ((c - a) + (b - c))
        (intervalWord x a ((c - a) + (b - c)) (by omega)) :=
      linProd_intervalWord_congr letter x rfl (by omega)
    _ = _ := by
      rw [linProd_intervalWord_append]
      congr 1
      exact linProd_intervalWord_congr letter x (by omega) rfl

/-- Multiplication of an exact contiguous list of original nodes is precisely
the original interval product. No commutativity or purity assumption is needed. -/
theorem Tiles.tileProduct_eq {a b : ℕ} {us : List (DyadicNode L)}
    (ht : Tiles a b us) (hb : b ≤ 2 ^ L) (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) :
    tileProduct letter x us = intervalProduct letter x a b ht.le hb := by
  induction us generalizing a with
  | nil =>
      change a = b at ht
      subst b
      exact linProd_intervalWord_congr letter x (a := a) (b := a)
        (m := 0) (n := a - a) (h := by omega) (h' := by omega)
        rfl (Nat.sub_self a).symm
  | cons u us ih =>
      change u.lo = a ∧ Tiles u.hi b us at ht
      have hut : u.hi ≤ b := ht.2.le
      have hau : a ≤ u.hi := by have := u.lo_lt_hi; omega
      rw [tileProduct, ih ht.2]
      rw [intervalProduct_split letter x a u.hi b hau hut hb]
      congr 1
      change nodeProd letter L u.height u.prefix x = _
      rw [nodeProd_eq_intervalWord letter x u.height u.prefix u.hi_le_length]
      unfold intervalProduct
      apply linProd_intervalWord_congr letter x
      · exact ht.1
      · have he : u.hi = u.lo + 2 ^ u.height := by simp [hi, lo, Nat.add_mul]
        omega

/-- The public sorted cover reconstructs the actual original interval product. -/
theorem orderedCover_product (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L) :
    tileProduct letter x (orderedCover L a b) = intervalProduct letter x a b hab hb :=
  (orderedCover_tiles a b hab hb).tileProduct_eq hb letter x

/-- The total public gap payload: reject an invalid gap, otherwise multiply its
actual capped tiles in increasing original order. -/
noncomputable def validatedGap (letter : S → TMat (k + 4)) (τ : ℝ)
    (a b : ℕ) (x : Fin (2 ^ L) → S) : Option (TMat (k + 4)) :=
  foldTiles τ ((orderedCover L a b).map fun u => validatedTile letter τ u x)

/-- Total validation rejects exactly when a full intrinsic saturated hull lies
inside the claimed gap. A positive path crossing accepted tiles is not rejected. -/
theorem validatedGap_eq_none {letter : S → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (a b : ℕ) (x : Fin (2 ^ L) → S) :
    validatedGap letter τ a b x = none ↔
      ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b := by
  unfold validatedGap
  rw [foldTiles_validated_eq_none, window_contains_minimalSaturated_iff_cover hL x τ a b]
  simp

/-- On a genuine hull-free gap, the accepted payload is exactly the capped
original interval matrix, even if a positive path crosses tile boundaries. -/
theorem validatedGap_eq_cap {letter : S → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S)
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b) :
    validatedGap letter τ a b x =
      some (Tropical.CappedProduct.cap τ (intervalProduct letter x a b hab hb)) := by
  unfold validatedGap
  rw [foldTiles_cover_eq hL τ x (window L a b) (orderedCover L a b)
    (orderedCover_toFinset L a b) hgap, orderedCover_product letter x a b hab hb]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- General-width total gap factors are constructed from the two genuine
previous-width node products, with cost `64 C sqrt(b-a)`. The smaller products
remain explicit; no current-width gap factor or unsaturation is assumed. -/
theorem supported_validatedGap_of_previous {letter : S → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ C : ℝ) (hC : 0 ≤ C) (a b : ℕ) (hb : b ≤ 2 ^ L)
    (hl : ∀ u ∈ maximalCover (window L a b), HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt (u.positions.card : ℝ)))
    (hr : ∀ u ∈ maximalCover (window L a b), HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt (u.positions.card : ℝ))) :
    HasSupportedDual read (fun x => validatedGap letter τ a b (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (64 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  let cost (u : DyadicNode L) : ℝ := 4 * C * Real.sqrt (u.positions.card : ℝ)
  have ht : ∀ u ∈ orderedCover L a b, HasSupportedDual read
      (fun x => validatedTile letter τ u (read x))
      (window L a b : Set (Fin (2 ^ L))) (cost u) := by
    intro u hu
    have hm := (mem_orderedCover a b u).mp hu
    have hsub := (mem_maximalCover.mp hm).1
    have h := (supported_validatedTile hL read τ u (hl u hm) (hr u hm)).support_mono hsub
    convert h using 1
    dsimp [cost]
    ring
  apply (supported_foldTiles _ cost _ (orderedCover L a b) τ ht).cost_mono
  have hs : ((orderedCover L a b).map cost).sum =
      ∑ u ∈ maximalCover (window L a b), cost u := by
    rw [← orderedCover_toFinset L a b, List.sum_toFinset _ (orderedCover_nodup L a b)]
  rw [hs]
  simp only [cost, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (maximalCover_sum_sqrt_length_le a b hb)
    (show 0 ≤ 4 * C by positivity)
  nlinarith

/-- Pure four-state total gap validation and exact capped payload have clean
cost `64 C3 sqrt(b-a)` on the original window. There is no gap-validity premise. -/
theorem supported_widthFour_validatedGap {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (a b : ℕ) (hb : b ≤ 2 ^ L) :
    HasSupportedDual read (fun x => validatedGap letter τ a b (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * widthFourSaturationConstant * Real.sqrt ((b - a : ℕ) : ℝ)) :=
  supported_widthFour_coverPayload hL read τ a b hb (orderedCover L a b)
    (orderedCover_nodup L a b) (orderedCover_toFinset L a b)

/-- On a shared promise that the public gap contains no full original hull,
the same supported factors compute its actual capped matrix without another mask. -/
theorem supported_widthFour_gapProduct {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ L)
    (hgap : ∀ x, ¬ ∃ u, MinimalSaturated letter (read x) τ u ∧
      u.positions ⊆ window L a b) :
    HasSupportedDual read
      (fun x => Tropical.CappedProduct.cap τ (intervalProduct letter (read x) a b hab hb))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * widthFourSaturationConstant * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  apply (supported_widthFour_validatedGap hL read τ a b hb).ofKer
  intro x y
  rw [validatedGap_eq_cap hL τ a b hab hb (read x) (hgap x),
    validatedGap_eq_cap hL τ a b hab hb (read y) (hgap y), Option.some.injEq]

end Products

end MonoidProduct.DyadicNode
