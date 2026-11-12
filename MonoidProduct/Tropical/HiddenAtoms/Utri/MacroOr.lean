import MonoidProduct.Tropical.HiddenAtoms.Utri.Sources
import MonoidProduct.Tropical.NeighborBlocks

set_option linter.style.header false

/-!
# The top threshold as a hidden OR on macro-atoms

The closing paragraph of `hid:sources` of `square-root-products-and-optimization.tex`, with
the neighbouring-block identity `hid:adjacent`, for pure letters of width `k + 4`.

* `lprod_gt_iff_adjacent`: the neighbouring-block identity for a list of unitriangular
  blocks satisfying the deletion and self-cross inequalities: the top entry of their ordered
  product exceeds `τ` exactly when one block's top entry does, or two adjacent blocks have an
  interior cross above `τ`.  This is `Deletion.linProd_gt_iff_adjacent_cross_gt` for lists.
* `dom_of_sat`, `selfCross_of_sat`: a saturated center-assigned pure word satisfies both
  inequalities (`pure_saturation_deletion_inequality`, `pure_saturation_selfCross`).
* `vFlag τ`, `eFlag τ`: the vertex flag (the payload's top entry exceeds `τ`) and the
  neighbouring flag (the best interior cross of two payloads exceeds `τ`) of the hidden OR.
  Both read the capped source words through their top entry above `τ` and their proper
  entries, which capping preserves.
* `threshold_iff_target`: on an input whose last hull is `q`, the top threshold of the word
  is the hidden neighbour OR (`NeighborOr.target`) of these flags on the macro-atom partition
  `macroPart A L τ q`.  Vertex flags are not assumed false; the identity holds on every such
  input.
* `not_threshold_of_no_hull`: without a hull the root is unsaturated, so the top entry is at
  most `τ`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.CappedProduct

variable {k : ℕ}

/-! ## The neighbouring-block identity for lists -/

/-- **The neighbouring-block identity for a list of blocks** (`hid:adjacent`). -/
theorem lprod_gt_iff_adjacent (l : List (TMat (k + 4))) (hU : ∀ M ∈ l, IsUtri M) (τ : ℝ)
    (hdom : ∀ M ∈ l, ∀ i j : Fin (k + 4), 0 < i → i < j → j < Fin.last (k + 3) →
      M i j + (τ : Trop) ≤ M 0 j + M i (Fin.last (k + 3)))
    (hself : ∀ M ∈ l, ∀ t : Fin (k + 4), 0 < t → t < Fin.last (k + 3) →
      (τ : Trop) ≤ M 0 t + M t (Fin.last (k + 3))) :
    (τ : Trop) < lprod l 0 (Fin.last (k + 3)) ↔
      (∃ M ∈ l, (τ : Trop) < M 0 (Fin.last (k + 3))) ∨
      ∃ (i : ℕ) (h : i + 1 < l.length), ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
        (τ : Trop) < l[i] 0 t + l[i + 1] t (Fin.last (k + 3)) := by
  have hl : lprod l = linProd (fun i : Fin l.length => l.get i) l.length id := by
    rw [← lprod_ofFn]
    simp
  have hpq : (0 : Fin (k + 4)) < Fin.last (k + 3) := by simp [Fin.lt_def]
  rw [hl, Tropical.Deletion.linProd_gt_iff_adjacent_cross_gt _
    (fun a => hU _ (List.get_mem _ _)) hpq τ
    (fun a i j hi hij hj => hdom _ (List.get_mem _ _) i j hi hij hj)
    (fun a t ht htl => hself _ (List.get_mem _ _) t ht htl)]
  apply or_congr
  · constructor
    · rintro ⟨a, ha⟩
      exact ⟨_, List.get_mem _ _, ha⟩
    · rintro ⟨M, hM, h⟩
      obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hM
      exact ⟨a, h⟩
  · constructor
    · rintro ⟨a, ⟨b, hb⟩, t, hab, h0, hlt, h⟩
      dsimp only at hab
      subst hab
      exact ⟨a.val, hb, t, h0, hlt, h⟩
    · rintro ⟨i, h, t, h0, hlt, hgt⟩
      exact ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, t, rfl, h0, hlt, hgt⟩

section Words

variable {D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {x : X}

/-- **Deletion inequality of a saturated word**. -/
theorem dom_of_sat (hL : ∀ w, IsPure (L w)) {a b : ℝ} (h : Sat τ (cprod A L a b x))
    {i j : Fin (k + 4)} (hi : 0 < i) (hij : i < j) (hj : j < Fin.last (k + 3)) :
    cprod A L a b x i j + (τ : Trop) ≤
      cprod A L a b x 0 j + cprod A L a b x i (Fin.last (k + 3)) := by
  rw [Sat, widest, cprod_eq_linProd] at h
  rw [cprod_eq_linProd]
  exact Tropical.Deletion.pure_saturation_deletion_inequality (fun _ => hL _) id τ h.le hi hij hj

/-- **Self-cross inequality of a saturated word**. -/
theorem selfCross_of_sat (hL : ∀ w, IsPure (L w)) {a b : ℝ} (h : Sat τ (cprod A L a b x))
    {t : Fin (k + 4)} (ht : 0 < t) (htl : t < Fin.last (k + 3)) :
    (τ : Trop) < cprod A L a b x 0 t + cprod A L a b x t (Fin.last (k + 3)) := by
  rw [Sat, widest, cprod_eq_linProd] at h
  rw [cprod_eq_linProd]
  exact Tropical.Deletion.pure_saturation_selfCross (fun _ => hL _) id τ h ht htl

end Words

/-! ## The flags and the identity -/

/-- **The vertex flag** of a macro-atom: the top entry of its payload exceeds `τ`. -/
noncomputable def vFlag (τ : ℝ) (w : ℕ × ℕ × TMat (k + 4)) : Bool :=
  decide ((τ : Trop) < w.2.2 0 (Fin.last (k + 3)))

/-- **The neighbouring flag** of two macro-atoms: some interior state `t` gives a cross
`w_{0,t} + w'_{t,last}` of their payloads above `τ`. -/
noncomputable def eFlag (τ : ℝ) (w w' : ℕ × ℕ × TMat (k + 4)) : Bool :=
  decide (∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
    (τ : Trop) < w.2.2 0 t + w'.2.2 t (Fin.last (k + 3)))

section Consecutive

variable {X Q : Type} {B : Partition X Q} {x : X} {u : State}

/-- Consecutive left ends of the sorted atom list are consecutive boundaries. -/
private theorem mo_getElem_succ {i : ℕ} (h : i + 1 < (atomList B x u).length) :
    (atomList B x u)[i + 1] = B.stop x (atomList B x u)[i] := by
  set l := atomList B x u
  have hsort : l.SortedLT := sortedLT_sort _
  have hi : l[i] ∈ subStarts B x u := (mem_sort _).1 (List.getElem_mem _)
  have hi1 : l[i + 1] ∈ subStarts B x u := (mem_sort _).1 (List.getElem_mem _)
  obtain ⟨hsi, hui, -⟩ := mem_subStarts.1 hi
  obtain ⟨hsi1, -, hi1u⟩ := mem_subStarts.1 hi1
  have hlt : l[i] < l[i + 1] := hsort.getElem_lt_getElem_iff.2 (by omega)
  have hsb := (mem_starts.1 hsi).2
  refine le_antisymm ?_ (stop_le (mem_starts.1 hsi1).1 hlt)
  by_contra hcon
  replace hcon : B.stop x l[i] < l[i + 1] := not_le.1 hcon
  have hmem : B.stop x l[i] ∈ l := (mem_sort _).2 (mem_subStarts.2
    ⟨mem_starts.2 ⟨(stop_mem hsb).1, hcon.trans (mem_starts.1 hsi1).2⟩,
      hui.trans (lt_stop hsb).le, hcon.trans hi1u⟩)
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have h1 : l[i] < l[j] := hjeq ▸ lt_stop hsb
  have h2 : l[j] < l[i + 1] := hjeq ▸ hcon
  have h1' := hsort.getElem_lt_getElem_iff.1 h1
  have h2' := hsort.getElem_lt_getElem_iff.1 h2
  omega

/-- An atom whose right end lies inside the subhost has a successor in the sorted list. -/
private theorem mo_exists_index (hu : u.2 ≤ B.hi) {s : ℕ} (hs : s ∈ atomList B x u)
    (hst : B.stop x s < u.2) :
    ∃ (i : ℕ) (h : i + 1 < (atomList B x u).length), (atomList B x u)[i] = s := by
  set l := atomList B x u with hl
  have hsort : l.SortedLT := sortedLT_sort _
  obtain ⟨hss, hus, -⟩ := mem_subStarts.1 ((mem_sort _).1 hs)
  have hsb := (mem_starts.1 hss).2
  have hmem : B.stop x s ∈ l := (mem_sort _).2 (mem_subStarts.2
    ⟨mem_starts.2 ⟨(stop_mem hsb).1, hst.trans_le hu⟩, hus.trans (lt_stop hsb).le, hst⟩)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have h1 : l[i] < l[j] := hjeq ▸ lt_stop hsb
  have h1' := hsort.getElem_lt_getElem_iff.1 h1
  refine ⟨i, ?_, rfl⟩
  rw [← hl]
  omega

end Consecutive

section Identity

variable {D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {x : X}

/-- **The top threshold is the hidden OR on macro-atoms** (`hid:sources`, `hid:adjacent`):
on an input whose last hull is `q`, the top entry of the word exceeds `τ` exactly when the
neighbour OR of the vertex and neighbouring flags holds on the macro-atom partition. -/
theorem threshold_iff_target (hL : ∀ w, IsPure (L w)) {q : DyadicNode D}
    (hq : IsLastHull A L τ x q) :
    (τ : Trop) < topEntry (product A L x) ↔
      target (macroPart A L τ q) (vFlag τ) (eFlag τ) (A.lo, A.hi) x = true := by
  classical
  set B := macroPart A L τ q
  set l := atomList B x (A.lo, A.hi)
  have hU : ∀ w, IsUtri (L w) := fun w => (hL w).toIsUtri
  have hstarts : ∀ s ∈ l, s ∈ B.starts x := fun s hs =>
    (mem_subStarts.1 ((mem_sort _).1 hs)).1
  have hsat : ∀ s ∈ l, Sat τ (source A L τ q x s) := fun s hs =>
    sat_source hL hq (hstarts s hs)
  have hpay : ∀ s ∈ B.bd x, (B.locate x s).2.2 = cap τ (source A L τ q x s) := by
    intro s hs
    simp only [Partition.locate, start_of_mem hs]
    rfl
  have key := lprod_gt_iff_adjacent (l.map (source A L τ q x))
    (by
      intro M hM
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hM
      exact isUtri_cprod hU _ _ x) τ
    (by
      intro M hM i j hi hij hj
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hM
      exact dom_of_sat hL (hsat s hs) hi hij hj)
    (by
      intro M hM t ht htl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hM
      exact (selfCross_of_sat hL (hsat s hs) ht htl).le)
  rw [topEntry_succ, product_eq_sources hL hq, key]
  simp only [target, decide_eq_true_eq]
  have hv : ∀ s ∈ l, vFlag τ (B.locate x s) = true ↔
      (τ : Trop) < source A L τ q x s 0 (Fin.last (k + 3)) := by
    intro s hs
    rw [vFlag, decide_eq_true_iff, hpay s (mem_starts.1 (hstarts s hs)).1, cap_top_gt_iff]
  have he : ∀ s s', s ∈ B.bd x → s' ∈ B.bd x →
      (eFlag τ (B.locate x s) (B.locate x s') = true ↔
        ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
          (τ : Trop) < source A L τ q x s 0 t + source A L τ q x s' t (Fin.last (k + 3))) := by
    intro s s' hs hs'
    rw [eFlag, decide_eq_true_iff, hpay s hs, hpay s' hs']
    refine exists_congr fun t => and_congr_right fun ht0 => and_congr_right fun htl => ?_
    rw [cap_proper, cap_proper]
    · rintro ⟨h0, -⟩
      exact ht0.ne' h0
    · rintro ⟨-, h1⟩
      exact htl.ne h1
  constructor
  · rintro (⟨M, hM, hgt⟩ | ⟨i, h, t, ht0, htl, hgt⟩)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hM
      exact ⟨s, (mem_sort _).1 hs, Or.inl ((hv s hs).2 hgt)⟩
    · rw [List.length_map] at h
      simp only [List.getElem_map] at hgt
      rw [mo_getElem_succ h] at hgt
      have hs : l[i] ∈ l := List.getElem_mem _
      have hs1 : l[i + 1] ∈ l := List.getElem_mem _
      have hbd := (mem_starts.1 (hstarts _ hs)).1
      have hbd1 := (mem_starts.1 (hstarts _ hs1)).1
      have hlt : l[i + 1] < A.hi := (mem_subStarts.1 ((mem_sort _).1 hs1)).2.2
      rw [mo_getElem_succ h] at hbd1 hlt
      exact ⟨l[i], (mem_sort _).1 hs, Or.inr ⟨hlt, (he _ _ hbd hbd1).2 ⟨t, ht0, htl, hgt⟩⟩⟩
  · rintro ⟨s, hs, hv' | ⟨hnext, he'⟩⟩
    · have hs' : s ∈ l := (mem_sort _).2 hs
      exact Or.inl ⟨_, List.mem_map_of_mem hs', (hv s hs').1 hv'⟩
    · have hs' : s ∈ l := (mem_sort _).2 hs
      have hbd := (mem_starts.1 (hstarts _ hs')).1
      have hbd1 : B.nextB x s ∈ B.bd x := nextB_mem
      obtain ⟨t, ht0, htl, hgt⟩ := (he _ _ hbd hbd1).1 he'
      obtain ⟨i, h, hi⟩ := mo_exists_index le_rfl hs' hnext
      rw [← hi] at hgt
      refine Or.inr ⟨i, by simpa using h, t, ht0, htl, ?_⟩
      simp only [List.getElem_map]
      rw [mo_getElem_succ h]
      exact hgt

/-- **Without a hull the top threshold fails**: the root is unsaturated. -/
theorem not_threshold_of_no_hull (hL : ∀ w, IsPure (L w)) (hD : A.hi ≤ A.lo + 2 ^ D)
    (h : ∀ v : DyadicNode D, ¬ IsHull A L τ x v) :
    ¬ (τ : Trop) < topEntry (product A L x) := by
  have hroot : ¬ NodeSat A L τ x (DyadicNode.root D) := fun hs => by
    obtain ⟨v, -, hv⟩ := (nodeSat_iff_exists_hull hL _).1 hs
    exact h v hv
  have hns : ¬ Sat τ (cprod A L A.lo A.hi x) := fun hs => hroot (by
    unfold NodeSat nprod
    refine sat_cprod_mono hL τ ?_ (by exact_mod_cast A.lo_le_hi) ?_ hs
    · simp [nlo, DyadicNode.root, DyadicNode.lo]
    · simp only [nhi, DyadicNode.root, DyadicNode.hi]
      push_cast
      simpa using (show (A.hi : ℝ) ≤ A.lo + 2 ^ D by exact_mod_cast hD))
  rw [topEntry_succ, product, ← cprod_eq_hprod L (A.lo_mem x) (A.hi_mem x)]
  exact not_lt.2 (top_le_of_not_sat hL hns)

end Identity

end MonoidProduct.HiddenAtoms.Unitriangular
