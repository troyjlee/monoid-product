/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LevelZeroAfter

/-!
# The level-zero source sampler: useful mass and raw charge

* `zuseful_ge`: the useful mass (centrality fraction `1/8`, cutoff `m₁ = 4`) is at least `1/4`.
* `zcharge_le`: the raw charge satisfies `D √(s + 1) ≤ 2^34 √(κ + U_1)`: the pivot cost, the
  average of the per-pivot charges `(1/s) ∑ 2^27 √(d_i + 1) ≤ 2^27 √((U_1 + s) / s)`
  (Cauchy–Schwarz, `U_1 = ∑ d_i`), and the EMPTY load `16 √κ` at probability at most
  `1 / (s + 1)^2` when `s ≥ 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector EligibleFinding Lifting Transfer DenseHost SamplerPurification
open Volumes
open scoped BigOperators

variable {k N : ℕ}

/-! ### Pivots and the split along the pivot -/

/-- An eligible active coordinate lies in `[lo, hi)`, is eligible and is active. -/
private theorem mem_activeElig {B : ℕ} {hB : 0 < B} {σ : Mask (denseBase N) B} {lo hi : ℕ}
    {E : Finset ℕ} (hE : E ⊆ pieceBase hB σ lo hi) {w : Fin N → Option (Fin (k + 1))}
    {i : Fin N} (h : i ∈ activeElig E w) :
    lo ≤ i.val ∧ i.val < hi ∧ i.val ∈ E ∧ (w i).isSome = true := by
  simp only [activeElig, eligCoords, mem_filter, mem_univ, true_and] at h
  have hb := (mem_filter.mp (hE h.1)).2
  exact ⟨hb.1, hb.2, h.1, h.2⟩

/-- The eligible active coordinates, as naturals, are the eligible active letters of the
host. -/
private theorem map_activeElig {B : ℕ} {hB : 0 < B} {σ : Mask (denseBase N) B} {lo hi : ℕ}
    {E : Finset ℕ} (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))) :
    (activeElig E w).map Fin.valEmbedding = eligActive w (subHost hB σ lo hi E) := by
  ext z
  simp only [mem_map, Fin.valEmbedding_apply, eligActive, subHost, mem_filter,
    mem_activePositions]
  constructor
  · rintro ⟨i, hmem, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_activeElig hE hmem
    exact ⟨h3, ⟨i.isLt, h4⟩, h1, h2.le⟩
  · rintro ⟨hz, ⟨hzN, ha⟩, -⟩
    exact ⟨⟨z, hzN⟩, by simp [activeElig, eligCoords, hz, ha], rfl⟩

/-- The probabilities of the level-zero sampler, split along the pivot. -/
private theorem zsampler_prob (hi : ℕ) (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1)))
    (o : ZLabel N k) :
    (zsampler hi E).prob w o = (pivot E).prob w none * (if ZLabel.empty = o then 1 else 0) +
      ∑ i, (pivot E).prob w (some i) * (afterPivot hi i).prob w o := by
  rw [zsampler, Preparation.bind_prob, Fintype.sum_option, Preparation.pure_prob]

/-- The raw charge of the level-zero sampler, split along the pivot. -/
private theorem zcharge_eq (hi : ℕ) (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1))) :
    rawCharge (zsampler hi E) (fun o _ => zvload hi E o) w =
      2 * (pivot E).cost w +
        (pivot E).prob w none * (16 * Real.sqrt (eligCoords (N := N) E).card) +
        ∑ i, (pivot E).prob w (some i) * afterCharge hi E i w := by
  have hc : (zsampler (k := k) hi E).cost w =
      (pivot E).cost w + ∑ i, (pivot E).prob w (some i) * (afterPivot hi i).cost w := by
    rw [zsampler, Preparation.bind_cost, Fintype.sum_option]
    simp only [add_right_inj, add_eq_right, mul_eq_zero]
    exact Or.inr rfl
  have hv : ∑ o, (zsampler hi E).prob w o * zvload hi E o =
      (pivot E).prob w none * zvload hi E (ZLabel.empty (N := N) (k := k)) +
        ∑ i, (pivot E).prob w (some i) * ∑ o, (afterPivot hi i).prob w o * zvload hi E o := by
    simp only [zsampler_prob, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    congr 1
    · simp
    · exact Finset.sum_comm
  have h2 : ∀ a b c : ℝ, a * (2 * b + c) = 2 * (a * b) + a * c := fun a b c => by ring
  rw [rawCharge, hc, hv, show zvload hi E (ZLabel.empty (N := N) (k := k)) =
    16 * Real.sqrt (eligCoords (N := N) E).card from rfl]
  simp only [afterCharge, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- After a pivot `i` of central rank (or with fewer than four sources) every valid label of
positive probability is useful. -/
private theorem useful_of_after {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1))) (i : Fin N)
    (hgood : ((subHost hB σ lo hi E).sources w 0).card < 4 ∨
      Central w 0 (subHost hB σ lo hi E) (1 / 8) ⟨i, i⟩)
    (o : ZLabel N k) (ho : (afterPivot hi i).prob w o ≠ 0) (hv : zvalid lo hi E o w = true) :
    (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true := by
  rcases afterPivot_support hi w i o ho with ⟨j, a, b, rfl⟩ | ⟨a, rfl⟩ | rfl
  · by_cases hab : bridgeR a b
    · simp [SourcePrep.useful, zprep, hv, zkind, hab]
    · simpa [SourcePrep.useful, zprep, hv, zkind, hab] using hgood
  · simpa [SourcePrep.useful, zprep, hv, zkind] using hgood
  · simp [zvalid] at hv

/-! ### The useful mass and the raw charge -/

/-- **The useful mass is at least `1/4`** (centrality fraction `1/8`, cutoff `m₁ = 4`). -/
theorem zuseful_ge {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ} (E : Finset ℕ)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
    (hne : (pieceBase hB σ lo hi).Nonempty) (w : Fin N → Option (Fin (k + 1))) :
    1 / 4 ≤ eventMass (zprep hB σ lo hi E).P ((zprep hB σ lo hi E).useful (1 / 8) 4) w := by
  have hN : hi + 1 ≤ N := by
    obtain ⟨z, hz⟩ := hne
    have := (mem_filter.mp hz).2
    omega
  classical
  have hsA : (activeElig E w).card = ((subHost hB σ lo hi E).sources w 0).card :=
    card_activeElig hB σ hE w
  change 1 / 4 ≤ ∑ o : ZLabel N k, if (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true then
    (zsampler hi E).prob w o else 0
  have hnn : ∀ o : ZLabel N k, 0 ≤ (if (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true then
      (zsampler hi E).prob w o else 0) := fun o => by
    split_ifs
    · exact (zsampler hi E).prob_nonneg w o
    · exact le_rfl
  rcases (activeElig E w).eq_empty_or_nonempty with h0 | hpos
  · have hp0 : (pivot E).prob w none = 1 := pivot_prob_none_of_empty E w h0
    have huse : (zprep hB σ lo hi E).useful (1 / 8) 4 ZLabel.empty w = true := by
      simp only [SourcePrep.useful, zprep, zvalid, zkind, Bool.and_true, decide_eq_true_eq]
      intro i hiE
      have hmem : i ∉ activeElig E w := by rw [h0]; exact Finset.notMem_empty i
      simpa [activeElig, eligCoords, hiE] using hmem
    have hge : 1 ≤ (zsampler hi E).prob w ZLabel.empty := by
      rw [zsampler_prob, hp0]
      have := Finset.sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg
        ((pivot E).prob_nonneg w (some i)) ((afterPivot hi i).prob_nonneg w ZLabel.empty)
      simp only [↓reduceIte, mul_one]
      linarith
    calc (1 : ℝ) / 4 ≤ 1 := by norm_num
      _ ≤ (zsampler hi E).prob w ZLabel.empty := hge
      _ = if (zprep hB σ lo hi E).useful (1 / 8) 4 ZLabel.empty w = true then
          (zsampler hi E).prob w ZLabel.empty else 0 := by rw [ite_eq_left huse]
      _ ≤ _ := Finset.single_le_sum (fun o _ => hnn o) (mem_univ _)
  · obtain ⟨s, hs⟩ : ∃ s, (activeElig E w).card = s := ⟨_, rfl⟩
    have hsrc : ((subHost hB σ lo hi E).sources w 0).card = s := hsA ▸ hs
    have hs1 : 1 ≤ s := hs ▸ Finset.card_pos.mpr hpos
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hp0nn := (pivot E).prob_nonneg w none
    have hp0 : (pivot E).prob w none ≤ 1 / 26244 := by
      refine (pivot_prob_none_le E w hpos).trans ?_
      rw [hs]
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    have hpi : ∀ i ∈ activeElig E w,
        (s : ℝ) * (pivot E).prob w (some i) = 1 - (pivot E).prob w none := by
      intro i hmem
      rw [← hs]
      exact pivot_prob_some E w i hmem
    set G := (activeElig E w).filter
      fun i : Fin N => s < 4 ∨ Central w 0 (subHost hB σ lo hi E) (1 / 8) ⟨i, i⟩
    have hGA : G ⊆ activeElig E w := Finset.filter_subset _ _
    have hGcard : s ≤ 2 * G.card := by
      by_cases h4 : s < 4
      · have hGeq : G = activeElig E w := Finset.filter_true_of_mem fun i _ => Or.inl h4
        rw [hGeq, hs]
        omega
      · have hc := SourceIsolation.card_le_two_mul_central ((subHost hB σ lo hi E).sources w 0)
          (sources_start_inj w 0 _) (by omega)
        rw [hsrc] at hc
        refine hc.trans (Nat.mul_le_mul_left 2 ((Finset.card_le_card ?_).trans
          (Finset.card_image_le (f := fun i : Fin N => (⟨i, i⟩ : Hull)) (s := G))))
        intro e he
        obtain ⟨heR, hcen⟩ := mem_filter.mp he
        rw [sources_zero, ← map_activeElig hE w] at heR
        obtain ⟨z, hz, rfl⟩ := mem_image.mp heR
        obtain ⟨i, hiA, rfl⟩ := mem_map.mp hz
        refine mem_image.mpr ⟨i, mem_filter.mpr ⟨hiA, Or.inr ?_⟩, rfl⟩
        have hr : sourceRank w 0 (subHost hB σ lo hi E) ⟨i, i⟩ =
            SourceIsolation.startRank ((subHost hB σ lo hi E).sources w 0)
              (EventHierarchy.pointHull (Fin.valEmbedding i)) :=
          rfl
        have h1 : (s : ℝ) ≤ 8 * (sourceRank w 0 (subHost hB σ lo hi E) ⟨i, i⟩ : ℝ) := by
          rw [hr]
          exact_mod_cast hcen.1
        have h2 : 8 * (sourceRank w 0 (subHost hB σ lo hi E) ⟨i, i⟩ : ℝ) ≤ 7 * (s : ℝ) := by
          rw [hr]
          exact_mod_cast hcen.2
        simp only [Central, hsrc]
        constructor <;> linarith
    have hV : ∀ i ∈ G, 1 - 1 / 6561 ≤ ∑ o : ZLabel N k,
        if (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true then
          (afterPivot hi i).prob w o else 0 := by
      intro i hiG
      obtain ⟨hiA, hgood⟩ := mem_filter.mp hiG
      obtain ⟨h1, h2, h3, h4⟩ := mem_activeElig hE hiA
      have hgood' : ((subHost hB σ lo hi E).sources w 0).card < 4 ∨
          Central w 0 (subHost hB σ lo hi E) (1 / 8) ⟨i, i⟩ := hsrc ▸ hgood
      refine (afterPivot_valid_ge E w h1 h2 hN h3 h4).trans
        (Finset.sum_le_sum fun o _ => ?_)
      by_cases hv : zvalid lo hi E o w = true
      · by_cases hz : (afterPivot hi i).prob w o = 0
        · simp [hz]
        · rw [useful_of_after hB σ E w i hgood' o hz hv]
          simp [hv]
      · rw [ite_eq_right hv]
        split_ifs
        · exact (afterPivot hi i).prob_nonneg w o
        · exact le_rfl
    have hlow : ∑ i ∈ G, (pivot E).prob w (some i) * (1 - 1 / 6561) ≤
        ∑ o : ZLabel N k, if (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true then
          (zsampler hi E).prob w o else 0 := by
      calc ∑ i ∈ G, (pivot E).prob w (some i) * (1 - 1 / 6561)
          ≤ ∑ i ∈ G, (pivot E).prob w (some i) * ∑ o : ZLabel N k,
              (if (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true then
                (afterPivot hi i).prob w o else 0) :=
            Finset.sum_le_sum fun i hmem =>
              mul_le_mul_of_nonneg_left (hV i hmem) ((pivot E).prob_nonneg w _)
        _ = ∑ o : ZLabel N k, ∑ i ∈ G, (pivot E).prob w (some i) *
              (if (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true then
                (afterPivot hi i).prob w o else 0) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ _ := by
            refine Finset.sum_le_sum fun o _ => ?_
            by_cases hU : (zprep hB σ lo hi E).useful (1 / 8) 4 o w = true
            · simp only [hU, ↓reduceIte]
              rw [zsampler_prob]
              have h1 : ∑ i ∈ G, (pivot E).prob w (some i) * (afterPivot hi i).prob w o ≤
                  ∑ i, (pivot E).prob w (some i) * (afterPivot hi i).prob w o :=
                Finset.sum_le_univ_sum_of_nonneg fun i =>
                  mul_nonneg ((pivot E).prob_nonneg w _) ((afterPivot hi i).prob_nonneg w o)
              have h2 : 0 ≤ (pivot E).prob w none * (if ZLabel.empty = o then 1 else 0) :=
                mul_nonneg hp0nn (by split_ifs <;> norm_num)
              linarith
            · simp only [hU, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero,
                le_refl]
    have hsum : (s : ℝ) * ∑ i ∈ G, (pivot E).prob w (some i) =
        G.card * (1 - (pivot E).prob w none) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i hmem => hpi i (hGA hmem), Finset.sum_const,
        nsmul_eq_mul]
    have hGR : (s : ℝ) ≤ 2 * G.card := by exact_mod_cast hGcard
    have hS : (1 - (pivot E).prob w none) / 2 ≤ ∑ i ∈ G, (pivot E).prob w (some i) := by
      refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < s)
      rw [hsum]
      nlinarith
    rw [← Finset.sum_mul] at hlow
    linarith

/-- **The raw charge**: `D √(s + 1) ≤ 2^34 √(κ + U_1)`. -/
theorem zcharge_le {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ} (E : Finset ℕ)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
    (hne : (pieceBase hB σ lo hi).Nonempty) (w : Fin N → Option (Fin (k + 1))) :
    rawCharge (zprep hB σ lo hi E).P (zprep hB σ lo hi E).vload w *
        Real.sqrt ((sourceCount 0 (subHost hB σ lo hi E) w : ℝ) + 1) ≤
      2 ^ 34 * Real.sqrt ((pieceBase hB σ lo hi).card +
        sourceVolume 1 (subHost hB σ lo hi E) w) := by
  have hN : hi + 1 ≤ N := by
    obtain ⟨z, hz⟩ := hne
    have := (mem_filter.mp hz).2
    omega
  have hsA : (activeElig E w).card = sourceCount 0 (subHost hB σ lo hi E) w :=
    card_activeElig hB σ hE w
  have hUeq : sourceVolume 1 (subHost hB σ lo hi E) w = ∑ i ∈ activeElig E w,
      ((outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ : ℕ) : ℝ) := by
    rw [sourceVolume_one_eq, ← map_activeElig hE w, Finset.sum_map]
    rfl
  have hU0 : 0 ≤ sourceVolume 1 (subHost hB σ lo hi E) w := Nat.cast_nonneg _
  have hcκ := card_eligCoords_le (N := N) hB σ hE
  have hAc : (activeElig E w).card ≤ (eligCoords (N := N) E).card :=
    card_le_card (filter_subset _ _)
  change rawCharge (zsampler hi E) (fun o _ => zvload hi E o) w * _ ≤ _
  rw [zcharge_eq, ← hsA]
  obtain ⟨s, hs⟩ : ∃ s, (activeElig E w).card = s := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (eligCoords (N := N) E).card = c := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, (pieceBase hB σ lo hi).card = κ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, sourceVolume 1 (subHost hB σ lo hi E) w = U := ⟨_, rfl⟩
  rw [hs, hc, hκ, hU]
  rw [hU] at hUeq hU0
  rw [hs, hc] at hAc
  rw [hc, hκ] at hcκ
  have hsκ : (s : ℝ) ≤ κ := by exact_mod_cast hAc.trans hcκ
  have hsq : 0 ≤ Real.sqrt ((s : ℝ) + 1) := Real.sqrt_nonneg _
  have hK0 : 0 ≤ Real.sqrt ((κ : ℝ) + U) := Real.sqrt_nonneg _
  have hc0 : 0 ≤ Real.sqrt (c : ℝ) := Real.sqrt_nonneg _
  have hcK : Real.sqrt (c : ℝ) ≤ Real.sqrt ((κ : ℝ) + U) := by
    have : (c : ℝ) ≤ κ := by exact_mod_cast hcκ
    exact Real.sqrt_le_sqrt (by linarith)
  have hp0nn := (pivot E).prob_nonneg w none
  -- the pivot search
  have h1 : (pivot E).cost w * Real.sqrt ((s : ℝ) + 1) ≤ 4096 * Real.sqrt c := by
    have h := pivot_cost_le E w
    rw [hs, hc] at h
    calc (pivot E).cost w * Real.sqrt ((s : ℝ) + 1)
        ≤ 4096 * Real.sqrt (c / ((s : ℝ) + 1)) * Real.sqrt ((s : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h hsq
      _ = 4096 * Real.sqrt c := by
        rw [mul_assoc, ← Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1),
          div_mul_cancel₀ _ (by positivity : (s : ℝ) + 1 ≠ 0)]
  -- EMPTY after the pivot search
  have h2 : (pivot E).prob w none * Real.sqrt ((s : ℝ) + 1) ≤ 1 := by
    rcases (activeElig E w).eq_empty_or_nonempty with h0 | hpos
    · have hs0 : s = 0 := by rw [← hs, h0, card_empty]
      rw [hs0, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
      exact (pivot E).prob_le_one w none
    · have h := pivot_prob_none_le E w hpos
      rw [hs, le_div_iff₀ (by positivity)] at h
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs ▸ Finset.card_pos.mpr hpos
      have ht : Real.sqrt ((s : ℝ) + 1) ≤ (s : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have ht' : (s : ℝ) + 1 ≤ 6561 * ((s : ℝ) + 1) ^ 2 := by nlinarith
      have e1 := mul_le_mul_of_nonneg_left ht hp0nn
      have e2 := mul_le_mul_of_nonneg_left ht' hp0nn
      linarith
  -- the charges after the pivot
  have h3 : (∑ i, (pivot E).prob w (some i) * afterCharge hi E i w) *
      Real.sqrt ((s : ℝ) + 1) ≤ 2 ^ 28 * Real.sqrt ((κ : ℝ) + U) := by
    rcases (activeElig E w).eq_empty_or_nonempty with h0 | hpos
    · have hz : ∑ i, (pivot E).prob w (some i) * afterCharge hi E i w = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [pivot_prob_some_of_not E w i (by rw [h0]; exact Finset.notMem_empty i), zero_mul]
      rw [hz, zero_mul]
      positivity
    · have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs ▸ Finset.card_pos.mpr hpos
      set T := ∑ i ∈ activeElig E w,
        Real.sqrt (((outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ : ℕ) : ℝ) + 1) with hT
      have hsum : (s : ℝ) * ∑ i, (pivot E).prob w (some i) * afterCharge hi E i w ≤
          2 ^ 27 * T := by
        rw [← Finset.sum_subset (subset_univ (activeElig E w)) fun i _ hmem => by
          rw [pivot_prob_some_of_not E w i hmem, zero_mul], Finset.mul_sum, hT, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hmem => ?_
        obtain ⟨h1, h2, -, h4⟩ := mem_activeElig hE hmem
        have hpi : (s : ℝ) * (pivot E).prob w (some i) ≤ 1 := by
          rw [← hs, pivot_prob_some E w i hmem]
          linarith
        have hpi0 : 0 ≤ (s : ℝ) * (pivot E).prob w (some i) :=
          mul_nonneg (Nat.cast_nonneg _) ((pivot E).prob_nonneg w _)
        calc (s : ℝ) * ((pivot E).prob w (some i) * afterCharge hi E i w)
            = ((s : ℝ) * (pivot E).prob w (some i)) * afterCharge hi E i w := by ring
          _ ≤ ((s : ℝ) * (pivot E).prob w (some i)) * (2 ^ 27 *
              Real.sqrt (((outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (afterCharge_le E w h1 h2.le hN h4) hpi0
          _ ≤ 1 * (2 ^ 27 *
              Real.sqrt (((outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hpi (by positivity)
          _ = _ := one_mul _
      have hCS : T ^ 2 ≤ s * (U + s) := by
        have h := sq_sum_le_card_mul_sum_sq (s := activeElig E w) (f := fun i =>
          Real.sqrt (((outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ : ℕ) : ℝ) + 1))
        rw [hs] at h
        refine h.trans (le_of_eq ?_)
        rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity), Finset.sum_add_distrib,
          ← hUeq, sum_const, hs, nsmul_eq_mul, mul_one]
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
      have hTs : T * Real.sqrt ((s : ℝ) + 1) ≤ 2 * s * Real.sqrt ((κ : ℝ) + U) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have e1 : T ^ 2 * ((s : ℝ) + 1) ≤ s * (U + s) * ((s : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hCS (by positivity)
        have e2 : (s : ℝ) * (U + s) * ((s : ℝ) + 1) ≤ s * ((κ : ℝ) + U) * (2 * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
            (by positivity) (by positivity)
        nlinarith
      refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < s)
      calc (s : ℝ) * ((∑ i, (pivot E).prob w (some i) * afterCharge hi E i w) *
            Real.sqrt ((s : ℝ) + 1))
          = ((s : ℝ) * ∑ i, (pivot E).prob w (some i) * afterCharge hi E i w) *
            Real.sqrt ((s : ℝ) + 1) := by ring
        _ ≤ (2 ^ 27 * T) * Real.sqrt ((s : ℝ) + 1) := mul_le_mul_of_nonneg_right hsum hsq
        _ = 2 ^ 27 * (T * Real.sqrt ((s : ℝ) + 1)) := by ring
        _ ≤ 2 ^ 27 * (2 * s * Real.sqrt ((κ : ℝ) + U)) :=
          mul_le_mul_of_nonneg_left hTs (by positivity)
        _ = s * (2 ^ 28 * Real.sqrt ((κ : ℝ) + U)) := by ring
  have h2' := mul_le_mul_of_nonneg_left h2 hc0
  linarith

end MonoidProduct.Jones.LevelOne
