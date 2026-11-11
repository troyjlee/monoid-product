import MonoidProduct.Tropical.LocalQueryCanonical
import MonoidProduct.Stock.OptimizationRoot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Missing-aware ordered two-stream optimization

Independent tropical streams are reduced to actual stock optimization by a
lexicographic color tag. Each date contributes its blue slot before its red
slot. Finite blue prices have tag `1`, finite red prices tag `-1`, and missing
slots tag `0`. Gains with tag `2` are exactly the desired strict ordered pairs.
The remaining coordinates retain their value, earliest two positions, and raw
first weight. This is a genuine reduction, not identification of independent
streams with one untagged price stream. All costs charge repeated physical
addresses through shared-input composition.
-/

namespace MonoidProduct.Tropical.WidthThree

open QuantumQueryComplexity
open MonoidProduct.Stock.Optimization
open MonoidProduct.Stock.ThresholdReduction
open MonoidProduct.ColoredInversion

/-- The ordered pair score: total weight, reverse first and second positions,
and the raw first weight. The raw second weight is total minus first weight. -/
abbrev PairScore := ℝ ×ₗ (ℤ ×ₗ (ℤ ×ₗ ℝ))

/-- A leading color tag separates authentic ordered pairs from all other trades. -/
abbrev TaggedPrice := ℤ ×ₗ PairScore

/-- Score of a finite ordered pair. Later positions lose every equal-value tie. -/
def pairScore {m : ℕ} (i j : Fin m) (a b : ℝ) : PairScore :=
  toLex (a + b, toLex (-(i.val : ℤ), toLex (-(j.val : ℤ), a)))

/-- A finite first-stream value becomes a red price; a missing value is idle. -/
noncomputable def redPrice {m : ℕ} (i : Fin m) : Trop → TaggedPrice
  | ⊥ => 0
  | (a : ℝ) => toLex (-1, toLex (-a, toLex ((i.val : ℤ), toLex (0, -a))))

/-- A finite second-stream value becomes a blue price; a missing value is idle. -/
noncomputable def bluePrice {m : ℕ} (i : Fin m) : Trop → TaggedPrice
  | ⊥ => 0
  | (b : ℝ) => toLex (1, toLex (b, toLex (0, toLex (-(i.val : ℤ), 0))))

/-- The expanded price word places blue before red at each physical date. -/
noncomputable def priceWord {m : ℕ} (a b : Fin m → Trop) : Fin (2 * m) → TaggedPrice :=
  fun k => if k.val % 2 = 0 then bluePrice (recordDate k) (b (recordDate k))
    else redPrice (recordDate k) (a (recordDate k))

/-- Red slots occur second at each date. -/
theorem priceWord_red {m : ℕ} (a b : Fin m → Trop) (i : Fin m) :
    priceWord a b (recordSlot i true) = redPrice i (a i) := by
  simp only [priceWord, recordDate_slot]
  have hm : (recordSlot i true).val % 2 ≠ 0 := by simp [recordSlot]
  simp [hm]

/-- Blue slots occur first at each date. -/
theorem priceWord_blue {m : ℕ} (a b : Fin m → Trop) (i : Fin m) :
    priceWord a b (recordSlot i false) = bluePrice i (b i) := by
  simp [priceWord, recordSlot, recordDate]

/-- A red slot precedes a blue slot exactly at strictly increasing dates. -/
theorem redSlot_lt_blueSlot_iff {m : ℕ} (i j : Fin m) :
    recordSlot i true < recordSlot j false ↔ i < j := by
  simp only [Fin.lt_def, recordSlot, Bool.false_eq_true, ite_false, ite_true]
  omega

/-- An authentic red-to-blue gain retains precisely the desired ordered score. -/
theorem blue_sub_red {m : ℕ} (i j : Fin m) (a b : ℝ) :
    bluePrice j (b : Trop) - redPrice i (a : Trop) = toLex (2, pairScore i j a b) := by
  change toLex ((1 : ℤ) - (-1), toLex (b - (-a),
    toLex (0 - (i.val : ℤ), toLex (-(j.val : ℤ) - 0, 0 - (-a))))) = _
  simp [pairScore, add_comm]

/-- Every encoded price has its leading tag between `-1` and `1`. -/
theorem priceWord_tag_bounds {m : ℕ} (a b : Fin m → Trop) (k : Fin (2 * m)) :
    -1 ≤ (ofLex (priceWord a b k)).1 ∧ (ofLex (priceWord a b k)).1 ≤ 1 := by
  unfold priceWord
  split_ifs
  · cases b (recordDate k) using WithBot.recBotCoe <;> norm_num [bluePrice]
  · cases a (recordDate k) using WithBot.recBotCoe <;> norm_num [redPrice]

/-- The negative extreme tag occurs exactly at a finite red slot. -/
theorem priceWord_tag_eq_neg_one_iff {m : ℕ} (a b : Fin m → Trop)
    (k : Fin (2 * m)) : (ofLex (priceWord a b k)).1 = -1 ↔
      ∃ i : Fin m, k = recordSlot i true ∧ ∃ v : ℝ, a i = (v : Trop) := by
  constructor
  · intro h
    have hk : k.val % 2 ≠ 0 := by
      intro hk
      cases hv : b (recordDate k) using WithBot.recBotCoe <;>
        norm_num [priceWord, hk, hv, bluePrice] at h
    refine ⟨recordDate k, ?_, ?_⟩
    · apply Fin.ext
      simp only [recordSlot, ite_true, recordDate]
      omega
    · cases hv : a (recordDate k) using WithBot.recBotCoe with
      | bot => norm_num [priceWord, hk, hv, redPrice] at h
      | coe v => exact ⟨v, rfl⟩
  · rintro ⟨i, rfl, v, hv⟩
    rw [priceWord_red, hv]
    rfl

/-- The positive extreme tag occurs exactly at a finite blue slot. -/
theorem priceWord_tag_eq_one_iff {m : ℕ} (a b : Fin m → Trop)
    (k : Fin (2 * m)) : (ofLex (priceWord a b k)).1 = 1 ↔
      ∃ i : Fin m, k = recordSlot i false ∧ ∃ v : ℝ, b i = (v : Trop) := by
  constructor
  · intro h
    have hk : k.val % 2 = 0 := by
      by_contra hk
      cases hv : a (recordDate k) using WithBot.recBotCoe <;>
        norm_num [priceWord, hk, hv, redPrice] at h
    refine ⟨recordDate k, ?_, ?_⟩
    · apply Fin.ext
      simp only [recordSlot, Bool.false_eq_true, ite_false, recordDate]
      omega
    · cases hv : b (recordDate k) using WithBot.recBotCoe with
      | bot => norm_num [priceWord, hk, hv, bluePrice] at h
      | coe v => exact ⟨v, rfl⟩
  · rintro ⟨i, rfl, v, hv⟩
    rw [priceWord_blue, hv]
    rfl

/-- A gain with maximal color tag is exactly one finite ordered two-stream pair.
This excludes same-date, missing, same-color, and backwards-color trades. -/
theorem gain_tag_two_iff {m : ℕ} (a b : Fin m → Trop) (p : Trade (2 * m)) :
    (ofLex (priceWord a b p.val.2 - priceWord a b p.val.1)).1 = 2 ↔
      ∃ i j : Fin m, i < j ∧ p.val.1 = recordSlot i true ∧
        p.val.2 = recordSlot j false ∧ ∃ u v : ℝ, a i = (u : Trop) ∧ b j = (v : Trop) := by
  constructor
  · intro h
    have h₁ := priceWord_tag_bounds a b p.val.1
    have h₂ := priceWord_tag_bounds a b p.val.2
    change (ofLex (priceWord a b p.val.2)).1 - (ofLex (priceWord a b p.val.1)).1 = 2 at h
    obtain ⟨i, hi, u, hu⟩ := (priceWord_tag_eq_neg_one_iff a b p.val.1).mp (by omega)
    obtain ⟨j, hj, v, hv⟩ := (priceWord_tag_eq_one_iff a b p.val.2).mp (by omega)
    refine ⟨i, j, ?_, hi, hj, u, v, hu, hv⟩
    apply (redSlot_lt_blueSlot_iff i j).mp
    simpa [← hi, ← hj] using p.property
  · rintro ⟨i, j, _, hi, hj, u, v, hu, hv⟩
    rw [hi, hj, priceWord_blue, priceWord_red, hu, hv, blue_sub_red]
    rfl

/-- A candidate record is missing unless its positions are strictly ordered
and both transition weights are finite. -/
noncomputable def pairRecord {m : ℕ} (i j : Fin m) : Trop → Trop → WithBot PairScore
  | ⊥, _ => ⊥
  | _, ⊥ => ⊥
  | (u : ℝ), (v : ℝ) => if i < j then (pairScore i j u v : WithBot PairScore) else ⊥

/-- Full canonical two-transition output, including value, earliest positions,
and both raw weights (the second is recovered by subtraction). -/
noncomputable def canonicalPairRecord {m : ℕ} (a b : Fin m → Trop) : WithBot PairScore :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => pairRecord i j (a i) (b j)

/-- A candidate is below the canonical supremum. -/
theorem pairRecord_le {m : ℕ} (a b : Fin m → Trop) (i j : Fin m) :
    pairRecord i j (a i) (b j) ≤ canonicalPairRecord a b := by
  exact (Finset.le_sup (f := fun j => pairRecord i j (a i) (b j)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => pairRecord i j (a i) (b j))
      (Finset.mem_univ i))

/-- Erase inadmissible stock gains, retaining only maximal-tag genuine pairs. -/
noncomputable def maskGain (g : TaggedPrice) : WithBot PairScore :=
  if (ofLex g).1 = 2 then ((ofLex g).2 : WithBot PairScore) else ⊥

/-- The actual strict stock optimum on the expanded missing-aware price word. -/
noncomputable def bestGain {m : ℕ} (hm : 0 < m) (a b : Fin m → Trop) : TaggedPrice := by
  let := trade_nonempty (show 2 ≤ 2 * m by omega)
  exact maxFun fun p : Trade (2 * m) => priceWord a b p.val.2 - priceWord a b p.val.1

/-- Every genuine or spurious trade is bounded by the actual stock optimum. -/
theorem gain_le_bestGain {m : ℕ} (hm : 0 < m) (a b : Fin m → Trop)
    (p : Trade (2 * m)) : priceWord a b p.val.2 - priceWord a b p.val.1 ≤ bestGain hm a b := by
  let := trade_nonempty (show 2 ≤ 2 * m by omega)
  exact le_maxFun (fun q : Trade (2 * m) => priceWord a b q.val.2 - priceWord a b q.val.1) p

/-- The stock optimum is attained even if there is no genuine two-stream pair. -/
theorem bestGain_attained {m : ℕ} (hm : 0 < m) (a b : Fin m → Trop) :
    ∃ p : Trade (2 * m), priceWord a b p.val.2 - priceWord a b p.val.1 = bestGain hm a b := by
  let := trade_nonempty (show 2 ≤ 2 * m by omega)
  exact exists_eq_maxFun (fun q : Trade (2 * m) => priceWord a b q.val.2 - priceWord a b q.val.1)

/-- No stock gain can have a leading tag greater than two. -/
theorem bestGain_tag_le_two {m : ℕ} (hm : 0 < m) (a b : Fin m → Trop) :
    (ofLex (bestGain hm a b)).1 ≤ 2 := by
  obtain ⟨p, hp⟩ := bestGain_attained hm a b
  rw [← hp]
  change (ofLex (priceWord a b p.val.2)).1 - (ofLex (priceWord a b p.val.1)).1 ≤ 2
  have h₁ := priceWord_tag_bounds a b p.val.1
  have h₂ := priceWord_tag_bounds a b p.val.2
  omega

/-- Every finite ordered-pair score is below the genuine part of the optimum. -/
theorem pairScore_le_maskGain {m : ℕ} (hm : 0 < m) (a b : Fin m → Trop)
    (i j : Fin m) (hij : i < j) (u v : ℝ) (hu : a i = (u : Trop)) (hv : b j = (v : Trop)) :
    (pairScore i j u v : WithBot PairScore) ≤ maskGain (bestGain hm a b) := by
  have hg := gain_le_bestGain hm a b
    ⟨(recordSlot i true, recordSlot j false), (redSlot_lt_blueSlot_iff i j).mpr hij⟩
  simp only [priceWord_blue, priceWord_red, hu, hv, blue_sub_red] at hg
  have ht : (ofLex (bestGain hm a b)).1 = 2 := le_antisymm
    (bestGain_tag_le_two hm a b) (Prod.Lex.monotone_fst _ _ hg)
  have hs : pairScore i j u v ≤ (ofLex (bestGain hm a b)).2 := by
    have h := (Prod.Lex.toLex_le_toLex').mp hg
    exact h.2 ht.symm
  simpa [maskGain, ht] using hs

/-- Exact reduction from missing-aware canonical pair optimization to tagged
stock optimization. No scalar optimizer is assumed by this identity. -/
theorem canonicalPairRecord_eq_maskGain {m : ℕ} (hm : 0 < m) (a b : Fin m → Trop) :
    canonicalPairRecord a b = maskGain (bestGain hm a b) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    cases hu : a i using WithBot.recBotCoe with
    | bot => simp [pairRecord]
    | coe u =>
      cases hv : b j using WithBot.recBotCoe with
      | bot => simp [pairRecord]
      | coe v =>
        by_cases hij : i < j
        · simpa [pairRecord, hij] using pairScore_le_maskGain hm a b i j hij u v hu hv
        · simp [pairRecord, hij]
  · by_cases ht : (ofLex (bestGain hm a b)).1 = 2
    · obtain ⟨p, hp⟩ := bestGain_attained hm a b
      obtain ⟨i, j, hij, hi, hj, u, v, hu, hv⟩ :=
        (gain_tag_two_iff a b p).mp (by rw [hp]; exact ht)
      have he : bestGain hm a b = toLex (2, pairScore i j u v) := by
        rw [← hp, hi, hj, priceWord_blue, priceWord_red, hu, hv, blue_sub_red]
      simpa [maskGain, he, pairRecord, hu, hv, hij] using pairRecord_le a b i j
    · simp [maskGain, ht]

end MonoidProduct.Tropical.WidthThree
