/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CollectSearch
import MonoidProduct.Jones.PieceAssembly
import MonoidProduct.Jones.CrossingReconstruction
import MonoidProduct.Jones.QuotientExactValidity
import MonoidProduct.Jones.RankQuotientFinder

/-!
# A bounded number of ideal events (`jt:bounded-count`)

`square-root-products-and-optimization.tex`, Lemma `jt:bounded-count`: if complete product in
`M / I` has a root-cost algorithm, then for every fixed `m₀` a root-cost procedure distinguishes
fewer than `m₀` minimal `I` intervals from at least `m₀`, and in the former case also returns the
complete product in `M`.

Here `M` is a finite monoid, `φ : M →* Q` a quotient onto a finite monoid with zero with a lift of
nonzero values (`NonzeroLift`), and the algorithm for `M / I` is a verified product family
`WordFamily (φ ∘ letter)` on the physical letters.

* `boundedCountTarget φ letter m₀ x`: `some (x₁ ⋯ x_N)` if the word has fewer than `m₀` minimal
  zero intervals, `none` otherwise.
* `boundedCount`: at most `m₀` first-interval searches, each restarted just after the last start
  found (`collect`); after an absence, the word is split at the starts of the minimal intervals
  found (`splitStarts`) and the pieces' lifted quotient products and the split letters are
  multiplied in physical order (`assemble`).  Each piece contains no minimal interval, so its
  quotient product is nonzero (`product_ne_zero_of_avoids`).
* `boundedCount_correct`: error at most `(1/8)^(depth+1)` on every input.  `boundedCount_cost`:
  expected cost at most `35 (m₀ + 1)(m₀ + 18)(C + 1)(depth + 1) √N` on every input.
  `boundedCountFamily` packages both.
* `boundedCount_hasDual`, `boundedCountValid_hasDual`: total exact duals of root cost for the
  output, and for comparing it with any proposed label ("a total bounded-error validity test at
  the same root cost").
* `RankFinder.boundedCountTarget_rank`: for the concrete Jones rank quotient the minimal zero
  intervals are the rank-minimal intervals.

Departures from the manuscript's proof, with the same statement: the word is split at the
starts of the minimal intervals only (the manuscript also splits at their last positions; any
window avoiding all starts already contains no minimal interval), and each piece is charged
`C (depth + 1) √N`, which suffices for an `O_{M, m₀}(√N)` bound, instead of Cauchy–Schwarz over the
piece lengths.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

variable {S Q M : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  [Monoid M] [Fintype M] [DecidableEq M]

/-- The split positions: the starts below `n` of the collected intervals, increasing, at most
`m₀ - 1` of them. -/
noncomputable def splitStarts {n : ℕ} (m₀ : ℕ) (T : Finset (BoundaryPair n)) : List ℕ :=
  (((T.image fun e => e.1.val).filter (· < n)).sort).take (m₀ - 1)

/-- **The bounded-count target**: the product of the word if it has fewer than `m₀` minimal zero
intervals, `none` otherwise. -/
noncomputable def boundedCountTarget (φ : M →* Q) (letter : S → M) (m₀ : ℕ) {n : ℕ}
    (x : Fin n → S) : Option M :=
  if (minimalSet (φ ∘ letter) x 0).card < m₀ then some (MonoidProduct.wordProd letter x)
  else none

/-- **The bounded-count procedure.** -/
noncomputable def boundedCount (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : WordFamily (φ ∘ letter)) (m₀ n depth : ℕ) : Preparation (Fin n) S (Option M) :=
  (collect F.toBlocks (depth + m₀ + 2) m₀ 0).bind fun r =>
    match r with
    | none => Preparation.pure none
    | some T =>
      (assemble φ L letter F.toBlocks (depth + m₀ + 2) 0 (splitStarts m₀ T)).relabel some

/-- The cost coefficient of the bounded-count procedure. -/
noncomputable def boundedCountCoefficient (m₀ : ℕ) (C : ℝ) : ℝ :=
  35 * (m₀ + 1) * (m₀ + 18) * (C + 1)

/-- The two error terms fit in `(1/8)^(depth+1)`. -/
private theorem error_le (m₀ depth : ℕ) :
    (m₀ : ℝ) * (5 * (1 / 8 : ℝ) ^ (depth + m₀ + 2 + 3)) +
      m₀ * (1 / 8 : ℝ) ^ (depth + m₀ + 2 + 1) ≤ (1 / 8 : ℝ) ^ (depth + 1) := by
  have hm : (m₀ : ℝ) ≤ 8 ^ m₀ := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
  have h8 : (0 : ℝ) < 8 ^ m₀ := by positivity
  have hq : (m₀ : ℝ) * (1 / 8 : ℝ) ^ m₀ ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one h8]
    exact hm
  have e1 : (1 / 8 : ℝ) ^ (depth + m₀ + 2 + 3) =
      (1 / 8 : ℝ) ^ (depth + 1) * (1 / 8 : ℝ) ^ m₀ * (1 / 8 : ℝ) ^ 4 := by ring
  have e2 : (1 / 8 : ℝ) ^ (depth + m₀ + 2 + 1) =
      (1 / 8 : ℝ) ^ (depth + 1) * (1 / 8 : ℝ) ^ m₀ * (1 / 8 : ℝ) ^ 2 := by ring
  rw [e1, e2]
  have hp : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (depth + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hq hp]

/-- The split positions of the complete set of minimal intervals. -/
private theorem splitStarts_spec {n : ℕ} {m₀ : ℕ} {letter : S → Q} {x : Fin n → S}
    (hcard : (minimalSet letter x 0).card < m₀) :
    let E := splitStarts m₀ (minimalSet letter x 0)
    E.Pairwise (· < ·) ∧ (∀ e ∈ E, e < n) ∧ E.length + 1 ≤ m₀ ∧
      ∀ e ∈ minimalSet letter x 0, e.1.val ∈ E := by
  intro E
  have hlen : (((minimalSet letter x 0).image fun e => e.1.val).filter (· < n)).sort.length
      < m₀ := by
    rw [Finset.length_sort]
    exact (Finset.card_filter_le _ _).trans_lt (Finset.card_image_le.trans_lt hcard)
  have hE : E = (((minimalSet letter x 0).image fun e => e.1.val).filter (· < n)).sort :=
    List.take_of_length_le (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hE]
    exact (Finset.sortedLT_sort _).pairwise
  · intro e he
    rw [hE, Finset.mem_sort, Finset.mem_filter] at he
    exact he.2
  · rw [hE]
    omega
  · intro e he
    rw [hE, Finset.mem_sort, Finset.mem_filter]
    have hm := (mem_minimalSet.mp he).2
    exact ⟨Finset.mem_image_of_mem _ he, hm.lt.trans_le (Nat.lt_succ_iff.mp e.2.isLt)⟩

/-- The number of split positions is at most `m₀ - 1`, and zero for the empty word. -/
private theorem splitStarts_length_le {n : ℕ} (m₀ : ℕ) (T : Finset (BoundaryPair n)) :
    ((splitStarts m₀ T).length : ℝ) ≤ m₀ * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : splitStarts m₀ T = [] := by
      unfold splitStarts
      have hf : ((T.image fun e => e.1.val).filter (· < 0)) = ∅ :=
        Finset.filter_false_of_mem fun _ _ => Nat.not_lt_zero _
      rw [hf, Finset.sort_empty, List.take_nil]
    simp [h0]
  · have hs : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hl : (splitStarts m₀ T).length ≤ m₀ := (List.length_take_le _ _).trans (by omega)
    calc ((splitStarts m₀ T).length : ℝ) ≤ m₀ := by exact_mod_cast hl
      _ ≤ m₀ * Real.sqrt n := le_mul_of_one_le_right (Nat.cast_nonneg _) hs

/-- **Correctness of the bounded count**: error at most `(1/8)^(depth+1)` on every input. -/
theorem boundedCount_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : WordFamily (φ ∘ letter)) (m₀ n depth : ℕ) (x : Fin n → S) :
    1 - (1 / 8 : ℝ) ^ (depth + 1) ≤
      (boundedCount φ L letter F m₀ n depth).prob x (boundedCountTarget φ letter m₀ x) := by
  set d' := depth + m₀ + 2
  have hcol := collect_correct F.toBlocks d' m₀ 0 x
  let cont : Option (Finset (BoundaryPair n)) → Preparation (Fin n) S (Option M) := fun r =>
    match r with
    | none => Preparation.pure none
    | some T =>
      (assemble φ L letter F.toBlocks d' 0 (splitStarts m₀ T)).relabel some
  have hδ : (0 : ℝ) ≤ m₀ * (1 / 8 : ℝ) ^ (d' + 1) := by positivity
  have hcont : 1 - m₀ * (1 / 8 : ℝ) ^ (d' + 1) ≤
      (cont (collectSpec (φ ∘ letter) x m₀ 0)).prob x (boundedCountTarget φ letter m₀ x) := by
    rw [collectSpec_eq]
    unfold boundedCountTarget
    split_ifs with hcard
    · obtain ⟨hsort, hn, hlen, hall⟩ := splitStarts_spec (letter := φ ∘ letter) (x := x) hcard
      have ha := assemble_correct φ L letter F.toBlocks d' x
        (splitStarts m₀ (minimalSet (φ ∘ letter) x 0)) 0 hsort (fun _ _ => Nat.zero_le _) hn
        (Nat.zero_le n) (fun u v _ _ hv hav => product_ne_zero_of_avoids hv
          fun e he => hav _ (hall e he))
      have hr := relabel_prob_ge (assemble φ L letter F.toBlocks d' 0
        (splitStarts m₀ (minimalSet (φ ∘ letter) x 0))) some x (winProd letter x 0 n)
      have hl : ((splitStarts m₀ (minimalSet (φ ∘ letter) x 0)).length + 1 : ℝ) ≤ m₀ := by
        exact_mod_cast hlen
      have hp : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (d' + 1) := by positivity
      change 1 - m₀ * (1 / 8 : ℝ) ^ (d' + 1) ≤
        ((assemble φ L letter F.toBlocks d' 0
          (splitStarts m₀ (minimalSet (φ ∘ letter) x 0))).relabel some).prob x
          (some (winProd letter x 0 n))
      nlinarith [mul_le_mul_of_nonneg_right hl hp]
    · change 1 - m₀ * (1 / 8 : ℝ) ^ (d' + 1) ≤ (Preparation.pure none).prob x none
      rw [pure_prob, ite_eq_left rfl]
      linarith
  have h := bind_correct_of_label (collect F.toBlocks d' m₀ 0) cont x
    (collectSpec (φ ∘ letter) x m₀ 0) (boundedCountTarget φ letter m₀ x) hδ hcol hcont
  have he := error_le m₀ depth
  change 1 - (1 / 8 : ℝ) ^ (depth + 1) ≤
    ((collect F.toBlocks d' m₀ 0).bind cont).prob x (boundedCountTarget φ letter m₀ x)
  linarith

/-- **Cost of the bounded count**: the expected cost on every input, an average over all
branches with the erroneous ones included.  It does not cap individual executions; a fixed query
cap comes from extracting an algorithm from the exact dual `boundedCount_hasDual`. -/
theorem boundedCount_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : WordFamily (φ ∘ letter)) (m₀ n depth : ℕ) (x : Fin n → S) :
    (boundedCount φ L letter F m₀ n depth).cost x ≤
      boundedCountCoefficient m₀ F.coefficient * (depth + 1) * Real.sqrt n := by
  set d' := depth + m₀ + 2
  have hC : 0 ≤ F.coefficient := F.nonneg
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hcol := collect_cost F.toBlocks d' m₀ 0 x
  have hcont : ∀ r : Option (Finset (BoundaryPair n)),
      (match r with
        | none => Preparation.pure none
        | some T => (assemble φ L letter F.toBlocks d' 0 (splitStarts m₀ T)).relabel some :
        Preparation (Fin n) S (Option M)).cost x ≤
        (m₀ + 1) * (F.coefficient * (d' + 1) * Real.sqrt n) + m₀ * Real.sqrt n := by
    rintro (_ | T)
    · change (0 : ℝ) ≤ _
      positivity
    · change (assemble φ L letter F.toBlocks d' 0 (splitStarts m₀ T)).cost x ≤ _
      have ha := assemble_cost φ L letter F.toBlocks d' x (splitStarts m₀ T) 0
      have hl := splitStarts_length_le m₀ T
      have hl' : ((splitStarts m₀ T).length : ℝ) + 1 ≤ m₀ + 1 := by
        have h1 : (splitStarts m₀ T).length ≤ m₀ :=
          (List.length_take_le _ _).trans (Nat.sub_le _ _)
        have h2 : ((splitStarts m₀ T).length : ℝ) ≤ m₀ := by exact_mod_cast h1
        linarith
      have hb : (0 : ℝ) ≤ F.coefficient * (d' + 1) * Real.sqrt n := by positivity
      change _ ≤ (_ + 1) * (F.coefficient * _ * _) + _ at ha
      nlinarith [mul_le_mul_of_nonneg_right hl' hb]
  have htot := bind_cost_le _ _ x hcol hcont
  change _ ≤ (m₀ : ℝ) * (33 * F.coefficient * _ * _) + _ at htot
  have hm : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ depth := Nat.cast_nonneg _
  have hd1 : (d' : ℝ) + 16 ≤ (m₀ + 18) * (depth + 1) := by
    simp only [d']
    push_cast
    nlinarith
  have hd2 : (d' : ℝ) + 1 ≤ (m₀ + 18) * (depth + 1) := by linarith
  have hD : (0 : ℝ) ≤ (depth + 1) * Real.sqrt n := by positivity
  have t1 := mul_le_mul_of_nonneg_left hd1
    (show (0 : ℝ) ≤ m₀ * 33 * F.coefficient * Real.sqrt n by positivity)
  have t2 := mul_le_mul_of_nonneg_left hd2
    (show (0 : ℝ) ≤ (m₀ + 1) * F.coefficient * Real.sqrt n by positivity)
  have t3 : (m₀ : ℝ) * Real.sqrt n ≤ m₀ * ((depth + 1) * Real.sqrt n) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs (by linarith)) hm
  change (collect F.toBlocks d' m₀ 0 |>.bind _).cost x ≤ _
  unfold boundedCountCoefficient
  have hp1 : (0 : ℝ) ≤ F.coefficient * (m₀ + 18) * ((depth + 1) * Real.sqrt n) := by positivity
  have hp2 : (0 : ℝ) ≤ (m₀ + 1) * (m₀ + 18) * ((depth + 1) * Real.sqrt n) := by positivity
  nlinarith [mul_nonneg hm hp1, mul_nonneg hm hD]

/-- **The bounded count as a verified family.** -/
noncomputable def boundedCountFamily (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : WordFamily (φ ∘ letter)) (m₀ : ℕ) :
    OutputFamily (Option M) fun _ x => boundedCountTarget φ letter m₀ x where
  coefficient := boundedCountCoefficient m₀ F.coefficient
  nonneg := by
    have := F.nonneg
    unfold boundedCountCoefficient
    positivity
  trial n depth := boundedCount φ L letter F m₀ n depth
  cost n depth x := boundedCount_cost φ L letter F m₀ n depth x
  correct n depth x := boundedCount_correct φ L letter F m₀ n depth x

/-- The bounded-count output has a total exact dual of root cost. -/
theorem boundedCount_hasDual (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : WordFamily (φ ∘ letter)) (m₀ n : ℕ) :
    HasDual (fun x : Fin n → S => boundedCountTarget φ letter m₀ x)
      (80 * boundedCountCoefficient m₀ F.coefficient * Real.sqrt n) := by
  have h := hasDual_of_accuratePreparation (boundedCount φ L letter F m₀ n 1)
    (fun x => boundedCountTarget φ letter m₀ x)
    (fun x => le_trans (by norm_num) (boundedCount_correct φ L letter F m₀ n 1 x))
    (fun x => boundedCount_cost φ L letter F m₀ n 1 x)
  convert h using 1
  push_cast
  ring

/-- **Total validity of a proposed bounded-count label**, at the same root cost. -/
theorem boundedCountValid_hasDual (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : WordFamily (φ ∘ letter)) (m₀ n : ℕ) (o : Option M) :
    HasDual (outputValid (fun x : Fin n → S => boundedCountTarget φ letter m₀ x) o)
      (16 * boundedCountCoefficient m₀ F.coefficient * Real.sqrt n) := by
  have h := outputValid_hasDual (boundedCount φ L letter F m₀ n 1)
    (fun x => boundedCountTarget φ letter m₀ x)
    (fun x => le_trans (by norm_num) (boundedCount_correct φ L letter F m₀ n 1 x))
    (fun x => boundedCount_cost φ L letter F m₀ n 1 x) o
  convert h using 1
  push_cast
  ring

end MonoidProduct.Jones.QuotientSearch

namespace MonoidProduct.Jones.RankFinder

open Diagram QuotientSearch

variable {w p : ℕ} [Fact (w % 2 ≤ p)] [Fact (p < w)] {S : Type} [Fintype S] [DecidableEq S]

open Classical in
/-- For the concrete Jones rank quotient the minimal zero intervals are the rank-minimal
intervals: the bounded count counts rank-minimal intervals. -/
theorem boundedCountTarget_rank (letter : S → Diagram w) (m₀ : ℕ) {n : ℕ} (x : Fin n → S) :
    boundedCountTarget (rankProjection p) letter m₀ x =
      if (Finset.univ.filter fun e : BoundaryPair n =>
          RankMinimal p letter x e.1.val e.2.val).card < m₀ then
        some (MonoidProduct.wordProd letter x)
      else none := by
  unfold boundedCountTarget minimalSet
  rw [Finset.filter_congr fun e _ => by
    rw [minimal_iff_rankMinimal, and_iff_right (Nat.zero_le _)]]

/-- The bounded count of rank-minimal intervals from a family of the Jones rank quotient. -/
noncomputable def rankBoundedCountFamily (letter : S → Diagram w)
    (F : RankProductFamily (p := p) letter) (m₀ : ℕ) :
    OutputFamily (Option (Diagram w))
      fun _ x => boundedCountTarget (rankProjection p) letter m₀ x :=
  boundedCountFamily (rankProjection p) rankLift letter F m₀

end MonoidProduct.Jones.RankFinder
