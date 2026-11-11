import MonoidProduct.Tropical.Block.StreamReduction

set_option linter.style.header false

/-!
# Regression checks for the stream reduction

* `orderedObjective_eq_bot_of_lt`: with more streams than positions the
  feasible set is empty and the objective is `-∞`; `orderedObjective_zero`:
  with no stream it is `0`.
* `letterAt_neg`, `letterAt_length`, `window_zero_left`: positions outside the
  word, and the left end of the window at position `0`, read the sentinel.
* `strict_shift_example`: `alg:strict-shift` at concrete positions, for an
  empty gap and for a one-letter gap.
* `endpoint_self`, `endpoint_one_letter_gap`: for a one-letter gap the
  table entry at the gap's `R`- and `L`-labels, both read from that single
  letter, is the letter's own diagonal tuple.
* `clusters_example`: the selections at positions `2, 3, 7` form two clusters,
  `{2, 3}` (adjacent, shifted index `2`) and `{7}` (shifted index `5`).
-/

namespace MonoidProduct.BlockTriangular.StreamChecks

open QuantumQueryComplexity Finset Clusters

variable {cfg : BlockConfig}

/-- **The maximum of the empty feasible set is `-∞`.** -/
theorem orderedObjective_eq_bot_of_lt {t m : ℕ} (g : Fin t → Fin m → Trop) (h : m < t) :
    orderedObjective g = ⊥ := by
  refine le_antisymm (orderedObjective_le fun j hj => ?_) bot_le
  have := Fintype.card_le_of_injective j hj.injective
  simp only [Fintype.card_fin] at this
  omega

/-- With no stream the objective is the empty sum. -/
theorem orderedObjective_zero {m : ℕ} (g : Fin 0 → Fin m → Trop) : orderedObjective g = 0 := by
  refine le_antisymm (orderedObjective_le fun j _ => by simp) ?_
  have := le_orderedObjective g (j := Fin.elim0) (fun a => a.elim0)
  simpa using this

/-- Positions before the word read the sentinel. -/
theorem letterAt_neg {m : ℕ} (Z : Fin m → BlockLetter cfg) : letterAt Z (-1) = none := by
  unfold letterAt
  rw [dite_eq_right]
  omega

/-- Positions after the word read the sentinel. -/
theorem letterAt_length {m : ℕ} (Z : Fin m → BlockLetter cfg) : letterAt Z (m : ℤ) = none := by
  unfold letterAt
  rw [dite_eq_right]
  omega

/-- The left end of the window at position `0` lies before the word. -/
theorem window_zero_left {m : ℕ} (Z : Fin m → BlockLetter cfg) :
    window Z 0 ⟨0, by omega⟩ = none := by
  unfold window letterAt
  rw [dite_eq_right]
  have := cfg.k_pos
  push_cast
  omega

/-- **`alg:strict-shift` at concrete positions.**  For clusters of lengths `2`
and `1` starting at positions `4` and `6`, the gap is empty and the shifted
indices `4 - 0` and `6 - 2` are equal; starting the second cluster at `7`
instead leaves a one-letter gap and the shifted indices `4 < 5`. -/
theorem strict_shift_example (p : Pattern cfg) (h0 : p.clen 0 = 2) :
    ¬ ((4 : ℤ) + p.clen 0 < 6) ∧ ((4 : ℤ) + p.clen 0 < 7) ∧
      ((4 : ℤ) - p.cstart 0 < 7 - p.cstart 1) := by
  have h1 : p.cstart 1 = 2 := by rw [p.cstart_succ, h0]; simp [Pattern.cstart]
  have h00 : p.cstart 0 = 0 := by simp [Pattern.cstart]
  rw [h0, h1, h00]
  norm_num

/-- The table entry at an element's own labels is the element. -/
theorem endpoint_self {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
    {a x : M} (hx : twoIdeal x = twoIdeal a) : endpoint a (rightIdeal x) (leftIdeal x) = some x :=
  endpoint_eq_some_iff.2 ⟨hx, rfl, rfl⟩

/-- **A one-letter gap**: when the gap after a cluster is the single letter at
position `i`, its `R`-label test and its `L`-label test are both made on that
letter, and the table returns that letter's diagonal tuple. -/
theorem endpoint_one_letter_gap {a : cfg.Diag} {m : ℕ} (Z : Fin m → BlockLetter cfg)
    (hlet : ∀ i, twoIdeal (BlockLetter.diagHom (Z i)) = twoIdeal a)
    (htot : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a) {i : ℕ} (hi : i < m) :
    endpoint a (rightIdeal (BlockLetter.diagHom (padAt Z i)))
        (leftIdeal (BlockLetter.diagHom (padAt Z (i + 1 - 1))))
      = some (BlockLetter.diagHom (padAt Z i)) := by
  rw [endpoint_interval Z hlet htot (Nat.lt_succ_self i) hi, rangeProd_succ_self]

/-- The positions `2, 3, 7`. -/
def sel : ℕ → ℕ := fun q => if q = 0 then 2 else if q = 1 then 3 else 7

lemma isSel_sel : IsSel 3 sel := by
  intro q hq
  have hq' : q < 2 := by omega
  interval_cases q <;> simp [sel]

lemma vals_sel : vals 3 sel = {2, 5} := by decide

lemma ncl_sel : ncl 3 sel = 2 := by
  rw [ncl, vals_sel]
  rfl

lemma cval_sel : cval 3 sel 0 = 2 ∧ cval 3 sel 1 = 5 := by
  have h0 := cval_mem (u := 3) (c := sel) (r := 0) (by rw [ncl_sel]; omega)
  have h1 := cval_mem (u := 3) (c := sel) (r := 1) (by rw [ncl_sel]; omega)
  have hlt := cval_lt_cval (u := 3) (c := sel) (r := 0) (r' := 1) (by omega)
    (by rw [ncl_sel]; omega)
  rw [vals_sel] at h0 h1
  simp only [mem_insert, mem_singleton] at h0 h1
  omega

/-- **Two clusters**: the adjacent selections `2, 3` share the shifted index
`2` and form cluster `0` (selection indices `[0, 2)`); the selection `7` has
shifted index `5` and forms cluster `1` (selection index `2`). -/
theorem clusters_example :
    ncl 3 sel = 2 ∧ Clusters.clen 3 sel 0 = 2 ∧ Clusters.clen 3 sel 1 = 1 ∧
      Clusters.cstart 3 sel 1 = 2 := by
  obtain ⟨h0, h1⟩ := cval_sel
  refine ⟨ncl_sel, ?_, ?_, ?_⟩
  · rw [Clusters.clen, fiber, h0]
    decide
  · rw [Clusters.clen, fiber, h1]
    decide
  · rw [Clusters.cstart, below, h1]
    decide

end MonoidProduct.BlockTriangular.StreamChecks
