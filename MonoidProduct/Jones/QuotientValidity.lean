/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientFinder

/-!
# Total physical minimal-interval verification

Three lower-quotient products decide endpoint minimality on every input,
including incorrect interval labels. Costs are expected preparation costs,
uniform over all input words and all measured intermediate outcomes.
-/

namespace MonoidProduct.Jones.QuotientSearch
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
attribute [local instance] Classical.propDecidable

variable {S Q : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  {letter : S → Q}

/-- Endpoint minimality is precisely a zero full product and two nonzero
endpoint-deleted products, together with a nonempty interval. -/
theorem minimal_iff {n : ℕ} (x : Fin n → S) (a b : ℕ) :
    Minimal letter x a b ↔ a < b ∧ product letter x ⟨a, b⟩ = 0 ∧
      product letter x ⟨a + 1, b⟩ ≠ 0 ∧ product letter x ⟨a, b - 1⟩ ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.lt, h.zero, h.deleteLeft, h.deleteRight⟩
  · rintro ⟨h, hz, hl, hr⟩
    exact ⟨h, hz, hl, hr⟩

/-- Total Boolean minimality specification for an arbitrary finite interval label. -/
noncomputable def minimalValid {n : ℕ} (a b : Fin (n + 1)) (x : Fin n → S) : Bool :=
  decide (Minimal letter x a.val b.val)

/-- Classify the three quotient products used by the endpoint-deletion test. -/
def classifyMinimal (p l r : Q) : Bool := decide (p = 0 ∧ l ≠ 0 ∧ r ≠ 0)

/-- Actual total three-product verifier. Empty or reversed candidates are
rejected without a query; no candidate-validity premise is needed. -/
noncomputable def checkMinimal (F : BlockFamily letter) {n : ℕ}
    (a b : Fin (n + 1)) (depth : ℕ) : Preparation (Fin n) S Bool :=
  if h : a.val < b.val then
    (F.block ⟨a.val, b.val⟩ (by have := b.isLt; change b.val ≤ n; omega) depth).bind fun p =>
      (F.block ⟨a.val + 1, b.val⟩
        (by have := b.isLt; change b.val ≤ n; omega) depth).bind fun l =>
        (F.block ⟨a.val, b.val - 1⟩
          (by have := b.isLt; change b.val - 1 ≤ n; omega) depth).bind fun r =>
          Preparation.pure (classifyMinimal p l r)
  else Preparation.pure false

/-- The three-product verifier returns the correct Boolean on every word,
including false candidate hulls, with only three oracle errors. -/
theorem checkMinimal_correct (F : BlockFamily letter) {n : ℕ}
    (a b : Fin (n + 1)) (depth : ℕ) (x : Fin n → S) :
    1 - 3 * (1 / 8 : ℝ)^(depth + 1) ≤
      (checkMinimal F a b depth).prob x (minimalValid (letter := letter) a b x) := by
  have hb : b.val ≤ n := by have := b.isLt; omega
  have hbr : b.val - 1 ≤ n := by omega
  have heps : 0 ≤ (1 / 8 : ℝ)^(depth + 1) := by positivity
  rw [checkMinimal]
  split
  next hab =>
    let p := product letter x ⟨a.val, b.val⟩
    let l := product letter x ⟨a.val + 1, b.val⟩
    let r := product letter x ⟨a.val, b.val - 1⟩
    let out := classifyMinimal p l r
    have hout : minimalValid (letter := letter) a b x = out := by
      unfold minimalValid out classifyMinimal
      apply Bool.decide_congr
      rw [minimal_iff]
      exact and_iff_right hab
    rw [hout]
    let tail := fun u v : Q =>
      (F.block ⟨a.val, b.val - 1⟩ hbr depth).bind fun w =>
        Preparation.pure (classifyMinimal u v w)
    have hright : 1 - (1 / 8 : ℝ)^(depth + 1) ≤ (tail p l).prob x out := by
      have h := bind_correct_of_label (F.block ⟨a.val, b.val - 1⟩ hbr depth)
        (fun w => Preparation.pure (classifyMinimal p l w)) x r out
        (δ := 0) (by norm_num) (F.correct _ _ _ x) (by simp [out, pure_prob])
      simpa only [sub_zero] using h
    let middle := fun u : Q =>
      (F.block ⟨a.val + 1, b.val⟩ hb depth).bind (tail u)
    have hmid := bind_correct_of_label (F.block ⟨a.val + 1, b.val⟩ hb depth)
      (tail p) x l out heps (F.correct _ _ _ x) hright
    have hmid' : 1 - 2 * (1 / 8 : ℝ)^(depth + 1) ≤ (middle p).prob x out := by
      change _ ≤ _ at hmid
      linarith
    have h := bind_correct_of_label (F.block ⟨a.val, b.val⟩ hb depth)
      middle x p out (by positivity) (F.correct _ _ _ x) hmid'
    change 1 - 3 * (1 / 8 : ℝ)^(depth + 1) ≤
      ((F.block ⟨a.val, b.val⟩ hb depth).bind middle).prob x out
    linarith
  next hab =>
    have hv : minimalValid (letter := letter) a b x = false := by
      simp only [minimalValid, decide_eq_false_iff_not]
      exact fun h => hab h.lt
    rw [hv, pure_prob]
    simp only [ite_true]
    linarith

/-- Expected verification cost is a root of the literal physical candidate
span on every input, including malformed candidates and erroneous answers. -/
theorem checkMinimal_cost (F : BlockFamily letter) {n : ℕ}
    (a b : Fin (n + 1)) (depth : ℕ) (x : Fin n → S) :
    (checkMinimal F a b depth).cost x ≤
      3 * F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) := by
  have hC := F.nonneg
  let budget := F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ)
  have hbudget : 0 ≤ budget := by dsimp [budget]; positivity
  have block_bound (J : Window) (hj : J.hi ≤ n) (hlen : J.length ≤ b.val - a.val) :
      (F.block J hj depth).cost x ≤ budget := by
    apply (F.cost J hj depth x).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hlen))
      (by positivity)
  rw [checkMinimal]
  split
  next hab =>
    have hb : b.val ≤ n := by have := b.isLt; omega
    have hbr : b.val - 1 ≤ n := by omega
    have hr := block_bound ⟨a.val, b.val - 1⟩ hbr
      (by dsimp [Window.length]; omega)
    have hl := block_bound ⟨a.val + 1, b.val⟩ hb
      (by dsimp [Window.length]; omega)
    have hp := block_bound ⟨a.val, b.val⟩ hb le_rfl
    have htail (u v : Q) :
        ((F.block ⟨a.val, b.val - 1⟩ hbr depth).bind fun w =>
          Preparation.pure (classifyMinimal u v w)).cost x ≤ budget := by
      have h := bind_cost_le _ _ x hr (fun w => (show (Preparation.pure
        (classifyMinimal u v w) : Preparation (Fin n) S Bool).cost x ≤ 0 from le_rfl))
      simpa only [add_zero] using h
    have hm (u : Q) := bind_cost_le _ _ x hl (htail u)
    have h := bind_cost_le _ _ x hp hm
    change _ ≤ _ at h
    calc
      _ ≤ budget + (budget + budget) := h
      _ = _ := by dsimp [budget]; ring
  next hab =>
    change 0 ≤ _
    positivity

end MonoidProduct.Jones.QuotientSearch
