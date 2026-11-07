import MonoidProduct.Infix.SeparatorChildren
import MonoidProduct.Infix.SeparatorAssembly
import MonoidProduct.Infix.SeparatorSampling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The well-founded adaptive-separator construction

This file constructs the recursive child factors from purified separator data.
The local data are supplied by `SeparatorPreparation` and the concrete
separator estimates, then discharged in `SquareRootUpperBound`. No global
infix adversary or recursive load inequality is assumed.
-/

namespace MonoidProduct.Infix

open Matrix QuantumQueryComplexity Purification
open scoped Matrix

/-- Terminal labels and splits reducing both marked counts are progress labels. -/
def ProgressLabel {n : ℕ} (x : Word n) : SeparatorLabel n → Prop
  | .SPLIT k => twoCount (leftWord x k) ≤ 9 * twoCount x / 10 ∧
      twoCount (rightWord x k) ≤ 9 * twoCount x / 10
  | _ => True

instance {n : ℕ} (x : Word n) (p : SeparatorLabel n) : Decidable (ProgressLabel x p) := by
  cases p <;> dsimp [ProgressLabel] <;> infer_instance

/-- Concrete local output of purification required by the recursion. The
algorithmic separator construction must produce these finite matrices and
prove these local properties; the global adversary is constructed below. -/
structure SeparatorGramData (n M : ℕ) (C₀ g : ℝ) where
  /-- One finite Gram matrix per valid first label. -/
  mass : SeparatorLabel n → Matrix (Word n) (Word n) ℝ
  /-- Query witnesses for preparing the normalized label state. -/
  prep : Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ
  mass_psd : ∀ p, (mass p).PosSemidef
  prep_psd : prep.PosSemidef
  normalized : ∀ x, ∑ p, mass p x x = 1
  supported : ∀ p x y, mass p x y ≠ 0 → p.Valid M x ∧ p.Valid M y
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ p, mass p x y
  prep_load : ∀ b x, gramCostOn prep b x ≤
    C₀ * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1))
  no_small_split : ∀ x, twoCount x < M → ∀ k, mass (.SPLIT k) x x = 0
  progress : ∀ x, M ≤ twoCount x →
    g ≤ ∑ p, if ProgressLabel x p then mass p x x else 0

/-- A finite weighted average improves by the mass of progress outcomes.
The costs `a` are already weighted, allowing zero-mass invalid outcomes. -/
theorem weighted_progress_bound {P : Type} [Fintype P]
    (w a : P → ℝ) (good : P → Prop) [DecidablePred good]
    {badCost goodCost g : ℝ} (hsum : ∑ p, w p = 1)
    (horder : goodCost ≤ badCost)
    (hall : ∀ p, a p ≤ w p * badCost)
    (hgood : ∀ p, good p → a p ≤ w p * goodCost)
    (hprogress : g ≤ ∑ p, if good p then w p else 0) :
    ∑ p, a p ≤ (1 - g) * badCost + g * goodCost := by
  have hb : (∑ p, a p) ≤ ∑ p, w p * (if good p then goodCost else badCost) := by
    apply Finset.sum_le_sum
    intro p _
    split_ifs with hp
    · exact hgood p hp
    · exact hall p
  have he : (∑ p, w p * (if good p then goodCost else badCost)) =
      badCost * (∑ p, w p) - (badCost - goodCost) *
        (∑ p, if good p then w p else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> ring
  rw [he, hsum, mul_one] at hb
  have hp := mul_le_mul_of_nonneg_left hprogress (sub_nonneg.mpr horder)
  nlinarith

/-- Every label's continuation Gram, constructed from strictly shorter children.
Terminal labels carry the zero Gram and do not recurse. -/
noncomputable def continuationGram {n : ℕ} (child : ∀ l, l < n → InfixFamily l) :
    SeparatorLabel n → Matrix (GramIdxOn (Word n) (Fin n))
      (GramIdxOn (Word n) (Fin n)) ℝ
  | .SPLIT k => (splitFamily k (child k.val k.isLt)
      (child (n - (k.val + 1)) (child_lengths_lt k).2)).gram
  | _ => 0

/-- The recursively constructed continuation matrices are positive semidefinite. -/
theorem continuationGram_posSemidef {n : ℕ} (child : ∀ l, l < n → InfixFamily l)
    (p : SeparatorLabel n) : (continuationGram child p).PosSemidef := by
  cases p <;> simp only [continuationGram]
  · exact Matrix.PosSemidef.zero
  · exact Matrix.PosSemidef.zero
  · exact InfixFamily.gram_posSemidef _
  · exact Matrix.PosSemidef.zero

/-- Every nonzero common label overlap on opposite outputs is factored by the
explicit child continuation, not by a separately assumed parent witness. -/
theorem continuationGram_factor {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (hchild : ∀ l hl, (child l hl).Feasible) (p : SeparatorLabel n)
    (x y : Word n) (hx : inf n x = true) (hy : inf n y = false)
    (hxy : D.mass p x y ≠ 0) : gramROn id (continuationGram child p) x y = 1 := by
  obtain ⟨hxv, hyv⟩ := D.supported p x y hxy
  have hne : inf n x ≠ inf n y := by rw [hx, hy]; decide
  obtain ⟨k, rfl, hxk, hyk⟩ := SeparatorLabel.common_valid_of_opposite hne hxv hyv
  simp only [continuationGram, InfixFamily.gramROn]
  exact splitFamily_constraint k (hchild _ _) (hchild _ _) hxk hyk hx hy

/-- On a supported split, both child profiles are bounded by any common count
bound `r`. Multiplication by the label mass also covers invalid zero-mass labels. -/
theorem continuationGram_weighted_bound {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hload : ∀ l hl x, (child l hl).load x ≤
      Real.sqrt (l : ℝ) * separatorProfile A B (twoCount x))
    (p : SeparatorLabel n) (b : Bool) (x : Word n) (r : ℕ)
    (hcount : ∀ k, p = .SPLIT k → x k = 1 →
      twoCount (leftWord x k) ≤ r ∧ twoCount (rightWord x k) ≤ r) :
    D.mass p x x * gramCostOn (continuationGram child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * separatorProfile A B r) := by
  have hw : 0 ≤ D.mass p x x := (D.mass_psd p).diag_nonneg
  have hK : 0 ≤ separatorProfile A B r := by
    have := separatorProfile_lower A B hB r
    linarith
  by_cases hp : D.mass p x x = 0
  · simp only [hp, zero_mul, le_refl]
  · have hxv := (D.supported p x x hp).1
    cases p with
    | ZERO => simp [continuationGram, gramCostOn]; positivity
    | PAIR i j hij => simp [continuationGram, gramCostOn]; positivity
    | FAIL => exact False.elim hxv
    | SPLIT k =>
        have hxk : x k = 1 := hxv
        obtain ⟨hcL, hcR⟩ := hcount k rfl hxk
        rw [continuationGram, InfixFamily.gramCostOn]
        exact mul_le_mul_of_nonneg_left
          (splitFamily_profile k _ _ x hxk A B hB hAB r hcL hcR (hload _ _ _) (hload _ _ _)) hw

/-- All supported continuations are bounded by the parent marked count. -/
theorem continuationGram_parent_bound {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hload : ∀ l hl x, (child l hl).load x ≤
      Real.sqrt (l : ℝ) * separatorProfile A B (twoCount x))
    (p : SeparatorLabel n) (b : Bool) (x : Word n) :
    D.mass p x x * gramCostOn (continuationGram child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * separatorProfile A B (twoCount x)) :=
  continuationGram_weighted_bound D child A B hB hAB hload p b x _
    (fun _ _ hk => twoCount_children_le hk)

/-- Progress labels pay only the contracted marked-count profile. -/
theorem continuationGram_progress_bound {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hload : ∀ l hl x, (child l hl).load x ≤
      Real.sqrt (l : ℝ) * separatorProfile A B (twoCount x))
    (p : SeparatorLabel n) (b : Bool) (x : Word n) (hp : ProgressLabel x p) :
    D.mass p x x * gramCostOn (continuationGram child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * separatorProfile A B (9 * twoCount x / 10)) :=
  continuationGram_weighted_bound D child A B hB hAB hload p b x _
    (fun k hk _ => by subst p; exact hp)


/-- The parent Gram constructed from the purified preparation and concrete child
continuations. -/
noncomputable def separatorStepGram {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l) :=
  correctedGram D.prep D.mass (continuationGram child)

/-- Low-count inputs have no continuation cost at all. -/
theorem separatorStepGram_small {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (b : Bool) (x : Word n) (hx : twoCount x < M) :
    gramCostOn (separatorStepGram D child) b x ≤
      C₀ * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  rw [separatorStepGram, separator_assembly_load]
  have hz : (∑ p, D.mass p x x * gramCostOn (continuationGram child p) b x) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    cases p with
    | ZERO => simp [continuationGram, gramCostOn]
    | PAIR i j hij => simp [continuationGram, gramCostOn]
    | FAIL => simp [continuationGram, gramCostOn]
    | SPLIT k => rw [D.no_small_split x hx k, zero_mul]
  rw [hz, add_zero]
  exact D.prep_load b x

/-- The actual constructed parent load satisfies the improved expected-profile
recurrence. Its child costs and progress average have both been proved. -/
theorem separatorStepGram_large {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hload : ∀ l hl x, (child l hl).load x ≤
      Real.sqrt (l : ℝ) * separatorProfile A B (twoCount x))
    (b : Bool) (x : Word n) (hx : M ≤ twoCount x) :
    gramCostOn (separatorStepGram D child) b x ≤
      C₀ * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) +
        Real.sqrt (n : ℝ) * ((1 - g) * separatorProfile A B (twoCount x) +
          g * separatorProfile A B (9 * twoCount x / 10)) := by
  rw [separatorStepGram, separator_assembly_load]
  apply add_le_add (D.prep_load b x)
  have hc : 9 * twoCount x / 10 ≤ twoCount x := by omega
  have horder := mul_le_mul_of_nonneg_left (separatorProfile_mono A B hB hc)
    (Real.sqrt_nonneg (n : ℝ))
  have h := weighted_progress_bound
    (fun p => D.mass p x x)
    (fun p => D.mass p x x * gramCostOn (continuationGram child p) b x)
    (ProgressLabel x) (D.normalized x) horder
    (fun p => continuationGram_parent_bound D child A B hB hAB hload p b x)
    (fun p hp => continuationGram_progress_bound D child A B hB hAB hload p b x hp)
    (D.progress x hx)
  convert h using 1; ring

/-- One exact parent construction preserves the input-dependent square-root
profile, assuming that strictly shorter children already have it. -/
theorem separatorStepGram_profile {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData n M C₀ g) (child : ∀ l, l < n → InfixFamily l)
    (A B : ℝ) (hM : 128 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hA : B + C₀ ≤ A) (hpay : 100 * C₀ ≤ g * B)
    (hload : ∀ l hl x, (child l hl).load x ≤
      Real.sqrt (l : ℝ) * separatorProfile A B (twoCount x))
    (b : Bool) (x : Word n) :
    gramCostOn (separatorStepGram D child) b x ≤
      Real.sqrt (n : ℝ) * separatorProfile A B (twoCount x) := by
  by_cases hx : twoCount x < M
  · exact separatorProfile_base_length A B C₀ _ n (twoCount x) hB hC hA
      (separatorStepGram_small D child b x hx)
  · have hx' : M ≤ twoCount x := by omega
    exact separatorProfile_close_length A B C₀ g _ n (twoCount x) _ hB hg hpay
      (hM.trans hx') (separator_contract _)
      (separatorStepGram_large D child A B hB (by linarith) hload b x hx')

/-- Strong induction on physical length constructs all exact oriented families.
Only local purified separator data are assumed; the recursive family, its
filtered constraints, and all input-dependent load estimates are constructed. -/
theorem exists_profileFamily_of_separatorData (M : ℕ) (C₀ g A B : ℝ)
    (hM : 128 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hA : B + C₀ ≤ A) (hpay : 100 * C₀ ≤ g * B)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData n M C₀ g)) :
    ∀ n, ∃ F : InfixFamily n, F.Feasible ∧
      ∀ x, F.load x ≤ Real.sqrt (n : ℝ) * separatorProfile A B (twoCount x) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨emptyInfixFamily, emptyInfixFamily_feasible, ?_⟩
        intro x
        simp [emptyInfixFamily_load]
      · let D : SeparatorGramData n M C₀ g := Classical.choice (hsep n hn)
        let child : ∀ l, l < n → InfixFamily l := fun l hl => (ih l hl).choose
        have hchild (l : ℕ) (hl : l < n) : (child l hl).Feasible := (ih l hl).choose_spec.1
        have hload (l : ℕ) (hl : l < n) (x : Word l) :
            (child l hl).load x ≤ Real.sqrt (l : ℝ) * separatorProfile A B (twoCount x) :=
          (ih l hl).choose_spec.2 x
        have hpsd : (separatorStepGram D child).PosSemidef :=
          correctedGram_posSemidef D.prep_psd D.mass_psd (continuationGram_posSemidef child)
        have hfactor : ∀ x y, inf n x = true → inf n y = false →
            gramROn id (separatorStepGram D child) x y = 1 :=
          separator_assembly_factor (inf n) D.prep_factor (continuationGram_factor D child hchild)
        obtain ⟨F, hF, hFl⟩ := exists_infixFamily_of_gram hpsd hfactor
        refine ⟨F, hF, ?_⟩
        intro x
        rw [hFl]
        cases hx : inf n x <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact separatorStepGram_profile D child A B hM hB hC hg hA hpay hload true x
        · exact separatorStepGram_profile D child A B hM hB hC hg hA hpay hload false x

/-- The explicit square-root dual obtained from local purified separators.
This theorem has no recursive factor or global load hypothesis. -/
theorem hasDual_inf_sqrt_of_separatorData (M : ℕ) (C₀ g : ℝ)
    (hM : 128 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData n M C₀ g)) (n : ℕ) :
    HasDual (inf n) ((100 * C₀ / g + C₀ + 2) * Real.sqrt (n : ℝ)) := by
  let B := 100 * C₀ / g + 1
  let A := B + C₀ + 1
  have hconst := separatorProfile_constants C₀ g hC hg
  change 0 < B ∧ B < A ∧ B + C₀ ≤ A ∧ 100 * C₀ ≤ g * B at hconst
  obtain ⟨F, hF, hload⟩ := exists_profileFamily_of_separatorData M C₀ g A B
    hM hconst.1.le hC hg.le hconst.2.2.1 hconst.2.2.2 hsep n
  have hAn : 0 ≤ A := by linarith [hconst.1, hconst.2.1]
  have h := F.hasDual hF (mul_nonneg hAn (Real.sqrt_nonneg (n : ℝ)))
    (fun x => separatorProfile_uniform A B (F.load x) n (twoCount x) hconst.1.le (hload x))
  convert h using 1; dsimp [A, B]; ring

end MonoidProduct.Infix
