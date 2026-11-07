import MonoidProduct.Dyck.M2.ResetTerminal

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Total square-root duals for capped reset-count product evaluation -/
namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- One branch selected by the exact physical reset witness. -/
def terminalBranch (M : ℕ) {n : ℕ} (d : Option (ResetLabel n))
    (x : M2Word n) : TerminalSummary :=
  match d with
  | none => some (0, resetFreeProduct x)
  | some p => terminalCombine (M + 1)
      (terminalSummary M (retainedLeftWord x p.1))
      (terminalSummary M (retainedRightWord x p.2.1))

/-- A fixed, length-independent coefficient for each bounded reset budget. -/
def terminalSummaryConstant : ℕ → ℝ
  | 0 => 0
  | M + 1 => 2 * (resetWitnessConstant + resetFreeProductConstant +
      4 * terminalSummaryConstant M)

theorem resetWitnessConstant_nonneg : 0 ≤ resetWitnessConstant := by
  unfold resetWitnessConstant resetTraceConstant witnessDescriptorConstant
    eligibleResetSqrtConstant Infix.infixSqrtConstant
  norm_num

theorem resetFreeProductConstant_nonneg : 0 ≤ resetFreeProductConstant := by
  unfold resetFreeProductConstant Infix.infixSqrtConstant
  norm_num

theorem terminalSummaryConstant_nonneg (M : ℕ) : 0 ≤ terminalSummaryConstant M := by
  induction M with
  | zero => exact le_rfl
  | succ M ih =>
    simp only [terminalSummaryConstant]
    positivity [resetWitnessConstant_nonneg, resetFreeProductConstant_nonneg]

/-- Every capped-summary function has an unconditional physical square-root dual. -/
theorem terminalSummary_hasDual (M n : ℕ) :
    HasDual (terminalSummary M (n := n))
      (terminalSummaryConstant M * Real.sqrt (n : ℝ)) := by
  induction M generalizing n with
  | zero => simpa [terminalSummary, terminalSummaryConstant] using
      (hasDual_const (f := terminalSummary 0 (n := n)) (fun _ _ => rfl))
  | succ M ih =>
    have hC := terminalSummaryConstant_nonneg M
    have hF := resetFreeProductConstant_nonneg
    have hT : ∀ d : Option (ResetLabel n), HasDual (terminalBranch M d)
        ((resetFreeProductConstant + 4 * terminalSummaryConstant M) * Real.sqrt (n : ℝ)) := by
      intro d
      cases d with
      | none =>
        have h := (resetFreeProduct_hasDual n).ofKer
          (f' := terminalBranch M (none : Option (ResetLabel n))) (fun x y => by
            simp [terminalBranch])
        exact h.mono (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
      | some p =>
        have hl := (ih (p.1.val + 1)).pullback (retainedLeftEmb_injective p.1)
        have hr := (ih (n - p.2.1.val)).pullback (retainedRightEmb_injective p.2.1)
        have hsl : Real.sqrt ((p.1.val + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast p.1.isLt)
        have hsr : Real.sqrt ((n - p.2.1.val : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n p.2.1.val)
        have hl' := hl.mono (mul_le_mul_of_nonneg_left hsl hC)
        have hr' := hr.mono (mul_le_mul_of_nonneg_left hsr hC)
        let g : Bool → M2Word n → TerminalSummary := fun b x =>
          if b then terminalSummary M (retainedRightWord x p.2.1)
          else terminalSummary M (retainedLeftWord x p.1)
        have hg : ∀ b, HasDual (g b) (terminalSummaryConstant M * Real.sqrt (n : ℝ)) := by
          intro b
          cases b
          · exact hl'
          · exact hr'
        have h := HasDual.combine' (fun v : Bool → TerminalSummary =>
          terminalCombine (M + 1) (v false) (v true))
          (fun _ => mul_nonneg hC (Real.sqrt_nonneg _)) hg
        apply (h.ofEq (g := terminalBranch M (some p)) (fun _ => rfl)).mono
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hj := (resetWitness_hasDual n (Finset.range n)).adaptiveCall hT
    have h := hj.postcomp hj.nonneg Prod.snd
    apply (h.ofEq (g := terminalSummary (M + 1) (n := n)) (fun x => by
      cases hw : resetWitness (Finset.range n) x <;> simp [terminalSummary, terminalBranch, hw])).mono
    simp only [terminalSummaryConstant]
    ring_nf
    exact le_rfl

/-- Total validity of a terminal output, including the count threshold. -/
noncomputable def terminalValidity (M : ℕ) (p : DyckNF 2) {n : ℕ} (x : M2Word n) : Bool :=
  decide (resetCount x < M ∧ lazyProduct n x = p)

/-- Terminal validity is a classical postprocessing of the exact capped summary. -/
theorem terminalValidity_summary (M : ℕ) (p : DyckNF 2) {n : ℕ} (x : M2Word n) :
    terminalValidity M p x =
      (terminalSummary M x).any (fun q => decide (q.2 = p)) := by
  rw [terminalSummary_eq]
  by_cases h : resetCount x < M <;> simp [terminalValidity, h]

/-- The total terminal validity test has square-root cost for every fixed cap. -/
theorem terminalValidity_hasDual (M : ℕ) (p : DyckNF 2) (n : ℕ) :
    HasDual (terminalValidity M p (n := n))
      (2 * terminalSummaryConstant M * Real.sqrt (n : ℝ)) := by
  have h := terminalSummary_hasDual M n
  have h' := h.postcomp h.nonneg (fun s : TerminalSummary => s.any (fun q => decide (q.2 = p)))
  convert h'.ofEq (g := terminalValidity M p) (fun x => (terminalValidity_summary M p x).symm) using 1 <;> ring

end MonoidProduct.M2
