import MonoidProduct.Dyck.M2.ResetTerminalDual
import MonoidProduct.Infix.LowPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Concrete high-success bounded-reset terminal preparations

Uniform native query extraction applies to the total exact capped-summary
function. Thus the success guarantee holds on every input, including those
above the cap, and the cost is a fixed multiple of the physical square root.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Uniform extraction for the actual three-symbol lazy physical oracle. -/
theorem exists_lazy_preparation_of_hasDual {n : ℕ} {O : Type} [Fintype O]
    [DecidableEq O] [Nonempty O] {f : M2Word n → O} {c : ℝ}
    (hc : 0 ≤ c) (h : HasDual f c) :
    ∃ P : Preparation (Fin n) LazyLetter O,
      (∀ x, P.cost x ≤ 8192 * (1 + c)) ∧
      ∀ x, 1 - (1 / 16 : ℝ) ≤ P.prob x (f x) := by
  classical
  obtain ⟨K, hK, D, hD⟩ := h.hasDualOn
  let := hK
  obtain ⟨q, hq, hcost⟩ := exists_algorithm_of_dualPairOn_uniform D hD hc
  obtain ⟨W, hW, hdW, A, hA⟩ := hq
  let := hW
  let := hdW
  refine ⟨Preparation.ofQAlg A q, ?_, ?_⟩
  · intro x
    exact hcost
  · intro x
    rw [Preparation.ofQAlg_prob]
    exact hA x

/-- The exact product below the cap and a distinguished overflow outcome. -/
def terminalProduct (M : ℕ) {n : ℕ} (x : M2Word n) : Option (DyckNF 2) :=
  (terminalSummary M x).map Prod.snd

theorem terminalProduct_eq (M : ℕ) {n : ℕ} (x : M2Word n) :
    terminalProduct M x = if resetCount x < M then some (lazyProduct n x) else none := by
  unfold terminalProduct
  rw [terminalSummary_eq]
  split_ifs <;> rfl

theorem terminalProduct_hasDual (M n : ℕ) :
    HasDual (terminalProduct M (n := n))
      (2 * terminalSummaryConstant M * Real.sqrt (n : ℝ)) := by
  have h := terminalSummary_hasDual M n
  have h' := h.postcomp h.nonneg (fun s : TerminalSummary => s.map Prod.snd)
  convert h'.ofEq (g := terminalProduct M) (fun _ => rfl) using 1 <;> ring

/-- A native finite preparation of the exact total capped product. -/
theorem exists_terminalPreparation (M n : ℕ) :
    ∃ P : Preparation (Fin n) LazyLetter (Option (DyckNF 2)),
      (∀ x, P.cost x ≤ 8192 * (1 + 2 * terminalSummaryConstant M * Real.sqrt (n : ℝ))) ∧
      ∀ x, 1 - (1 / 16 : ℝ) ≤ P.prob x (terminalProduct M x) :=
  exists_lazy_preparation_of_hasDual (terminalProduct_hasDual M n).nonneg
    (terminalProduct_hasDual M n)

/-- A fixed total physical terminal preparation with success at least `15/16`. -/
noncomputable def terminalPreparation (M : ℕ) {n : ℕ} :
    Preparation (Fin n) LazyLetter (Option (DyckNF 2)) :=
  (exists_terminalPreparation M n).choose

theorem terminalPreparation_correct (M : ℕ) {n : ℕ} (x : M2Word n) :
    1 - (1 / 16 : ℝ) ≤ (terminalPreparation M).prob x (terminalProduct M x) :=
  (exists_terminalPreparation M n).choose_spec.2 x

/-- Every genuinely low-count input has high probability of its full exact normal form. -/
theorem terminalPreparation_small_success (M : ℕ) {n : ℕ} (x : M2Word n)
    (hm : resetCount x < M) :
    1 - (1 / 16 : ℝ) ≤ (terminalPreparation M).prob x (some (lazyProduct n x)) := by
  simpa only [terminalProduct_eq, ite_eq_left hm] using terminalPreparation_correct M x

/-- A length-independent native query multiplier for each fixed count cap. -/
def terminalPreparationConstant (M : ℕ) : ℝ :=
  8192 * (1 + 2 * terminalSummaryConstant M)

theorem terminalPreparationConstant_pos (M : ℕ) : 0 < terminalPreparationConstant M := by
  unfold terminalPreparationConstant
  positivity [terminalSummaryConstant_nonneg M]

/-- The actual native query cost is `O_M(√n)` for positive physical lengths. -/
theorem terminalPreparation_cost (M : ℕ) {n : ℕ} (hn : 0 < n) (x : M2Word n) :
    (terminalPreparation M).cost x ≤ terminalPreparationConstant M * Real.sqrt (n : ℝ) := by
  apply (exists_terminalPreparation M n).choose_spec.1 x |>.trans
  have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold terminalPreparationConstant
  nlinarith

/-- A native preparation of total terminal validity, not only a promised low-count test. -/
theorem exists_terminalValidityPreparation (M : ℕ) (p : DyckNF 2) (n : ℕ) :
    ∃ P : Preparation (Fin n) LazyLetter Bool,
      (∀ x, P.cost x ≤ 8192 * (1 + 2 * terminalSummaryConstant M * Real.sqrt (n : ℝ))) ∧
      ∀ x, 1 - (1 / 16 : ℝ) ≤ P.prob x (terminalValidity M p x) :=
  exists_lazy_preparation_of_hasDual (terminalValidity_hasDual M p n).nonneg
    (terminalValidity_hasDual M p n)

/-- A canonical total Boolean validity preparation. -/
noncomputable def terminalValidityPreparation (M : ℕ) (p : DyckNF 2) {n : ℕ} :
    Preparation (Fin n) LazyLetter Bool := (exists_terminalValidityPreparation M p n).choose

theorem terminalValidityPreparation_correct (M : ℕ) (p : DyckNF 2) {n : ℕ} (x : M2Word n) :
    1 - (1 / 16 : ℝ) ≤ (terminalValidityPreparation M p).prob x (terminalValidity M p x) :=
  (exists_terminalValidityPreparation M p n).choose_spec.2 x

theorem terminalValidityPreparation_cost (M : ℕ) (p : DyckNF 2) {n : ℕ}
    (hn : 0 < n) (x : M2Word n) :
    (terminalValidityPreparation M p).cost x ≤
      terminalPreparationConstant M * Real.sqrt (n : ℝ) := by
  apply (exists_terminalValidityPreparation M p n).choose_spec.1 x |>.trans
  have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold terminalPreparationConstant
  nlinarith

end MonoidProduct.M2
