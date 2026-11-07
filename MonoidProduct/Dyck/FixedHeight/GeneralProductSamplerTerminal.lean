import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.M2
attribute [local instance] Classical.decEq
variable {q : ℕ}

/-- Terminal product labels embed injectively in the final output alphabet. -/
theorem finalTerminalOutput_injective (n : ℕ) :
    Function.Injective (finalTerminalOutput q (n:=n)) :=
  Option.map_injective Sum.inr_injective

/-- Terminal relabeling preserves the exact native capped-product output law. -/
theorem productTerminal_prob (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M n : ℕ) (x : Word n) (v : Option (DyckNF (q+1))) :
    (productTerminal hq F D M n).prob x (finalTerminalOutput q v) =
      (boundedTerminalPreparation (n:=n) hq F D M (hostWindow n) le_rfl).prob x v := by
  exact relabel_prob_of_injective _ _ (finalTerminalOutput_injective n) x v

/-- Even an erroneous hull stage cannot invent a product terminal. -/
theorem productHulls_terminal_prob {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) (v : DyckNF (q+1)) :
    (productHulls (q:=q) P).prob x (some (.inr v)) = 0 := by
  rw [productHulls, relabel_prob]
  apply Finset.sum_eq_zero
  intro o _
  cases o <;> simp [finalHullOutput]

/-- Only measured stop zero can incur a product terminal output. -/
theorem productFinish_terminal_prob (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (hulls : Fin t → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (i : Fin (t+1)) (x : Word n) (v : DyckNF (q+1)) :
    (productFinish hq F D M hulls i).prob x (some (.inr v)) =
      if i.val = 0 then (productTerminal hq F D M n).prob x (some (.inr v)) else 0 := by
  rw [productFinish]
  split_ifs
  · rfl
  · exact productHulls_terminal_prob _ x v
  · simp [pure_prob]

/-- Terminal output probability retains exactly the real first-NO probability. -/
theorem productSampler_terminal_prob (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) (v : DyckNF (q+1)) :
    (productSampler hq F D M scale hulls).prob x (some (.inr v)) =
      scale.prob x 0 * (productTerminal hq F D M n).prob x (some (.inr v)) := by
  rw [productSampler_prob]
  simp_rw [productFinish_terminal_prob]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hv]
  · simp

/-- Exact validity and actual event-count contraction are the final good event. -/
def productGood {n : ℕ} (M : ℕ) (x : Word n)
    (o : GeneralBoundary.HullOutput (q+1) n) : Prop :=
  finalValidity q M o x = true ∧ GeneralBoundary.HullProgress (finiteEventCount q) M x o

/-- On every small-count input the actual native terminal returns the full product. -/
theorem productTerminal_correct (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M n : ℕ) (x : Word n) (hsmall : finiteEventCount q x < M) :
    1-(1/16:ℝ) ≤ (productTerminal hq F D M n).prob x (some (.inr (lazyProduct (q+1) n x))) := by
  have h := boundedTerminalPreparation_small (n:=n) hq F D M (hostWindow n) le_rfl x hsmall
  have hp : physicalProduct (q+1) (extendWord x) (hostWindow n) = lazyProduct (q+1) n x :=
    GeneralBoundary.windowProduct_host x
  rw [hp] at h
  exact h.trans_eq (productTerminal_prob hq F D M n x (some (lazyProduct (q+1) n x))).symm

/-- Terminal success is simultaneously exact validity and recursive progress. -/
theorem productTerminal_good_mass (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M n : ℕ) (x : Word n) (hsmall : finiteEventCount q x < M) :
    1-(1/16:ℝ) ≤ prepEventMass (productTerminal hq F D M n) x (productGood M x) := by
  apply (productTerminal_correct hq F D M n x hsmall).trans
  apply prepEventMass_ge_label
  refine ⟨?_, True.intro⟩
  change decide (eventLevelCount q (extendWord x) (hostWindow n) < M ∧
    physicalProduct (q+1) (extendWord x) (hostWindow n) = lazyProduct (q+1) n x) = true
  exact decide_eq_true ⟨hsmall, GeneralBoundary.windowProduct_host x⟩

/-- Good mass averages over the actual measured stop law. -/
theorem productSampler_good_mass (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) : prepEventMass (productSampler hq F D M scale hulls) x (productGood M x) =
      ∑ i, scale.prob x i * prepEventMass (productFinish hq F D M hulls i) x (productGood M x) := by
  rw [productSampler, prepEventMass_relabel, productSamplerHistory, prepEventMass_bind]
  apply Finset.sum_congr rfl
  intro i _
  rw [prepEventMass_relabel]

/-- Small-count good mass includes first-NO mass times native terminal success,
without replacing the first-NO probability by a weaker unrelated error estimate. -/
theorem productSampler_good_mass_terminal (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) (hsmall : finiteEventCount q x < M) :
    scale.prob x 0 * (1-(1/16:ℝ)) ≤
      prepEventMass (productSampler hq F D M scale hulls) x (productGood M x) := by
  rw [productSampler_good_mass]
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i => scale.prob x i * prepEventMass (productFinish hq F D M hulls i) x (productGood M x))
    (fun i _ => mul_nonneg (scale.prob_nonneg x i) (prepEventMass_bounds _ _ _).1)
    (Finset.mem_univ 0)
  apply le_trans ?_ h
  simp only [productFinish, Fin.val_zero, if_pos rfl]
  exact mul_le_mul_of_nonneg_left (productTerminal_good_mass hq F D M n x hsmall)
    (scale.prob_nonneg x 0)

end MonoidProduct.FixedHeight.GeneralTerminal
