import MonoidProduct.Dyck.FixedHeight.GeneralProductTransfer

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Literal measured scale, hull and bounded-terminal product assembly

The supplied scale and hull stages are actual finite physical preparations.
Only tested stop zero invokes the bounded terminal. Positive tested stops invoke
their corresponding hull stages; exhaustion fails. No success/profile premise
is used to construct this process, and all measured branch histories are retained.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq
variable {q : ℕ}

/-- The actual native bounded-count terminal with the final output alphabet. -/
noncomputable def productTerminal (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) (M n : ℕ) :
    Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n) :=
  (boundedTerminalPreparation (n:=n) hq F D M (M2.hostWindow n) le_rfl).relabel
    (finalTerminalOutput q)

/-- Relabel an actual signed physical hull preparation into exact singleton labels. -/
noncomputable def productHulls {n : ℕ}
    (P : Preparation (Fin n) M2.LazyLetter (Option (SourceHull n))) :
    Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n) :=
  P.relabel (finalHullOutput q)

/-- First-NO terminal dispatch with explicit exhaustion failure. -/
noncomputable def productFinish (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (i : Fin (t+1)) : Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n) :=
  if i.val = 0 then productTerminal hq F D M n
  else if hi : i.val < t then productHulls (q:=q) (hulls ⟨i.val,hi⟩)
  else Preparation.pure none

/-- Bind the actual measured scale to actual finite continuation stages, retaining its stop. -/
noncomputable def productSamplerHistory (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) M2.LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n))) :
    Preparation (Fin n) M2.LazyLetter (Fin (t+1) × GeneralBoundary.HullOutput (q+1) n) :=
  scale.bind fun i => (productFinish hq F D M hulls i).relabel (fun o => (i,o))

/-- Classical final readout preserves all quantum measurement history. -/
noncomputable def productSampler (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) M2.LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n))) :
    Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n) :=
  (productSamplerHistory hq F D M scale hulls).relabel Prod.snd

/-- Joint measured stop and output probabilities are exactly their adaptive product law. -/
theorem productSamplerHistory_prob (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) M2.LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (x : Word n) (i : Fin (t+1)) (o : GeneralBoundary.HullOutput (q+1) n) :
    (productSamplerHistory hq F D M scale hulls).prob x (i,o) =
      scale.prob x i * (productFinish hq F D M hulls i).prob x o := by
  simp only [productSamplerHistory, Preparation.bind_prob, Preparation.relabel_prob, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Forgetting the retained stop gives the actual adaptive marginal output law. -/
theorem productSampler_prob (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) M2.LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (x : Word n) (o : GeneralBoundary.HullOutput (q+1) n) :
    (productSampler hq F D M scale hulls).prob x o =
      ∑ i, scale.prob x i * (productFinish hq F D M hulls i).prob x o := by
  rw [productSampler, Preparation.relabel_prob, Fintype.sum_prod_type]
  simp only [productSamplerHistory_prob]
  apply Finset.sum_congr rfl
  intro i _
  simpa using productSamplerHistory_prob hq F D M scale hulls x i o

/-- Expected query cost is actual scale work plus measured continuation work. -/
theorem productSampler_cost (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) M2.LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (x : Word n) : (productSampler hq F D M scale hulls).cost x =
      scale.cost x + ∑ i, scale.prob x i * (productFinish hq F D M hulls i).cost x := by
  exact Preparation.bind_cost scale
    (fun i => (productFinish hq F D M hulls i).relabel (fun o => (i,o))) x

end MonoidProduct.FixedHeight.GeneralTerminal
