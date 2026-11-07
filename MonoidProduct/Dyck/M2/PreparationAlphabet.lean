import MonoidProduct.Infix.CappedQueryRestriction
import QuantumQueryComplexity.FirstDiff

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Public coordinate-dependent alphabet maps for preparations

A logical symbol is a public function of a single physical symbol. Its
input-difference factor is retained explicitly, preventing spurious terms
when two physical symbols have equal logical images. The state and every
outcome probability are unchanged; the query load increases by at most two.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix.QueryGram
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

variable {I S T O : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype O] [DecidableEq O]

/-- Change each queried symbol by a public coordinate-dependent map, with
constant physical query overhead and the original retained-history law. -/
noncomputable def mapPreparationAlphabet (P : Preparation I T O)
    (f : I → S → T) : Preparation I S O where
  H := P.H
  K := P.K × Option T
  state x := P.state (fun i => f i (x i))
  readout := P.readout
  u x i := tensor (P.u (fun j => f j (x j)) i) (phiVec (f i (x i)))
  v x i := tensor (P.v (fun j => f j (x j)) i) (psiVec (f i (x i)))
  cost x := 2 * P.cost (fun i => f i (x i))
  norm x := P.norm _
  constraint x y := by
    rw [← P.constraint (fun i => f i (x i)) (fun i => f i (y i))]
    unfold filteredSum
    apply Finset.sum_congr rfl
    intro i _
    change (if x i = y i then 0 else
      dot (tensor (P.u (fun j => f j (x j)) i) (phiVec (f i (x i))))
        (tensor (P.v (fun j => f j (y j)) i) (psiVec (f i (y i))))) = _
    rw [dot_tensor]
    have he : dot (phiVec (f i (x i))) (psiVec (f i (y i))) =
        if f i (x i) = f i (y i) then 0 else 1 := sum_phiVec_mul_psiVec _ _
    rw [he]
    by_cases h : x i = y i
    · simp [h]
    · by_cases h' : f i (x i) = f i (y i) <;> simp [h, h', dot]
  load_u x := by
    simp only [dot_tensor]
    have he (i : I) : dot (phiVec (f i (x i))) (phiVec (f i (x i))) = 2 :=
      sum_phiVec_sq _
    simp_rw [he]
    rw [← Finset.sum_mul]
    have h := P.load_u (fun i => f i (x i))
    linarith
  load_v x := by
    simp only [dot_tensor]
    have he (i : I) : dot (psiVec (f i (x i))) (psiVec (f i (x i))) = 2 :=
      sum_psiVec_sq _
    simp_rw [he]
    rw [← Finset.sum_mul]
    have h := P.load_v (fun i => f i (x i))
    linarith

/-- Public alphabet changes preserve the complete measured output law. -/
theorem mapPreparationAlphabet_prob (P : Preparation I T O) (f : I → S → T)
    (x : I → S) (o : O) :
    (mapPreparationAlphabet P f).prob x o = P.prob (fun i => f i (x i)) o := rfl

/-- The physical cost certificate has only a factor-two simulation overhead. -/
theorem mapPreparationAlphabet_cost (P : Preparation I T O) (f : I → S → T)
    (x : I → S) :
    (mapPreparationAlphabet P f).cost x = 2 * P.cost (fun i => f i (x i)) := rfl

end MonoidProduct.M2
