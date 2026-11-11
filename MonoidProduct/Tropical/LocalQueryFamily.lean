import MonoidProduct.Tropical.LocalQueryBase

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.LocalQuery
open QuantumQueryComplexity
open scoped BigOperators

/-- Dependent finite families add clean costs, without a postprocessing factor.
The output remains the exact entire family. -/
theorem hasDual_family {I S J : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {A : J → Type} [∀ j, DecidableEq (A j)]
    (f : (I → S) → ∀ j, A j) (C : J → ℝ)
    (hf : ∀ j, HasDual (fun x => f x j) (C j)) :
    HasDual f (∑ j, C j) := by
  classical
  have hs : ∀ s : Finset J,
      HasDual (fun x (j : {j // j ∈ s}) => f x j) (∑ j ∈ s, C j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (hasDual_const
        (f := fun x (j : {j // j ∈ (∅ : Finset J)}) => f x j)
        (fun x y => by funext j; exact False.elim (Finset.notMem_empty _ j.property)))
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply (hasDual_pair (hf a) ih).ofKer
      intro x y
      constructor
      · intro h
        funext j
        rcases Finset.mem_insert.mp j.property with hj | hj
        · rw [hj]
          exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩
      · intro h
        apply Prod.ext
        · exact congrFun h ⟨a, Finset.mem_insert_self _ _⟩
        · funext j
          exact congrFun h ⟨j, Finset.mem_insert_of_mem j.property⟩
  exact (hs Finset.univ).ofKer fun x y => by
    constructor
    · intro h; funext j; exact congrFun h ⟨j, Finset.mem_univ _⟩
    · intro h; rw [h]

end MonoidProduct.Tropical.LocalQuery
