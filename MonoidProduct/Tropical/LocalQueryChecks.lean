import MonoidProduct.Tropical.LocalQueryQuantum

set_option linter.style.header false

/-! Regression and axiom checks for the concrete physical-address clean bases. -/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

noncomputable section

private def tieField (a : Fin 3) : Trop := if a = 0 then ⊥ else (7 : ℝ)

-- A missing field cannot win. Among the tied finite maxima, position 1 wins.
example : canonicalMaxRecord tieField (fun i : Fin 3 => i) = finiteMaxRecord 7 1 := by
  apply (canonicalMaxRecord_eq_iff tieField _ 1 7).2
  refine ⟨by norm_num [tieField], ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [tieField]
  · intro j hj; fin_cases j <;> norm_num [tieField] at *

-- An equally good but later proposed witness is rejected by canonicality.
example : canonicalMaxRecord tieField (fun i : Fin 3 => i) ≠ finiteMaxRecord 7 2 := by
  intro h
  have hearly := ((canonicalMaxRecord_eq_iff tieField _ 2 7).1 h).2.2
    1 (by norm_num [tieField])
  norm_num at hearly

-- All-missing and empty inputs have the same unique missing label.
example (m : ℕ) (x : Fin m → Bool) : canonicalMaxRecord (fun _ : Bool => ⊥) x = ⊥ := by
  exact (canonicalMaxRecord_eq_bot_iff _ _).2 fun _ => rfl

example (field : Bool → Trop) (x : Fin 0 → Bool) : canonicalMaxRecord field x = ⊥ := by
  apply (canonicalMaxRecord_eq_bot_iff _ _).2
  intro i; exact Fin.elim0 i

-- Negative finite values are not replaced by the tropical diagonal's zero.
example : canonicalMaxRecord (fun a : Bool => if a then (-1 : ℝ) else (-3 : ℝ))
    (fun i : Fin 2 => decide (i = 1)) = finiteMaxRecord (-1) 1 := by
  apply (canonicalMaxRecord_eq_iff _ _ 1 (-1)).2
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j hj; fin_cases j <;> norm_num at *

-- The public empty-arena bound is exactly zero, not an additive constant.
example (letter : Bool → TMat 2) (hL : ∀ a, IsUtri (letter a)) :
    HasDual (canonicalWidthTwo (m := 0) letter) 0 := by
  simpa using hasDual_canonicalWidthTwo hL 0

-- Physical support can be a strict subset: even positions in a larger word.
example (letter : Bool → TMat 2) (hL : ∀ a, IsUtri (letter a)) :
    HasSupportedDual (id : (Fin 6 → Bool) → Fin 6 → Bool)
      (fun x => canonicalWidthTwo letter (fun j : Fin 3 => x ⟨2 * j.val, by omega⟩))
      (Set.range (fun j : Fin 3 => (⟨2 * j.val, by omega⟩ : Fin 6)))
      (16 * Real.sqrt 3) := by
  apply supported_canonicalWidthTwo hL
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  dsimp at this
  omega

end

end MonoidProduct.Tropical.LocalQuery

#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthTwo
#print axioms MonoidProduct.Tropical.LocalQuery.supported_properWidthThree
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalMaxRecord_eq_bot_iff
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalMaxRecord_eq_iff
#print axioms MonoidProduct.Tropical.LocalQuery.supported_canonicalWidthTwo
#print axioms MonoidProduct.Tropical.LocalQuery.supported_canonicalProperWidthThree
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalWidthTwo_qQueryOn_upper
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalProperWidthThree_qQueryOn_upper
