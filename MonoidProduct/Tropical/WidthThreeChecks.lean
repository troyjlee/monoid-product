import MonoidProduct.Tropical.WidthThreeFull

set_option linter.style.header false

/-! Regression and trusted-axiom checks for the full pure width-three base. -/

namespace MonoidProduct.Tropical.WidthThree

open QuantumQueryComplexity
open MonoidProduct.Tropical.LocalQuery

noncomputable section

-- Both finite fields at the same date still cannot form a strict pair.
example (a b : Fin 1 → Trop) : canonicalPairRecord a b = ⊥ := by
  apply (canonicalPairRecord_eq_bot_iff a b).mpr
  intro i j hij
  fin_cases i
  fin_cases j
  exact (lt_irrefl _ hij).elim

-- Empty input has its unique missing pair record.
example (a b : Fin 0 → Trop) : canonicalPairRecord a b = ⊥ := by
  simp [canonicalPairRecord]

-- Missing first or second streams never manufacture finite candidates.
example (m : ℕ) (b : Fin m → Trop) : canonicalPairRecord (fun _ => ⊥) b = ⊥ := by
  simp [canonicalPairRecord_eq_bot_iff]

example (m : ℕ) (a : Fin m → Trop) : canonicalPairRecord a (fun _ => ⊥) = ⊥ := by
  simp [canonicalPairRecord_eq_bot_iff]

-- Full-value independent streams can have huge illegal same-date sums.
-- Only (0,1) is admissible, with genuine value 12 and raw weights 5,7.
example : canonicalPairRecord
    (fun i : Fin 2 => if i = 0 then (5 : ℝ) else (100 : ℝ))
    (fun i : Fin 2 => if i = 0 then (100 : ℝ) else (7 : ℝ)) =
      (pairScore (0 : Fin 2) 1 5 7 : WithBot PairScore) := by
  apply (canonicalPairRecord_eq_iff _ _ 0 1 5 7).mpr
  refine ⟨by decide, by norm_num, by norm_num, ?_⟩
  intro k l
  fin_cases k <;> fin_cases l <;> norm_num [pairRecord, pairScore]

-- Negative finite optima are retained, rather than confused with no trade.
example : canonicalPairRecord (fun _ : Fin 2 => (-5 : ℝ)) (fun _ => (-7 : ℝ)) =
    (pairScore (0 : Fin 2) 1 (-5) (-7) : WithBot PairScore) := by
  apply (canonicalPairRecord_eq_iff _ _ 0 1 (-5) (-7)).mpr
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k l
  fin_cases k <;> fin_cases l <;> norm_num [pairRecord, pairScore]

-- A three-way value tie chooses the earliest first, then earliest second.
example : canonicalPairRecord (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (0 : ℝ)) =
    (pairScore (0 : Fin 3) 1 0 0 : WithBot PairScore) := by
  apply (canonicalPairRecord_eq_iff _ _ 0 1 0 0).mpr
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k l
  fin_cases k <;> fin_cases l <;>
    norm_num [pairRecord, pairScore, Prod.Lex.toLex_le_toLex']

-- Equal optimal sums and indices do not erase distinct raw transition values.
example : pairScore (0 : Fin 2) 1 1 9 ≠ pairScore (0 : Fin 2) 1 2 8 := by
  simp [pairScore_eq_iff]

-- Actual original-record support, with nonconsecutive physical addresses.
example (a b : Fin 3 → Bool → Trop) :
    HasSupportedDual (id : (Fin 6 → Bool) → Fin 6 → Bool)
      (fun x => canonicalPairRecord
        (fun i => a i (x ⟨2*i.val, by omega⟩))
        (fun i => b i (x ⟨2*i.val, by omega⟩)))
      (Set.range (fun i : Fin 3 => (⟨2*i.val, by omega⟩ : Fin 6)))
      (pairDualConstant * Real.sqrt 3) := by
  apply supported_canonicalPairRecord a b
  intro i j h
  apply Fin.ext
  have h := congrArg Fin.val h
  dsimp at h
  omega

-- The complete pure base includes the empty arena at exactly zero load.
open Classical in
example (letter : Bool → TMat 3) (hL : ∀ a, IsPure (letter a)) :
    HasDual (canonicalWidthThree (m := 0) letter) 0 := by
  simpa using hasDual_canonicalWidthThree hL 0

end
end MonoidProduct.Tropical.WidthThree

#print axioms MonoidProduct.Tropical.WidthThree.gain_tag_two_iff
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_maskGain
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_iff
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_bot_iff
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_earliest_first
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_earliest_second
#print axioms MonoidProduct.Tropical.WidthThree.pairRecordValue_canonicalPairRecord
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_canonicalPairRecord
#print axioms MonoidProduct.Tropical.WidthThree.supported_canonicalPairRecord
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_canonicalWidthThree
#print axioms MonoidProduct.Tropical.WidthThree.supported_canonicalWidthThree
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_widthThree
#print axioms MonoidProduct.Tropical.WidthThree.canonicalWidthThree_qQueryOn_upper

#print axioms MonoidProduct.Tropical.WidthThree.canonicalWidthThree_top_record_path
