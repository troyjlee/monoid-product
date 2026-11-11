import MonoidProduct.Tropical.WidthThreeQuery
import MonoidProduct.Tropical.WidthThreeRecords

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Full canonical pure width-three square-root base

The two adjacent canonical records and the complete two-transition record
determine every entry of the actual pure product. Pairing their constructed
duals therefore supplies full canonical clean factors on original addresses.
The separate native endpoint is bounded-error, not a zero-error algorithm.
-/

namespace MonoidProduct.Tropical.WidthThree

open QuantumQueryComplexity
open MonoidProduct.Tropical.LocalQuery

variable {S : Type} [Fintype S] [DecidableEq S]

/-- All nontrivial canonical records of a pure width-three product: adjacent
maxima, then its ordered two-transition maximum with earliest positions and
raw weights. Diagonal and below-diagonal entries are publicly known. -/
noncomputable def widthThreeRecords {m : ℕ} (letter : S → TMat 3) (x : Fin m → S) :
    (MaxRecord m × MaxRecord m) × WithBot PairScore :=
  ((canonicalMaxRecord (fun a => letter a 0 1) x,
    canonicalMaxRecord (fun a => letter a 1 2) x),
    canonicalPairRecord (fun i => letter (x i) 0 1) (fun i => letter (x i) 1 2))

/-- Exact full-output record, retaining the actual product matrix together
with every canonical nontrivial witness and its raw transition weights. -/
noncomputable def canonicalWidthThree {m : ℕ} (letter : S → TMat 3) (x : Fin m → S) :
    TMat 3 × ((MaxRecord m × MaxRecord m) × WithBot PairScore) :=
  (linProd letter m x, widthThreeRecords letter x)

/-- Equal complete canonical records force equal actual pure products. This
uses the proved strict two-transition matrix identity, not an assumed optimizer. -/
theorem widthThreeRecords_determines_product {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} (x y : Fin m → S)
    (h : widthThreeRecords letter x = widthThreeRecords letter y) :
    linProd letter m x = linProd letter m y := by
  have h01 := congrArg (fun p => p.1.1) h
  have h12 := congrArg (fun p => p.1.2) h
  have h02 := congrArg Prod.snd h
  apply (widthThree_matrix_eq_iff (isUtri_linProd (fun a => (hL a).toIsUtri) m x)
    (isUtri_linProd (fun a => (hL a).toIsUtri) m y)).mpr
  refine ⟨?_, ?_, ?_⟩
  · rw [linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide),
      linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide),
      ← maxRecordValue_canonicalMaxRecord (fun a => letter a 0 1) x,
      ← maxRecordValue_canonicalMaxRecord (fun a => letter a 0 1) y]
    exact congrArg maxRecordValue h01
  · rw [linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide),
      linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide),
      ← maxRecordValue_canonicalMaxRecord (fun a => letter a 1 2) x,
      ← maxRecordValue_canonicalMaxRecord (fun a => letter a 1 2) y]
    exact congrArg maxRecordValue h12
  · rw [linProd_pure_widthThree_top_eq hL, linProd_pure_widthThree_top_eq hL,
      ← pairRecordValue_canonicalPairRecord, ← pairRecordValue_canonicalPairRecord]
    exact congrArg pairRecordValue h02

/-- The returned top record projects to the actual top product entry. -/
theorem canonicalWidthThree_top_record_value {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} (x : Fin m → S) :
    pairRecordValue (canonicalWidthThree letter x).2.2 =
      (canonicalWidthThree letter x).1 0 2 := by
  exact (pairRecordValue_canonicalPairRecord _ _).trans
    (linProd_pure_widthThree_top_eq hL m x).symm

/-- Every finite returned top record determines its actual optimal pure path
at the claimed original positions, with precisely those two strict transitions
and both raw transition weights. This connects the computed canonical record
to a genuine path of the full matrix product. -/
theorem canonicalWidthThree_top_record_path {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} (x : Fin m → S)
    (i j : Fin m) (u v : ℝ)
    (h : (canonicalWidthThree letter x).2.2 = (pairScore i j u v : WithBot PairScore)) :
    i < j ∧ widthThreePairPath i j ∈ tpathPure m 0 2 ∧
      tpathStrict (widthThreePairPath i j) = {i, j} ∧
      tpathWeight letter x (widthThreePairPath i j) = (canonicalWidthThree letter x).1 0 2 ∧
      letter (x i) 0 1 = (u : Trop) ∧ letter (x j) 1 2 = (v : Trop) := by
  have hv := (canonicalPairRecord_eq_iff
    (fun i => letter (x i) 0 1) (fun i => letter (x i) 1 2) i j u v).mp h
  refine ⟨hv.1, widthThreePairPath_mem hv.1, tpathStrict_widthThreePairPath hv.1, ?_,
    hv.2.1, hv.2.2.1⟩
  rw [tpathWeight_widthThreePairPath (fun a => (hL a).toIsUtri) x hv.1,
    hv.2.1, hv.2.2.1, ← canonicalWidthThree_top_record_value hL x, h]
  rfl

/-- The absolute clean coefficient for the full canonical pure base. -/
noncomputable def fullDualConstant : ℝ := 32 + pairDualConstant

/-- The full canonical clean coefficient is nonnegative. -/
theorem fullDualConstant_nonneg : 0 ≤ fullDualConstant := by
  unfold fullDualConstant
  linarith [pairDualConstant_nonneg]

open Classical in
/-- A constructed clean dual for every canonical record of the pure
width-three base. This joint record retains raw values without another mask. -/
theorem hasDual_widthThreeRecords (letter : S → TMat 3) (m : ℕ) :
    HasDual (widthThreeRecords (m := m) letter) (fullDualConstant * Real.sqrt m) := by
  have h01 := hasDual_canonicalMaxRecord (fun a => letter a 0 1) m
  have h12 := hasDual_canonicalMaxRecord (fun a => letter a 1 2) m
  have h02 := hasDual_canonicalPairRecord m
    (fun _ a => letter a 0 1) (fun _ a => letter a 1 2)
  have h := hasDual_pair (hasDual_pair h01 h12) h02
  convert h using 1 <;> try rfl
  unfold fullDualConstant
  ring

open Classical in
/-- Unconditional exact clean factors for the full canonical pure width-three
output at absolute cost `fullDualConstant * √m`, including the empty word.
No optimizer, validation, or profile premise remains. -/
theorem hasDual_canonicalWidthThree {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) (m : ℕ) :
    HasDual (canonicalWidthThree (m := m) letter) (fullDualConstant * Real.sqrt m) := by
  apply (hasDual_widthThreeRecords letter m).ofKer
  intro x y
  constructor
  · intro h
    exact Prod.ext (widthThreeRecords_determines_product hL x y h) h
  · exact fun h => congrArg Prod.snd h

open Classical in
/-- Full canonical pure width-three factors on original physical records,
with both vector families identically zero outside the selected arena.
Chronology is local `Fin m` order; an increasing address map also makes the
returned witnesses earliest in the physical-address order. -/
theorem supported_canonicalWidthThree {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read (fun x => canonicalWidthThree letter (fun i => read x (e i)))
      (Set.range e) (fullDualConstant * Real.sqrt m) :=
  supported_of_local he read (hasDual_canonicalWidthThree hL m)

open Classical in
/-- Matrix-value-only factors obtained by an explicitly charged output mask.
Canonical full-output factors above are cheaper and retain the witnesses. -/
theorem hasDual_widthThree {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) (m : ℕ) :
    HasDual (linProd letter m) ((2 * fullDualConstant) * Real.sqrt m) := by
  have h := (hasDual_canonicalWidthThree hL m).postcomp
    (mul_nonneg fullDualConstant_nonneg (Real.sqrt_nonneg _)) Prod.fst
  convert h using 1 <;> try rfl
  ring

open Classical in
/-- A native bounded-error full-record query bound for the full canonical
pure width-three output. Exact clean factors do not mean zero-error execution. -/
theorem canonicalWidthThree_qQueryOn_upper {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    (qQueryOn read (fun x => canonicalWidthThree letter (fun i => read x (e i))) (1/3) : ℝ) ≤
      uniformExtractionConstant * (1 + fullDualConstant * Real.sqrt m) :=
  (supported_canonicalWidthThree hL he read).qQueryOn_upper
    (mul_nonneg fullDualConstant_nonneg (Real.sqrt_nonneg _))

end MonoidProduct.Tropical.WidthThree
