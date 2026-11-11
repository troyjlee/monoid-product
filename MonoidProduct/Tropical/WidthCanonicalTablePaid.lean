import MonoidProduct.Tropical.WidthCanonicalTableTop
import MonoidProduct.Tropical.WidthParametricPathTablesPaid

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
open QuantumQueryComplexity CappedProduct GenericScalar GenericCanonical

variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}

/-- Complete retained induction output: both genuine smaller records, the
actual full matrix, and the paid canonical widest transcript. -/
abbrev CanonicalRecord (H : SmallerOutput S k) (n : ℕ) :=
  (H.Record n × H.Record n) ×
    (TMat (k + 4) × (WithBot CandidateKey × (Fin (k + 3) → Option S)))

/-- Evaluate the retained induction output without dropping queried history. -/
noncomputable def canonicalRecord (H : SmallerOutput S k) {n : ℕ}
    (letter : S → TMat (k + 4)) (x : Fin n → S) : CanonicalRecord H n :=
  ((H.record (fun a => leadingPrincipal (letter a)) x,
    H.record (fun a => trailingPrincipal (letter a)) x), matrixTopRecords letter x)

/-- The additive coefficient for both smaller outputs and current canonical
matrix output. Same-width scalar threshold factors remain explicit in F. -/
noncomputable def canonicalRecordConstant (H : SmallerOutput S k) (F : Factors (k + 1)) : ℝ :=
  2 * H.coefficient + fullDualConstant F + scalarDualConstant F + (k + 3 : ℕ)

open Classical in
/-- The complete retained induction output has the sum of its genuine costs;
no output projection or assumed current full-table factor occurs. -/
theorem canonicalRecord_hasDual (H : SmallerOutput S k) (F : Factors (k + 1))
    {n : ℕ} {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a)) :
    HasDual (canonicalRecord (n := n) H letter)
      (canonicalRecordConstant H F * Real.sqrt n) := by
  have ha := H.factor (m := n) (fun a => (hL a).leadingPrincipal)
  have hb := H.factor (m := n) (fun a => (hL a).trailingPrincipal)
  have hc := matrixTopRecords_hasDual F hL n
  have h := hasDual_pair (hasDual_pair ha hb) hc
  convert h using 1 <;> first | rfl | (unfold canonicalRecordConstant; push_cast; ring)

/-- Decode all original current-width paths from the retained record only. -/
noncomputable def canonicalRecordTable {H : SmallerOutput S k} (D : PathReadout H)
    {n : ℕ} (r : CanonicalRecord H n) : FullTable (k + 4) n :=
  canonicalFullTable (D.decode r.1.1) (D.decode r.1.2) r.2.1 r.2.2.1

/-- The retained induction output supplies every finite original path using
only the two previous-width readouts and the proved canonical tuple decoder. -/
theorem canonicalRecordTable_valid {H : SmallerOutput S k} (D : PathReadout H)
    {n : ℕ} {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (x : Fin n → S) : (canonicalRecordTable D (canonicalRecord H letter x)).Valid letter x :=
  canonicalFullTable_valid hL (D.valid (fun a => (hL a).leadingPrincipal) x)
    (D.valid (fun a => (hL a).trailingPrincipal) x)

/-- A genuine successor smaller-output interface, retaining its full paid
history; its only analytic premises are the previous output and Factors. -/
noncomputable def canonicalSuccessor (H : SmallerOutput S k) (F : Factors (k + 1)) :
    SmallerOutput S (k + 1) where
  Record := CanonicalRecord H
  record := canonicalRecord H
  coefficient := canonicalRecordConstant H F
  nonneg := by
    unfold canonicalRecordConstant
    have := H.nonneg
    have := fullDualConstant_nonneg F
    have := scalarDualConstant_nonneg F
    positivity
  factor := by
    classical
    intro n letter hL
    convert canonicalRecord_hasDual H F hL using 1
  determines := by
    intro n letter x y h
    exact congrArg (fun r => r.2.1) h

/-- The successor output also has a concrete word-independent full-path
readout, closing the path-output part of the induction step. -/
noncomputable def canonicalSuccessorReadout {H : SmallerOutput S k} (D : PathReadout H)
    (F : Factors (k + 1)) : PathReadout (canonicalSuccessor H F) where
  decode := canonicalRecordTable D
  valid := fun hL x => canonicalRecordTable_valid D hL x

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
