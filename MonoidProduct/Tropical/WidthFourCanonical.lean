import MonoidProduct.Tropical.LocalQueryRead
import MonoidProduct.Tropical.ProperProductInterface

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Physical oracle transport and paid width-four witness recovery

Public positional tags leave the physical disagreement mask unchanged. After
an exact descriptor selects three addresses, recovering their original records
costs three additional reads. The descriptor and all read records are retained;
this module does not discard history by an uncharged output projection.
-/

namespace MonoidProduct.Tropical.WidthFourCanonical

open QuantumQueryComplexity MonoidProduct.Tropical.LocalQuery

variable {I S X A : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A]

/-- Add a public address tag to every physical record. -/
def positionRead (read : X → I → S) (x : X) (i : I) : I × S := (i, read x i)

/-- Public address tags preserve each physical equality test exactly. -/
theorem positionRead_eq_iff (read : X → I → S) (x y : X) (i : I) :
    positionRead read x i = positionRead read y i ↔ read x i = read y i := by
  simp [positionRead]

/-- A clean factor on position-tagged records transports back to the original
oracle with identical vectors and loads, without an output mask or extra query. -/
theorem hasDualOn_of_positionRead {read : X → I → S} {f : X → A} {C : ℝ}
    (h : HasDualOn (positionRead read) f C) : HasDualOn read f C := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  let P : DualPairOn read K f :=
    { u := Q.u
      v := Q.v
      constraint := fun x y => by
        simpa only [positionRead_eq_iff] using Q.constraint x y }
  exact ⟨K, hK, P, hQ⟩

/-- Restrict a total algorithm over the finite position-tagged alphabet to
honestly tagged words. The original physical alphabet and cost are unchanged. -/
theorem hasDual_tagged_restrict {f : (I → I × S) → A} {C : ℝ}
    (h : HasDual f C) : HasDual (fun x : I → S => f (fun i => (i, x i))) C := by
  apply HasDual.of_hasDualOn_id
  exact hasDualOn_of_positionRead (h.restrictToOn (positionRead id))

variable [Fintype A]

/-- Three optional original-record reads selected by one retained descriptor.
Missing descriptors may select no address, including in empty arenas. -/
def tripleReadTranscript (read : X → I → S) (label : X → A)
    (address : Fin 3 → A → Option I) (x : X) :
    ((A × Option S) × Option S) × Option S :=
  (((label x, selectedRead read label (address 0) x),
    selectedRead read label (address 1) x), selectedRead read label (address 2) x)

/-- Three adaptive original-record queries add at most three to the clean cost.
Every exact descriptor and recovered raw record is retained in the output. -/
theorem hasDualOn_tripleReadTranscript {read : X → I → S} {label : X → A}
    {C : ℝ} (h : HasDualOn read label C) (address : Fin 3 → A → Option I) :
    HasDualOn read (tripleReadTranscript read label address) (C + 3) := by
  have h₁ := dual_append_selectedRead h (address 0)
  have h₂ := dual_append_selectedRead h₁ (fun z => address 1 z.1)
  have h₃ := dual_append_selectedRead h₂ (fun z => address 2 z.1.1)
  convert h₃ using 1 <;> try rfl
  ring

/-- The retained descriptor is directly recoverable from the paid transcript. -/
theorem tripleReadTranscript_label (read : X → I → S) (label : X → A)
    (address : Fin 3 → A → Option I) (x : X) :
    (tripleReadTranscript read label address x).1.1.1 = label x := rfl

end MonoidProduct.Tropical.WidthFourCanonical
