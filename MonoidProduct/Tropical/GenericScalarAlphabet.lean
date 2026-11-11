import MonoidProduct.Tropical.GenericScalarFactors
import MonoidProduct.Tropical.Unitriangular

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # A length-independent scalar alphabet

The graded unitriangular invariant gives one finite alphabet for every product
and every crossing product, at every recursive depth. No clipping or numerical
search is used.
-/
namespace MonoidProduct.Tropical.GenericScalar
open WidthFourScalar

variable {S A : Type} [Fintype S] [DecidableEq S] {k : ℕ}

/-- Pure arbitrary-width letters bundled as unitriangular matrices. -/
def bundledLetter (letter : S → TMat (k + 3)) (hL : ∀ a, IsPure (letter a)) : S → UTrop (k + 3) :=
  fun a => UTrop.mk (letter a) (hL a).toIsUtri

/-- One exact ordered scalar type for all lengths, layouts, and recursive
depths of a fixed pure arbitrary-width letter alphabet. -/
abbrev ScalarEntry (letter : S → TMat (k + 3)) (hL : ∀ a, IsPure (letter a)) :=
  {v : Trop // v ∈ utropEntrySums (bundledLetter letter hL) (k + 2)}

/-- The length-independent scalar alphabet is finite. -/
noncomputable instance scalarEntry_fintype (letter : S → TMat (k + 3))
    (hL : ∀ a, IsPure (letter a)) : Fintype (ScalarEntry letter hL) :=
  (utropEntrySums_finite (bundledLetter letter hL) (k + 2)).fintype

/-- Bottom provides an incumbent even when the input alphabet is empty. -/
instance scalarEntry_nonempty (letter : S → TMat (k + 3))
    (hL : ∀ a, IsPure (letter a)) : Nonempty (ScalarEntry letter hL) :=
  ⟨⟨⊥, bot_mem_utropEntrySums _ _⟩⟩

variable {I : Type} {letter : S → TMat (k + 3)}

/-- Every mapped product top lies in the same finite alphabet, independently
of the word length and the physical address map. -/
theorem top_mem_entrySums (hL : ∀ a, IsPure (letter a)) {m : ℕ}
    (e : Fin m → I) (x : I → S) :
    linProd letter m (fun i => x (e i)) 0 (Fin.last (k + 2)) ∈
      utropEntrySums (bundledLetter letter hL) (k + 2) :=
  entry_mem _ (entryInv_linProd _ letter (fun a => (hL a).toIsUtri)
    (entryInv_letter (bundledLetter letter hL)) m (fun i => x (e i))) 0 (Fin.last (k + 2))

/-- Every actual crossing top lies in the very same finite alphabet as all
child tops, without bounding the number or length of children. -/
theorem crossing_mem_entrySums (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : Fin b → Fin m → I) (x : I → S) :
    crossingValue letter e x ∈ utropEntrySums (bundledLetter letter hL) (k + 2) := by
  let M := fun a => linProd letter m (fun i => x (e a i))
  have hM : ∀ a, IsUtri (M a) := fun _ => isUtri_linProd (fun a => (hL a).toIsUtri) _ _
  have hInv : ∀ a, UTrop.EntryInv (bundledLetter letter hL) (UTrop.mk (M a) (hM a)) :=
    fun a => entryInv_linProd _ letter (fun a => (hL a).toIsUtri)
      (entryInv_letter (bundledLetter letter hL)) m (fun i => x (e a i))
  exact entry_mem _ (entryInv_linProd _ (fun a => PureOptimizationSplit.eraseTop (M a))
    (fun a => PureOptimizationSplit.isUtri_eraseTop (hM a))
    (fun a => entryInv_eraseTop _ (hM a) (hInv a)) b id) 0 (Fin.last (k + 2))

/-- Exact top encoding in the length-independent output type. -/
noncomputable def encodeTop (hL : ∀ a, IsPure (letter a)) {m : ℕ}
    (e : Fin m → I) (x : I → S) : ScalarEntry letter hL :=
  ⟨linProd letter m (fun i => x (e i)) 0 (Fin.last (k + 2)), top_mem_entrySums hL e x⟩

/-- Exact crossing encoding in the same length-independent output type. -/
noncomputable def encodeCross (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : Fin b → Fin m → I) (x : I → S) : ScalarEntry letter hL :=
  ⟨crossingValue letter e x, crossing_mem_entrySums hL e x⟩

/-- Top encoding preserves the original numerical value exactly. -/
@[simp] theorem encodeTop_val (hL : ∀ a, IsPure (letter a)) {m : ℕ}
    (e : Fin m → I) (x : I → S) :
    (encodeTop hL e x).val = linProd letter m (fun i => x (e i)) 0 (Fin.last (k + 2)) := rfl

/-- Crossing encoding preserves the original numerical value exactly. -/
@[simp] theorem encodeCross_val (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : Fin b → Fin m → I) (x : I → S) :
    (encodeCross hL e x).val = crossingValue letter e x := rfl

end MonoidProduct.Tropical.GenericScalar
