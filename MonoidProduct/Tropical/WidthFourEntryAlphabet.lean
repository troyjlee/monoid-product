import MonoidProduct.Tropical.WidthFourCrossingCalls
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
namespace MonoidProduct.Tropical.WidthFourScalar

variable {S A : Type} [Fintype S] [DecidableEq S] {k : ℕ}

/-- The identity satisfies the graded invariant for any original alphabet. -/
theorem entryInv_one (letter : S → UTrop k) : UTrop.EntryInv letter 1 := by
  intro s t _
  by_cases h : s = t
  · subst t
    simp only [UTrop.val_one, tone, ite_true]
    exact zero_mem_utropEntrySums _ _
  · simp only [UTrop.val_one, tone, ite_eq_right h]
    exact bot_mem_utropEntrySums _ _

/-- Every original letter satisfies its own graded entry invariant. -/
theorem entryInv_letter (letter : S → UTrop k) (a : S) :
    UTrop.EntryInv letter (letter a) := by
  intro s t hst
  rcases hst.lt_or_eq with hlt | rfl
  · refine utropEntrySums_mono letter (d := 1) ?_
      (Set.mem_insert_of_mem _ ⟨[(a, s, t)], by simp, by simp⟩)
    have := Fin.lt_def.1 hlt
    omega
  · rw [(letter a).isUtri.diag]
    exact zero_mem_utropEntrySums _ _

/-- Arbitrarily long products of invariant matrices retain the same graded
invariant over the original alphabet. -/
theorem entryInv_linProd (letter : S → UTrop k) (M : A → TMat k)
    [Fintype A] [DecidableEq A]
    (hM : ∀ a, IsUtri (M a))
    (hInv : ∀ a, UTrop.EntryInv letter (UTrop.mk (M a) (hM a)))
    (n : ℕ) (x : Fin n → A) :
    UTrop.EntryInv letter (UTrop.mk (linProd M n x) (isUtri_linProd hM n x)) := by
  induction n with
  | zero => exact entryInv_one letter
  | succ n ih =>
    exact UTrop.entryInv_mul letter (ih (fun i => x i.castSucc))
      (hInv (x (Fin.last n)))

/-- Every entry of an invariant matrix belongs to the same finite alphabet
of sums of at most width minus one original entries. -/
theorem entry_mem (letter : S → UTrop k) {M : UTrop k}
    (hM : UTrop.EntryInv letter M) (i j : Fin k) :
    M.val i j ∈ utropEntrySums letter (k - 1) := by
  rcases lt_or_ge j i with hji | hij
  · rw [M.isUtri.below i j hji]
    exact bot_mem_utropEntrySums _ _
  · apply utropEntrySums_mono letter (d := j.val - i.val) _ (hM i j hij)
    have := j.isLt
    omega

/-- Removing the full top preserves the graded invariant, because bottom
belongs to every grade of the original finite alphabet. -/
theorem entryInv_eraseTop (letter : S → UTrop (k + 2)) {M : TMat (k + 2)}
    (hM : IsUtri M) (hInv : UTrop.EntryInv letter (UTrop.mk M hM)) :
    UTrop.EntryInv letter (UTrop.mk (PureOptimizationSplit.eraseTop M)
      (PureOptimizationSplit.isUtri_eraseTop hM)) := by
  intro i j hij
  change PureOptimizationSplit.eraseTop M i j ∈ _
  unfold PureOptimizationSplit.eraseTop
  split
  · exact bot_mem_utropEntrySums _ _
  · exact hInv i j hij

/-- Pure width-four letters bundled as unitriangular matrices. -/
def bundledLetter (letter : S → TMat 4) (hL : ∀ a, IsPure (letter a)) : S → UTrop 4 :=
  fun a => UTrop.mk (letter a) (hL a).toIsUtri

/-- One exact ordered scalar type for all lengths, layouts, and recursive
depths of a fixed pure width-four letter alphabet. -/
abbrev ScalarEntry (letter : S → TMat 4) (hL : ∀ a, IsPure (letter a)) :=
  {v : Trop // v ∈ utropEntrySums (bundledLetter letter hL) 3}

/-- The length-independent scalar alphabet is finite. -/
noncomputable instance scalarEntry_fintype (letter : S → TMat 4)
    (hL : ∀ a, IsPure (letter a)) : Fintype (ScalarEntry letter hL) :=
  (utropEntrySums_finite (bundledLetter letter hL) 3).fintype

/-- Bottom provides an incumbent even when the input alphabet is empty. -/
instance scalarEntry_nonempty (letter : S → TMat 4)
    (hL : ∀ a, IsPure (letter a)) : Nonempty (ScalarEntry letter hL) :=
  ⟨⟨⊥, bot_mem_utropEntrySums _ _⟩⟩

variable {I : Type} {letter : S → TMat 4}

/-- Every mapped product top lies in the same finite alphabet, independently
of the word length and the physical address map. -/
theorem top_mem_entrySums (hL : ∀ a, IsPure (letter a)) {m : ℕ}
    (e : Fin m → I) (x : I → S) :
    linProd letter m (fun i => x (e i)) 0 3 ∈
      utropEntrySums (bundledLetter letter hL) 3 :=
  entry_mem _ (entryInv_linProd _ letter (fun a => (hL a).toIsUtri)
    (entryInv_letter (bundledLetter letter hL)) m (fun i => x (e i))) 0 3

/-- Every actual crossing top lies in the very same finite alphabet as all
child tops, without bounding the number or length of children. -/
theorem crossing_mem_entrySums (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : Fin b → Fin m → I) (x : I → S) :
    crossingValue letter e x ∈ utropEntrySums (bundledLetter letter hL) 3 := by
  let M := fun a => linProd letter m (fun i => x (e a i))
  have hM : ∀ a, IsUtri (M a) := fun _ => isUtri_linProd (fun a => (hL a).toIsUtri) _ _
  have hInv : ∀ a, UTrop.EntryInv (bundledLetter letter hL) (UTrop.mk (M a) (hM a)) :=
    fun a => entryInv_linProd _ letter (fun a => (hL a).toIsUtri)
      (entryInv_letter (bundledLetter letter hL)) m (fun i => x (e a i))
  exact entry_mem _ (entryInv_linProd _ (fun a => PureOptimizationSplit.eraseTop (M a))
    (fun a => PureOptimizationSplit.isUtri_eraseTop (hM a))
    (fun a => entryInv_eraseTop _ (hM a) (hInv a)) b id) 0 3

/-- Exact top encoding in the length-independent output type. -/
noncomputable def encodeTop (hL : ∀ a, IsPure (letter a)) {m : ℕ}
    (e : Fin m → I) (x : I → S) : ScalarEntry letter hL :=
  ⟨linProd letter m (fun i => x (e i)) 0 3, top_mem_entrySums hL e x⟩

/-- Exact crossing encoding in the same length-independent output type. -/
noncomputable def encodeCross (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : Fin b → Fin m → I) (x : I → S) : ScalarEntry letter hL :=
  ⟨crossingValue letter e x, crossing_mem_entrySums hL e x⟩

/-- Top encoding preserves the original numerical value exactly. -/
@[simp] theorem encodeTop_val (hL : ∀ a, IsPure (letter a)) {m : ℕ}
    (e : Fin m → I) (x : I → S) :
    (encodeTop hL e x).val = linProd letter m (fun i => x (e i)) 0 3 := rfl

/-- Crossing encoding preserves the original numerical value exactly. -/
@[simp] theorem encodeCross_val (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : Fin b → Fin m → I) (x : I → S) :
    (encodeCross hL e x).val = crossingValue letter e x := rfl

end MonoidProduct.Tropical.WidthFourScalar
