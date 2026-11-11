import MonoidProduct.Tropical.Breadth
import MonoidProduct.Tropical.ExactHistory

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Concrete square-root clean factors on original addresses

The width-two value base in `constant.tex`, Section `sec:unitriangular-candidate`,
is ordinary maximum finding. We instantiate the existing weighted random-scan
MAX dual, rather than assume a local cost profile. Both vector families are
supported on the selected original full-record addresses. The same construction
supplies all proper entries of a width-three product for twice the cost.

The outputs here are matrix **values**, not canonical attaining paths or their
validation records. These are exact two-family factorizations, not zero-error
quantum algorithms. No width-three top-entry bound or higher-width recurrence
is asserted.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity
open scoped BigOperators

variable {I S X A : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [DecidableEq A]

/-- A clean two-family solution, including zero support outside the specified
set of original query addresses. The load bounds apply to both families. -/
def HasSupportedDual (read : X → I → S) (f : X → A) (support : Set I) (C : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Q : DualPairOn read K f),
    Q.IsCostLe C ∧ ∀ x i k, i ∉ support → Q.u x i k = 0 ∧ Q.v x i k = 0

/-- Forgetting support retains the actual clean dual solution. -/
theorem HasSupportedDual.hasDualOn {read : X → I → S} {f : X → A}
    {support : Set I} {C : ℝ} (h : HasSupportedDual read f support C) :
    HasDualOn read f C := by
  obtain ⟨K, hK, Q, hcost, _⟩ := h
  exact ⟨K, hK, Q, hcost⟩

/-- Supported concrete factors provide constant profiles for exact-history
composition, without changing the physical read map. -/
theorem HasSupportedDual.hasProfile {read : X → I → S} {f : X → A}
    {support : Set I} {C : ℝ} (h : HasSupportedDual read f support C) :
    ExactHistory.HasProfile read f (fun _ => C) :=
  ExactHistory.HasProfile.of_hasDualOn h.hasDualOn

/-- A local dual on a finite arena lifts to the original record addresses.
Injectivity preserves both loads, and the actual vectors vanish off the arena.
The promise domain and its physical oracle remain arbitrary. -/
theorem supported_of_local {J : Type} [Fintype J] [DecidableEq J]
    {e : J → I} (he : Function.Injective e) (read : X → I → S)
    {f : (J → S) → A} {C : ℝ} (h : HasDual f C) :
    HasSupportedDual read (fun x => f (fun j => read x (e j))) (Set.range e) C := by
  obtain ⟨K, hK, Q, hQ⟩ := h.restrictToOn (fun x j => read x (e j))
  refine ⟨K, hK, Q.pullbackCoord he, Q.pullbackCoord_isCostLe he hQ, ?_⟩
  intro x i k hi
  have hnot : ∀ j, e j ≠ i := fun j hj => hi ⟨j, hj⟩
  constructor <;> exact spread_eq_zero hnot _

/-- A finite supremum of one field per full record has clean cost `24√m`,
uniformly in the finite record alphabet and in the numerical field values.
The empty arena has value bottom and cost zero. -/
theorem hasDual_sup_field {J B : Type} [Fintype J] [DecidableEq J]
    [DecidableEq B] [LinearOrder B] [OrderBot B] (field : S → B) :
    HasDual (fun x : J → S => Finset.univ.sup fun j => field (x j))
      (24 * Real.sqrt (Fintype.card J)) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    let := hJ
    simpa using (hasDual_const (f := fun x : J → S =>
      Finset.univ.sup fun j => field (x j)) (fun x y => by simp))
  | inr hJ =>
    let := hJ
    have h := hasDual_maxMap_block' (ι := J) (e := id) Function.injective_id field
    refine h.ofEq fun x => ?_
    apply le_antisymm
    · exact maxFun_le fun j => Finset.le_sup (f := fun j => field (x j)) (Finset.mem_univ j)
    · exact Finset.sup_le fun j _ => le_maxFun (fun j => field (x j)) j

/-- Every adjacent product entry is an actual local square-root clean function.
This applies to arbitrary unitriangular letters, not only pure letters. -/
theorem hasDual_adjacent {k : ℕ} {letter : S → TMat k}
    (hL : ∀ a, IsUtri (letter a)) {s t : Fin k}
    (hst : (t : ℕ) = (s : ℕ) + 1) (m : ℕ) :
    HasDual (fun x => linProd letter m x s t) (24 * Real.sqrt m) := by
  have h := hasDual_sup_field (J := Fin m) (fun a => letter a s t)
  simpa only [Fintype.card_fin] using
    h.ofEq (fun x => (linProd_apply_adjacent hL hst m x).symm)

/-- In width two the one strict entry determines the entire product matrix.
Thus a full matrix **value** does not incur output postprocessing overhead. -/
theorem widthTwo_product_eq_iff {letter : S → TMat 2}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} (x y : Fin m → S) :
    linProd letter m x = linProd letter m y ↔
      linProd letter m x 0 1 = linProd letter m y 0 1 := by
  constructor
  · intro h; rw [h]
  · intro h
    apply tmat_ext_of_isUtri (isUtri_linProd hL m x) (isUtri_linProd hL m y)
    intro s t hst
    have hs : s = 0 := by apply Fin.ext; have := t.isLt; change s.val = 0; omega
    have ht : t = 1 := by apply Fin.ext; have := t.isLt; change t.val = 1; omega
    simpa [hs, ht] using h

/-- The full width-two product has clean cost `24√m`, including the empty word.
The proof uses the concrete MAX dual and exact equality of output kernels. -/
theorem hasDual_widthTwo {letter : S → TMat 2}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) :
    HasDual (linProd letter m) (24 * Real.sqrt m) := by
  classical
  exact (hasDual_adjacent hL (s := 0) (t := 1) (by decide) m).ofKer
    (fun x y => (widthTwo_product_eq_iff hL x y).symm)

/-- Concrete full width-two factors on original physical addresses.
The local ordering is the order of `Fin m`; any injective address map is allowed.
Both loads are at most `24√m`, and both families are zero at every other address. -/
theorem supported_widthTwo {letter : S → TMat 2}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read (fun x => linProd letter m (fun j => read x (e j)))
      (Set.range e) (24 * Real.sqrt m) := by
  classical
  exact supported_of_local he read (hasDual_widthTwo hL m)

/-- Concrete factors for an adjacent entry, with physical
support contained in the queried interval. No query is charged to a logical block index. -/
theorem supported_adjacent {k : ℕ} {letter : S → TMat k}
    (hL : ∀ a, IsUtri (letter a)) {s t : Fin k}
    (hst : (t : ℕ) = (s : ℕ) + 1) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read (fun x => linProd letter m (fun j => read x (e j)) s t)
      (Set.range e) (24 * Real.sqrt m) := by
  classical
  exact supported_of_local he read (hasDual_adjacent hL hst m)

/-- Pairing finite-range outputs costs the sum of their clean costs, even when
both ambient output types are infinite. Only the finite image is tagged. -/
theorem hasDual_pair {B : Type} [DecidableEq B] {f : (I → S) → A}
    {g : (I → S) → B} {C D : ℝ} (hf : HasDual f C) (hg : HasDual g D) :
    HasDual (fun x => (f x, g x)) (C + D) := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let f₀ : (I → S) → Set.range f := fun x => ⟨f x, x, rfl⟩
  have hf₀ : HasDual f₀ C := hf.ofKer fun x y => Subtype.ext_iff.symm
  apply HasDual.of_hasDualOn_id
  exact (hf₀.hasDualOn.pair hg.hasDualOn).ofKer fun x y => by
    simp only [Prod.mk.injEq, f₀, Subtype.ext_iff]

/-- The proper width-three matrix value: its only non-proper entry `(0,2)` is
replaced by bottom. This retains both adjacent entries and all known entries. -/
noncomputable def properWidthThree (M : TMat 3) : TMat 3 :=
  fun s t => if s = 0 ∧ t = 2 then ⊥ else M s t

/-- On unitriangular matrices the proper width-three output has exactly the
same equality kernel as the pair of adjacent entries. -/
theorem properWidthThree_eq_iff {M N : TMat 3} (hM : IsUtri M) (hN : IsUtri N) :
    properWidthThree M = properWidthThree N ↔
      (M 0 1, M 1 2) = (N 0 1, N 1 2) := by
  constructor
  · intro h
    apply Prod.ext
    · simpa [properWidthThree] using congrFun (congrFun h 0) 1
    · simpa [properWidthThree] using congrFun (congrFun h 1) 2
  · intro h
    have h01 : M 0 1 = N 0 1 := congrArg Prod.fst h
    have h12 : M 1 2 = N 1 2 := congrArg Prod.snd h
    funext s t
    fin_cases s <;> fin_cases t <;>
      simp [properWidthThree, hM.diag, hN.diag,
        hM.below 1 0 (by decide), hM.below 2 0 (by decide), hM.below 2 1 (by decide),
        hN.below 1 0 (by decide), hN.below 2 0 (by decide), hN.below 2 1 (by decide),
        h01, h12]

/-- All proper width-three product values have concrete clean cost `48√m`.
This does not include the ordered two-transition top objective or witnesses. -/
theorem hasDual_properWidthThree {letter : S → TMat 3}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) :
    HasDual (fun x => properWidthThree (linProd letter m x)) (48 * Real.sqrt m) := by
  classical
  have h01 := hasDual_adjacent hL (s := 0) (t := 1) (by decide) m
  have h12 := hasDual_adjacent hL (s := 1) (t := 2) (by decide) m
  have h := (hasDual_pair h01 h12).ofKer fun x y =>
    (properWidthThree_eq_iff (isUtri_linProd hL m x) (isUtri_linProd hL m y)).symm
  convert h using 1; ring

/-- Proper width-three factors lifted to original full-record addresses, with
zero support elsewhere and both clean loads bounded by `48√m`. -/
theorem supported_properWidthThree {letter : S → TMat 3}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read
      (fun x => properWidthThree (linProd letter m (fun j => read x (e j))))
      (Set.range e) (48 * Real.sqrt m) := by
  classical
  exact supported_of_local he read (hasDual_properWidthThree hL m)

end MonoidProduct.Tropical.LocalQuery
