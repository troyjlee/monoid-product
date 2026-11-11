import MonoidProduct.Tropical.SaturationFactorsWidthFour

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Retained smaller-width outputs determine all proper entries

Two contiguous principal products determine every entry except the widest
strict entry. The retained outputs may include canonical witnesses. Pairing
such outputs has additive clean cost on the unchanged physical oracle; no
matrix projection is charged. The pure four-state instance is constructed
from the full canonical three-state factors.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

/-- The matrix of proper entries, with only the widest strict entry erased. -/
def properEntries {k : ℕ} (M : TMat (k + 2)) : TMat (k + 2) :=
  fun s t => if s = 0 ∧ t = Fin.last (k + 1) then ⊥ else M s t

/-- Two overlapping contiguous restrictions determine all proper entries of a
unitriangular matrix, independently of its dimension. -/
theorem properEntries_eq_of_principals {k : ℕ} {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N)
    (hl : leadingPrincipal M = leadingPrincipal N)
    (hr : trailingPrincipal M = trailingPrincipal N) :
    properEntries M = properEntries N := by
  funext s t
  unfold properEntries
  split
  · rfl
  · rename_i htop
    rcases lt_trichotomy s t with hst | rfl | hts
    · by_cases ht : t = Fin.last (k + 1)
      · have hs : s ≠ 0 := fun hs => htop ⟨hs, ht⟩
        have hsuc : (s.pred hs).succ = s := Fin.succ_pred s hs
        rw [← hsuc]
        let s' := s.pred hs
        subst t
        exact congrFun (congrFun hr s') (Fin.last k)
      · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
        have hs : s ≠ Fin.last (k + 1) := by
          intro hs
          subst s
          exact (not_lt_of_ge (Fin.le_last _)) hst
        obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr hs
        exact congrFun (congrFun hl s') t'
    · rw [hM.diag, hN.diag]
    · rw [hM.below _ _ hts, hN.below _ _ hts]

variable {I S X A B : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A] [DecidableEq B]

/-- A retained output has an actual supported clean factor and determines a
specified matrix value. The output can retain canonical records; this interface
does not assume any solver exists at an arbitrary width. -/
structure ProductFactor {k : ℕ} (read : X → I → S) (value : X → TMat k)
    (output : X → A) (support : Set I) (C : ℝ) : Prop where
  factor : HasSupportedDual read output support C
  determines : ∀ x y, output x = output y → value x = value y

/-- Retaining two smaller-width outputs gives additive cost and determines
all proper entries of the actual larger product, with no output mask. -/
theorem ProductFactor.pair_proper {k m : ℕ} {letter : S → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (word : X → Fin m → S)
    {read : X → I → S} {f : X → A} {g : X → B} {support : Set I} {C D : ℝ}
    (hl : ProductFactor read
      (fun x => linProd (fun a => leadingPrincipal (letter a)) m (word x)) f support C)
    (hr : ProductFactor read
      (fun x => linProd (fun a => trailingPrincipal (letter a)) m (word x)) g support D) :
    ProductFactor read (fun x => properEntries (linProd letter m (word x)))
      (fun x => (f x, g x)) support (C + D) := by
  refine ⟨hl.factor.pair hr.factor, ?_⟩
  intro x y h
  apply properEntries_eq_of_principals
    (isUtri_linProd hL m (word x)) (isUtri_linProd hL m (word y))
  · simp only [leadingPrincipal_linProd hL]
    exact hl.determines x y (congrArg Prod.fst h)
  · simp only [trailingPrincipal_linProd hL]
    exact hr.determines x y (congrArg Prod.snd h)

/-- Retained smaller-width outputs determine the widest saturation bit at any
width at twice their additive cost, on the same original record oracle. -/
theorem ProductFactor.saturation {k m : ℕ} {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (word : X → Fin m → S)
    {read : X → I → S} {f : X → A} {g : X → B} {support : Set I} {C D : ℝ}
    (hl : ProductFactor read
      (fun x => linProd (fun a => leadingPrincipal (letter a)) m (word x)) f support C)
    (hr : ProductFactor read
      (fun x => linProd (fun a => trailingPrincipal (letter a)) m (word x)) g support D)
    (τ : ℝ) :
    HasSupportedDual read (fun x => saturationBit τ (linProd letter m (word x)))
      support (2 * (C + D)) := by
  apply (hl.factor.pair hr.factor).boolOutput
  intro x y h
  have hleft := hl.determines x y (congrArg Prod.fst h)
  have hright := hr.determines x y (congrArg Prod.snd h)
  simp only [saturationBit, widestSwitch_linProd hL, hleft, hright]

open Classical in
/-- Constructed pure three-state full canonical factors instantiate the retained
output interface, including witnesses, with no matrix-value projection charge. -/
theorem productFactor_canonicalWidthThree {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    ProductFactor read (fun x => linProd letter m (fun j => read x (e j)))
      (fun x => WidthThree.canonicalWidthThree letter (fun j => read x (e j)))
      (Set.range e) (WidthThree.fullDualConstant * Real.sqrt m) :=
  ⟨WidthThree.supported_canonicalWidthThree hL he read,
    fun _ _ h => congrArg Prod.fst h⟩

open Classical in
/-- Unconditional pure four-state initialization: two canonical three-state
outputs determine every proper product entry at twice the base coefficient.
Both families remain supported on the original selected full-record addresses. -/
theorem productFactor_pureFour_proper {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    ProductFactor read
      (fun x => properEntries (linProd letter m (fun j => read x (e j))))
      (fun x => (WidthThree.canonicalWidthThree (fun a => leadingPrincipal (letter a))
          (fun j => read x (e j)),
        WidthThree.canonicalWidthThree (fun a => trailingPrincipal (letter a))
          (fun j => read x (e j))))
      (Set.range e) (2 * WidthThree.fullDualConstant * Real.sqrt m) := by
  have h := (productFactor_canonicalWidthThree
    (fun a => (hL a).leadingPrincipal) he read).pair_proper
    (fun a => (hL a).toIsUtri) (fun x j => read x (e j))
    (productFactor_canonicalWidthThree (fun a => (hL a).trailingPrincipal) he read)
  convert h using 1; ring

/-- The actual joint retained factors provide an additive constant profile on
exactly the given physical read map. -/
theorem ProductFactor.hasProfile {k : ℕ} {read : X → I → S}
    {value : X → TMat k} {output : X → A} {support : Set I} {C : ℝ}
    (h : ProductFactor read value output support C) :
    ExactHistory.HasProfile read output (fun _ => C) := h.factor.hasProfile

open Classical in
/-- Pure four-state proper matrix values have a constructed local full-record
factor. The final projection costs two, giving coefficient four times the full
canonical three-state base. This endpoint can be composed with address maps. -/
theorem hasDual_pureFour_proper {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (m : ℕ) :
    HasDual (fun x => properEntries (linProd letter m x))
      (4 * WidthThree.fullDualConstant * Real.sqrt m) := by
  have h := productFactor_pureFour_proper hL (m := m) (e := id) Function.injective_id
    (id : (Fin m → S) → Fin m → S)
  have hd := (HasDual.of_hasDualOn_id h.factor.hasDualOn).postcomp_of_determined
    (mul_nonneg (mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)
      (Real.sqrt_nonneg _)) h.determines
  convert hd using 1 <;> first | rfl | ring

end MonoidProduct.Tropical.LocalQuery
