import MonoidProduct.Tropical.LocalQueryBase
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Concrete original-record reads selected by exact descriptors

A raw full-record query has an explicit load-one factor supported at its
original address. A descriptor may select such a query, or no query, separately
on each exact fiber. Composition retains that descriptor and adds only the
selected query's load. This supplies raw witness values without claiming that
an arbitrary output projection is free.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity
open ExactHistory
open scoped BigOperators

variable {I S X A : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A]

/-- A concrete one-coordinate full-record query factor, on the physical oracle. -/
def readDual (read : X → I → S) (q : I) : DualPairOn read Unit (fun x => read x q) where
  u _ i _ := if i = q then 1 else 0
  v _ i _ := if i = q then 1 else 0
  constraint x y := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))

/-- Both loads of a concrete original-record read are exactly one. -/
theorem readDual_loads (read : X → I → S) (q : I) (x : X) :
    (∑ i, ∑ k, (readDual read q).u x i k * (readDual read q).u x i k) = 1 ∧
    (∑ i, ∑ k, (readDual read q).v x i k * (readDual read q).v x i k) = 1 := by
  simp [readDual, mul_ite]

/-- A physical raw read has clean load one and vanishes at every other address. -/
theorem supported_read (read : X → I → S) (q : I) :
    HasSupportedDual read (fun x => read x q) {q} 1 := by
  refine ⟨Unit, inferInstance, readDual read q, ?_, ?_⟩
  · exact ⟨fun x => (readDual_loads read q x).1.le,
      fun x => (readDual_loads read q x).2.le⟩
  · intro x i k hi
    have hneq : i ≠ q := by simpa using hi
    simp [readDual, hneq]

/-- Optional reading selected by a retained exact descriptor. -/
def selectedRead (read : X → I → S) (label : X → A) (address : A → Option I)
    (x : X) : Option S := (address (label x)).map (read x)

/-- The selected raw-read load is zero for the missing branch and one otherwise. -/
def selectedReadLoad (label : X → A) (address : A → Option I) (x : X) : ℝ :=
  if (address (label x)).isSome then 1 else 0

/-- On a fixed exact descriptor fiber, its selected original query has explicit
zero/one clean factors. No witness values or address-dependent query costs are
assumed as a black box. -/
theorem selectedRead_fiber (read : X → I → S) (label : X → A)
    (address : A → Option I) (a : A) :
    HasProfile (fiberRead read label a)
      (fun z => selectedRead read label address z.val)
      (fun z => selectedReadLoad label address z.val) := by
  cases he : address a with
  | none =>
    have hc := HasProfile.const (fiberRead read label a)
      (fun z => selectedRead read label address z.val) (fun x y => by
        simp [selectedRead, x.property, y.property, he])
    exact hc.mono fun z => by simp [selectedReadLoad, z.property, he]
  | some q =>
    have hq := (supported_read (fiberRead read label a) q).hasProfile
    have hr := hq.ofKer (g := fun z => selectedRead read label address z.val)
      (fun x y => by simp [selectedRead, x.property, y.property, he, fiberRead])
    exact hr.mono fun z => by simp [selectedReadLoad, z.property, he]

/-- Retaining an exact descriptor while appending its selected raw record costs
its profile plus the selected zero/one load, without an additional output mask. -/
theorem profile_append_selectedRead {read : X → I → S} {label : X → A}
    {c : X → ℝ} (h : HasProfile read label c) (address : A → Option I) :
    HasProfile read (fun x => (label x, selectedRead read label address x))
      (fun x => c x + selectedReadLoad label address x) :=
  h.descriptorCompose (fun a => selectedRead_fiber read label address a)

/-- A convenient uniform envelope for retaining a descriptor and one selected
record. The sharper pointwise zero/one profile remains available separately. -/
theorem dual_append_selectedRead {read : X → I → S} {label : X → A}
    {C : ℝ} (h : HasDualOn read label C) (address : A → Option I) :
    HasDualOn read (fun x => (label x, selectedRead read label address x)) (C + 1) := by
  apply (profile_append_selectedRead (HasProfile.of_hasDualOn h) address).hasDualOn
  intro x
  simp only [selectedReadLoad]
  split <;> linarith

end MonoidProduct.Tropical.LocalQuery
