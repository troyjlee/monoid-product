import MonoidProduct.Tropical.NeighborORRecursion

set_option linter.style.header false

/-! Regression: two recursive children query exactly the same physical bit. -/
namespace MonoidProduct.Tropical.NeighborORRecursionChecks
open NeighborORRecursion NeighborORContinuation
open scoped BigOperators

/-- One-bit family on a single physical query. -/
def bitFamily : Family Bool Unit where
  dim := Unit
  fintypeDim := inferInstance
  vec _ _ _ := 1

/-- The one-bit family obeys the exact oriented constraint. -/
theorem bit_feasible : bitFamily.FeasibleOn (fun x _ => x) (fun _ => True) id := by
  intro x y _ _ hx hy
  simp only [id_eq] at hx hy
  subst x; subst y
  change (∑ _ : Unit, ∑ _ : Unit, (1 : ℝ) * 1) = 1
  simp

/-- Its pointwise load is exactly one. -/
theorem bit_load (x : Bool) : bitFamily.load x = 1 := by
  change (∑ _ : Unit, ∑ _ : Unit, (1 : ℝ) * 1) = 1
  simp

/-- A genuine recursive node: both children are the same smaller one-bit
problem, so their physical query supports overlap completely. Preparation is
constant, the public law is normalized, and the selector ignores auxiliary data. -/
noncomputable def overlapData : LocalData (R := Unit) (P := Unit) (A := Unit)
    (fun (x : Bool) (_ : Unit) => x) (fun (_ : Bool) x => x)
    (fun u => if u then 1 else 0) (fun u _ => if u then 2 else 1) true where
  weight _ := 1
  weight_nonneg _ := by norm_num
  weight_sum := by simp
  label _ _ := ((), ())
  branch _ _ := some (false, false)
  smaller _ _ l t h := by cases h; norm_num
  terminal _ _ h := by cases h
  decomposition _ _ l t h x _ := by cases h; simp
  gamma _ _ _ _ := 1
  gamma_pos _ _ _ _ := by norm_num
  prep _ _ := 0
  history _ := ExactHistory.HasProfile.const _ _ (by intros; rfl)
  saving _ := 0
  prep_paid _ := by simp
  continuation_saved x := by cases x <;> norm_num [branchCharge]

/-- Rank induction actually recurses through the overlapping node and then
produces the standard two-family Boolean dual. -/
theorem overlapping_recursive_profile :
    ExactHistory.HasProfile (fun (x : Bool) (_ : Unit) => x) id (fun _ => 2) := by
  have hb : ∀ u : Bool, u = false → ∃ F : Family Bool Unit,
      F.FeasibleOn (fun x _ => x) (fun _ => True) (fun x => x) ∧
      ∀ x, F.load x ≤ (if u then 2 else 1) := by
    intro u hu
    subst u
    exact ⟨bitFamily, bit_feasible, fun x => by simp [bit_load]⟩
  have hl : ∀ u : Bool, ¬u = false → Nonempty (LocalData (R := Unit) (P := Unit) (A := Unit)
      (fun (x : Bool) (_ : Unit) => x) (fun (_ : Bool) x => x)
      (fun u => if u then 1 else 0) (fun u _ => if u then 2 else 1) u) := by
    intro u hu
    cases u
    · exact (hu rfl).elim
    · exact ⟨overlapData⟩
  exact profile_exists _ (fun (_ : Bool) x => x) (fun u => if u then 1 else 0)
    (fun u _ => if u then 2 else 1) (fun u => u = false) hb hl true

#print axioms pullback_load
#print axioms pullback_feasible
#print axioms cross_comm
#print axioms toDual
#print axioms toDual_profile
#print axioms hasProfile_of_family
#print axioms small_continuation_expected_load
#print axioms preparation_paid
#print axioms branchFamily_constraint
#print axioms branchFamily_load_le
#print axioms step
#print axioms family_exists
#print axioms profile_exists
#print axioms overlapping_recursive_profile

end MonoidProduct.Tropical.NeighborORRecursionChecks
