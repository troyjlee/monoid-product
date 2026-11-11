import MonoidProduct.Tropical.NeighborORContinuation

set_option linter.style.header false

/-! Regression checks for shared physical sources and primary-only selection. -/
namespace MonoidProduct.Tropical.NeighborORContinuationChecks
open NeighborORContinuation

/-- A unit-load Boolean bit witness, queried at the only physical coordinate. -/
abbrev bitFamily : Family Bool Unit where
  dim := Unit
  fintypeDim := inferInstance
  vec _ _ _ := 1

/-- The bit witness solves the identity function on all Boolean inputs. -/
theorem bitFamily_feasible : bitFamily.FeasibleOn (fun x _ => x) (fun _ => True) id := by
  intro x y _ _ hx hy
  change x = true at hx
  change y = false at hy
  subst x
  subst y
  norm_num [Family.cross, bitFamily]

/-- Both children query exactly the same physical bit. Reciprocal continuation
still has constraint one, not two, because only one positive child is used. -/
theorem identical_source_constraint :
    (continuation id id 2 3 bitFamily bitFamily).cross (fun x _ => x) true false = 1 := by
  exact continuation_constraint id id id (fun _ => True) (fun x _ => x)
    bitFamily bitFamily (by norm_num) (by norm_num)
    (by intro x _; cases x <;> rfl) bitFamily_feasible bitFamily_feasible
    trivial trivial rfl rfl

/-- Auxiliary outcomes alter the left weight, while the input and primary
label completely determine which positive child is selected. -/
def sampleWeights (_ : Unit) (a : Bool) (j : Fin 2) : ℝ :=
  if j = 0 then if a then 4 else 1 else 2

/-- A positive input selects the left child under either auxiliary outcome. -/
theorem fixed_choice_different_samples (a : Bool) :
    (labeledContinuation id (fun _ => id) sampleWeights
      (fun _ => bitFamily) (fun _ => bitFamily) () a).load true =
      1 / sampleWeights () a 0 := by
  unfold labeledContinuation
  rw [continuation_positive_load]
  · norm_num [Family.load, bitFamily]
  · cases a <;> norm_num [sampleWeights]
  · cases a <;> norm_num [sampleWeights]
  · rfl

/-- Negative inputs pay for both children even when their physical source is
identical; orthogonal workspace tags prevent accidental merging. -/
theorem identical_source_negative_load :
    (continuation id id 2 3 bitFamily bitFamily).load false = 5 := by
  rw [continuation_negative_load id id (by norm_num) (by norm_num)
    bitFamily bitFamily false rfl]
  norm_num [Family.load, bitFamily]

#print axioms continuation_constraint
#print axioms labeledContinuation_constraint
#print axioms labeledContinuation_negative_load_le
#print axioms labeledContinuation_positive_load_le
#print axioms tagged_constraint
#print axioms prepared_constraint
#print axioms prepared_load
#print axioms identical_source_constraint
#print axioms fixed_choice_different_samples
#print axioms identical_source_negative_load

end MonoidProduct.Tropical.NeighborORContinuationChecks
