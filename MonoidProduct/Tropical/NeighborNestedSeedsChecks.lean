import MonoidProduct.Tropical.NeighborNestedSeeds

set_option linter.style.header false

/-! Regression: separate public seeds with genuinely overlapping children. -/
namespace MonoidProduct.Tropical.NeighborNestedSeedsChecks
open NeighborNestedSeeds NeighborORRecursion ExactHistory
open scoped BigOperators

private noncomputable def overlap : LocalData (R := Bool × Bool) (P := Unit) (A := Unit)
    (fun (x : Bool) (_ : Unit) => x) (fun (_ : Bool) x => x)
    (fun u => if u then 1 else 0) (fun u _ => if u then 4 else 1) true := by
  classical
  refine localData (fun (x : Bool) (_ : Unit) => x) (fun (_ : Bool) x => x)
    (fun u => if u then 1 else 0) (fun u _ => if u then 4 else 1) true
    (fun _ : Bool => 1 / 2) (fun _ : Bool => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => ()) (fun _ _ _ => ()) (fun _ _ => some (false, false))
    ?_ ?_ ?_ (fun _ _ _ _ _ => 1) (by intros; norm_num)
    (fun r _ => if r then 0 else 2) (fun _ _ _ => 0) ?_ ?_ (fun _ _ => 1) ?_ ?_
  · intro r a l u h; cases h; norm_num
  · intro r a h; cases h
  · intro r a l u h x hx; cases h; simp
  · intro r
    apply (HasProfile.const _ _ (by intros; rfl)).mono
    intro x; cases r <;> norm_num
  · intro r t a; exact HasProfile.const _ _ (by intros; rfl)
  · intro x; norm_num
  · intro r x; cases x <;> norm_num [branchCharge]

-- Auxiliary outcomes never change either named child.
example (r t u : Bool) (a : Unit) :
    overlap.branch (r, t) a = overlap.branch (r, u) a := rfl

-- The actual product-seed law stays normalized.
example : ∑ s, overlap.weight s = 1 := overlap.weight_sum

-- Both public-seed components are genuinely nontrivial.
example (s : Bool × Bool) : overlap.weight s = 1 / 4 := by
  change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
  norm_num

-- One primary outcome exceeds its saving; only the primary average is paid.
example (x : Bool) : overlap.prep (false, false) x > overlap.saving x := by
  change (2 : ℝ) + 0 > ∑ _ : Bool, (1 / 2 : ℝ) * 1
  norm_num

#print axioms weight_nonneg
#print axioms weight_sum
#print axioms expectation
#print axioms preparation_expectation
#print axioms expectation_le
#print axioms primaryBranch_independent
#print axioms localData

end MonoidProduct.Tropical.NeighborNestedSeedsChecks
