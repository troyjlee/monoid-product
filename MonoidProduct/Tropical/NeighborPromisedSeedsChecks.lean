import MonoidProduct.Tropical.NeighborPromisedSeeds

set_option linter.style.header false

/-! Regressions for nested seeds, overlapping children, and proper promises. -/
namespace MonoidProduct.Tropical.NeighborPromisedSeedsChecks
open NeighborPromisedSeeds NeighborORContinuation ExactHistory
open scoped BigOperators

private noncomputable def overlap : NeighborORPromised.LocalData
    (R := Bool × Bool) (P := Unit) (A := Unit)
    (fun (x : Bool) (_ : Unit) => x) (fun (_ : Bool) x => x = true ∧ True)
    (fun (_ : Bool) x => x) (fun u => if u then 1 else 0)
    (fun u _ => if u then 4 else 1) true := by
  classical
  letI : DecidablePred (fun x : Bool => x = true ∧ True) := fun _ => Classical.propDecidable _
  refine localData (fun (x : Bool) (_ : Unit) => x) (fun (_ : Bool) x => x = true ∧ True)
    (fun (_ : Bool) x => x) (fun u => if u then 1 else 0)
    (fun u _ => if u then 4 else 1) true
    (fun _ : Bool => 1 / 2) (fun _ : Bool => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => ()) (fun _ _ _ => ()) (fun _ _ => some (false, false))
    ?_ ?_ ?_ ?_ (fun _ _ _ _ _ => 1) (by intros; norm_num)
    (fun r _ => if r then 0 else 2) (fun _ _ _ => 0) ?_ (fun _ _ => 1) ?_ ?_
  · intro r a l u h; cases h; norm_num
  · intro r a l u h x hx; cases h; exact ⟨x.property, x.property⟩
  · intro r a h; cases h
  · intro r a l u h x hx; cases h; simp
  · intro r t
    apply (HasProfile.const _ _ (by intros; rfl)).mono
    intro x; cases r <;> norm_num
  · intro x; norm_num
  · intro child hchild r x
    have hc : (child false).load x.val ≤ 1 := hchild false (by norm_num) x.val x.property
    have hl := continuation_positive_load id id (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (child false) (child false) x.val x.property.1
    simp only [div_one, ite_self] at hl
    simp only [NeighborORRecursion.branchFamily]
    change (∑ _ : Bool, (1 / 2 : ℝ) *
      (continuation id id 1 1 (child false) (child false)).load x.val) ≤ 4 - 1
    rw [hl]
    norm_num
    linarith

-- The auxiliary seed cannot alter the named, completely overlapping children.
example (r t u : Bool) (a : Unit) :
    overlap.branch (r, t) a = overlap.branch (r, u) a := rfl

-- Both seed components have a nontrivial normalized product distribution.
example : ∑ s, overlap.weight s = 1 := overlap.weight_sum

example (s : Bool × Bool) : overlap.weight s = 1 / 4 := by
  change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
  norm_num

-- Individual primary preparation can exceed its saving: averaging is essential.
example (x : {b : Bool // b = true ∧ True}) :
    overlap.prep (false, false) x > overlap.saving x := by
  change (2 : ℝ) + 0 > ∑ _ : Bool, (1 / 2 : ℝ) * 1
  norm_num

-- No behavior at the excluded false input is required by the local interface.
example : ¬ (fun (_ : Bool) x => x = true ∧ True) true false := fun h => Bool.false_ne_true h.1

end MonoidProduct.Tropical.NeighborPromisedSeedsChecks

/-- info: 'MonoidProduct.Tropical.NeighborPromisedSeeds.pairedProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPromisedSeeds.pairedProfile

/-- info: 'MonoidProduct.Tropical.NeighborPromisedSeeds.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPromisedSeeds.localData
