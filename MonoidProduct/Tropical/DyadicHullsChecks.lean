import MonoidProduct.Tropical.DyadicHulls
set_option linter.style.header false

/-! Regression checks for fixed original minimal hulls, including saturation
without a full top path and a saturated nonminimal ancestor. -/

namespace MonoidProduct.DyadicHullsChecks
open DyadicNode

private def flatStep : TMat 4 := fun i j =>
  if i ≤ j ∧ j.val ≤ i.val + 1 then 0 else ⊥

private theorem flatStep_pure : IsPure flatStep where
  diag i := by simp [flatStep]
  below i j h := by simp [flatStep, not_le.mpr h]
  skip i j h := by simp [flatStep, not_le.mpr h]

private theorem univ_four : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

private def firstHull : DyadicNode 2 := ⟨1, 0, by omega, by norm_num⟩
private def secondHull : DyadicNode 2 := ⟨1, 1, by omega, by norm_num⟩

private theorem first_saturated :
    Saturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) firstHull := by
  change ((-1 : ℝ) : Trop) < switchingBound
    (nodeProd (fun _ : Unit => flatStep) 2 1 0 (fun _ => ())) 0 3 1 2
  norm_num [Saturated, product, firstHull, nodeProd, switchingBound,
    switchingValue, tmul, univ_four, flatStep]

private theorem second_saturated :
    Saturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) secondHull := by
  change ((-1 : ℝ) : Trop) < switchingBound
    (nodeProd (fun _ : Unit => flatStep) 2 1 1 (fun _ => ())) 0 3 1 2
  norm_num [Saturated, product, secondHull, nodeProd, switchingBound,
    switchingValue, tmul, univ_four, flatStep]

private theorem first_minimal :
    MinimalSaturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) firstHull := by
  apply (minimalSaturated_iff_children (fun _ => flatStep_pure) _ _ _).mpr
  exact ⟨first_saturated, by decide,
    not_saturated_leaf (fun _ => flatStep_pure) _ _ _ rfl,
    not_saturated_leaf (fun _ => flatStep_pure) _ _ _ rfl⟩

private theorem second_minimal :
    MinimalSaturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) secondHull := by
  apply (minimalSaturated_iff_children (fun _ => flatStep_pure) _ _ _).mpr
  exact ⟨second_saturated, by decide,
    not_saturated_leaf (fun _ => flatStep_pure) _ _ _ rfl,
    not_saturated_leaf (fun _ => flatStep_pure) _ _ _ rfl⟩

-- Both actual minimal hulls are disjoint subsets of the original four positions.
example : Disjoint firstHull.positions secondHull.positions :=
  minimalSaturated_disjoint first_minimal second_minimal (by decide)

-- A minimal saturated hull can still have no full top path.
example : product (fun _ : Unit => flatStep) (fun _ => ()) firstHull 0 3 = ⊥ := by
  norm_num [product, firstHull, nodeProd, tmul, univ_four, flatStep]

-- Saturation persists to the original root, which is not itself minimal.
example : Saturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) (root 2) ∧
    ¬ MinimalSaturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) (root 2) := by
  refine ⟨saturated_hereditary (fun _ => flatStep_pure) _ _ (below_root firstHull)
    first_saturated, ?_⟩
  intro hm
  have he := minimalSaturated_antichain first_minimal hm (below_root firstHull)
  have hh := congrArg DyadicNode.height he
  norm_num [firstHull, root] at hh

-- With no tree refinement available, the one-position root is unsaturated.
example (τ : ℝ) : ¬ Saturated (fun _ : Unit => flatStep) (fun _ => ()) τ (root 0) :=
  not_saturated_leaf (fun _ => flatStep_pure) _ _ _ rfl

end MonoidProduct.DyadicHullsChecks

#print axioms MonoidProduct.DyadicNode.exists_minimal_below
#print axioms MonoidProduct.DyadicNode.Minimal.disjoint
#print axioms MonoidProduct.DyadicNode.minimal_iff_children
#print axioms MonoidProduct.nodeProd_eq_linProd
#print axioms MonoidProduct.DyadicNode.not_saturated_leaf
#print axioms MonoidProduct.DyadicNode.saturated_hereditary
#print axioms MonoidProduct.DyadicNode.minimalSaturated_iff_children
#print axioms MonoidProduct.DyadicNode.exists_minimalSaturated_below
#print axioms MonoidProduct.DyadicNode.saturated_iff_contains_minimalSaturated
#print axioms MonoidProduct.DyadicNode.minimalSaturated_disjoint
#print axioms MonoidProduct.DyadicNode.unsaturated_top_le

#print axioms MonoidProduct.DyadicNode.minimalSaturated_top_gt_iff_cross
