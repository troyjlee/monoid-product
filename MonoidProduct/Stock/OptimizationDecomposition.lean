import MonoidProduct.Stock.OptimizationStockSemantics
import MonoidProduct.Stock.ChanProgramOptimizer

/-! # Exact ordered block decomposition of optional stock profit -/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
set_option linter.unusedSectionVars false

variable {P : Type} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
  {b m : ℕ}

/-- Row-major chronological position in a consecutive block decomposition. -/
def blockIndex (a : Fin b) (i : Fin m) : Fin (b*m) := finProdFinEquiv (a,i)

/-- Positions in the same block preserve strict chronological order. -/
theorem blockIndex_lt_same (a : Fin b) (i j : Fin m) :
    blockIndex a i < blockIndex a j ↔ i < j := by
  change i.val + m*a.val < j.val + m*a.val ↔ i.val < j.val
  omega

/-- Every position of an earlier block precedes every position of a later one. -/
theorem blockIndex_lt_of_lt {a a' : Fin b} (h : a < a') (i j : Fin m) :
    blockIndex a i < blockIndex a' j := by
  change i.val + m*a.val < j.val + m*a'.val
  have hm := Nat.mul_le_mul_left m (show a.val+1 ≤ a'.val from h)
  have hi := i.isLt
  nlinarith

/-- A chronological pair is either internal to one block or crosses forward. -/
theorem blockIndex_lt_iff (a a' : Fin b) (i j : Fin m) :
    blockIndex a i < blockIndex a' j ↔ a < a' ∨ a = a' ∧ i < j := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with ha | ha | ha
    · exact Or.inl ha
    · subst a'; exact Or.inr ⟨rfl,(blockIndex_lt_same a i j).mp h⟩
    · exact (not_lt_of_ge (blockIndex_lt_of_lt ha j i).le h).elim
  · rintro (h | ⟨rfl,h⟩)
    · exact blockIndex_lt_of_lt h i j
    · exact (blockIndex_lt_same a i j).mpr h

/-- A block subword preserves the original full ordered prices. -/
def blockWord (z : Fin (b*m) → P) (a : Fin b) : Fin m → P := fun i => z (blockIndex a i)

/-- Each child's optional profit is bounded by its parent's optional profit. -/
theorem blockProfit_le (z : Fin (b*m) → P) (a : Fin b) :
    optionalProfit (blockWord z a) ≤ optionalProfit z := by
  apply optionalProfit_le _ (optionalProfit_nonneg z)
  intro i j hij
  exact gain_le_optionalProfit z _ _ ((blockIndex_lt_same a i j).mpr hij)

/-- Every crossover candidate is an authentic parent gain or optional no trade. -/
theorem crossover_le_optionalProfit [Nonempty (Fin m)] (z : Fin (b*m) → P) :
    crossover (fun _ p => p) blockIndex z ≤ optionalProfit z := by
  rcases crossover_attained (fun _ p => p) blockIndex z with h | ⟨a,a',ha,i,j,h⟩
  · rw [h]; exact optionalProfit_nonneg z
  · rw [h]; exact gain_le_optionalProfit z _ _ (blockIndex_lt_of_lt ha i j)

/-- The exact stock identity underlying Chan recursion: the parent's optional
profit is the maximum of crossover profit and all internal child profits. -/
theorem optionalProfit_decomposition [Nonempty (Fin b)] [Nonempty (Fin m)]
    (z : Fin (b*m) → P) :
    optionalProfit z = max (crossover (fun _ p => p) blockIndex z)
      (maxFun fun a : Fin b => optionalProfit (blockWord z a)) := by
  apply le_antisymm
  · apply optionalProfit_le _ ((crossover_nonneg (fun _ p => p) blockIndex z).trans (le_max_left _ _))
    intro i j hij
    obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a',v⟩,rfl⟩ := finProdFinEquiv.surjective j
    rcases (blockIndex_lt_iff a a' u v).mp hij with ha | ⟨ha,huv⟩
    · exact (gain_le_crossover (fun _ p => p) blockIndex z a a' ha u v).trans (le_max_left _ _)
    · subst a'
      exact (gain_le_optionalProfit (blockWord z a) u v huv).trans
        ((le_maxFun (fun a : Fin b => optionalProfit (blockWord z a)) a).trans (le_max_right _ _))
  · apply max_le (crossover_le_optionalProfit z)
    exact maxFun_le (blockProfit_le z)

/-- The algorithm's strict scan computes the exact stock block decomposition. -/
theorem idealScan_blockProfit [Fintype P] [Nonempty (Fin b)] [Nonempty (Fin m)]
    (z : Fin (b*m) → P) :
    Chan.Optimizer.idealScan (fun a : Fin b => optionalProfit (blockWord z a))
      (List.ofFn id) (crossover (fun _ p => p) blockIndex z) = optionalProfit z := by
  rw [optionalProfit_decomposition z]
  apply le_antisymm
  · apply Chan.Optimizer.idealScan_le
    · exact le_max_left _ _
    · intro a _
      exact (le_maxFun (fun a : Fin b => optionalProfit (blockWord z a)) a).trans (le_max_right _ _)
  · apply max_le
    · exact Chan.Optimizer.le_idealScan _ _ _
    · apply maxFun_le
      intro a
      exact Chan.Optimizer.value_le_idealScan
        (fun a : Fin b => optionalProfit (blockWord z a)) (List.ofFn id) _
        (List.mem_ofFn.mpr ⟨a,rfl⟩)

end MonoidProduct.Stock.Optimization
