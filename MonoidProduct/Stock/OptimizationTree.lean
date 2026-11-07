import MonoidProduct.Stock.OptimizationDecomposition
import MonoidProduct.Stock.OptimizationPrimitives
import MonoidProduct.Stock.ChanProgramBounds

/-!
# Concrete stock recursion on a finite complete tree

The state is a finite cyclic coordinate. Appending one base-256 digit defines
children independently of recursion depth, while the ordered leaves at depth d
are exactly consecutive coordinates modulo the padded length. This makes every
node of the generic finite Chan program a concrete stock subproblem.
-/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
open MonoidProduct.Stock.Chan
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {L : ℕ} [NeZero L]

/-- Append a base-256 digit to a finite cyclic tree state. -/
def stockChild (node : Fin L) (a : Fin 256) : Fin L :=
  ⟨(256*node.val+a.val)%L,Nat.mod_lt _ (NeZero.pos L)⟩

/-- The physical leaf at a specified ordered position of a stock subtree. -/
def stockIndex (d : ℕ) (node : Fin L) (i : Fin (256^d)) : Fin L :=
  ⟨(256^d*node.val+i.val)%L,Nat.mod_lt _ (NeZero.pos L)⟩

/-- Convert a block/within-block pair to an ordered power-length position. -/
def powBlockIndex (d : ℕ) (a : Fin 256) (i : Fin (256^d)) : Fin (256^(d+1)) :=
  (blockIndex a i).cast (pow_succ' 256 d).symm

/-- Splitting a stock subtree into 256 children preserves every physical read. -/
theorem stockIndex_child (d : ℕ) (node : Fin L) (a : Fin 256) (i : Fin (256^d)) :
    stockIndex (d+1) node (powBlockIndex d a i) = stockIndex d (stockChild node a) i := by
  apply Fin.ext
  change (256^(d+1)*node.val+(i.val+256^d*a.val))%L =
    (256^d*((256*node.val+a.val)%L)+i.val)%L
  have he : 256^(d+1)*node.val+(i.val+256^d*a.val) =
      256^d*(256*node.val+a.val)+i.val := by rw [pow_succ]; ring
  rw [he]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

/-- At the root of a complete power-length tree, ordered leaves are precisely
the original physical positions, once each and in chronological order. -/
theorem stockIndex_root (D : ℕ) (i : Fin (256^D)) :
    stockIndex D (0 : Fin (256^D)) i = i := by
  apply Fin.ext
  simp [stockIndex,Nat.mod_eq_of_lt i.isLt]

/-- Every two-price block index is represented by exactly one chronological
power-length position. -/
theorem powBlockIndex_surjective (d : ℕ) :
    Function.Surjective (fun p : Fin 256 × Fin (256^d) => powBlockIndex d p.1 p.2) := by
  intro i
  obtain ⟨⟨a,j⟩,h⟩ := finProdFinEquiv.surjective (i.cast (pow_succ' 256 d))
  refine ⟨(a,j),?_⟩
  apply Fin.ext
  change j.val + 256^d*a.val = i.val
  exact congrArg Fin.val h

/-- Strict order of power-length block positions is exactly chronological block
order followed by chronological within-block order. -/
theorem powBlockIndex_lt_iff (d : ℕ) (a a' : Fin 256) (i j : Fin (256^d)) :
    powBlockIndex d a i < powBlockIndex d a' j ↔ a < a' ∨ a = a' ∧ i < j :=
  blockIndex_lt_iff a a' i j

variable {S P : Type} [Fintype S] [DecidableEq S]
  [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- Exact optional stock value at a finite cyclic subtree. -/
noncomputable def treeProfit (value : Fin L → S → P) (d : ℕ) (node : Fin L)
    (x : Fin L → S) : GainValue value := encodedProfit value (stockIndex d node) x

/-- Exact concrete crossover at a finite cyclic subtree. -/
noncomputable def treeCrossover (value : Fin L → S → P) (d : ℕ) (node : Fin L)
    (x : Fin L → S) : GainValue value :=
  encodedCrossover value (fun a => stockIndex d (stockChild node a)) x

/-- A leaf has one logical date and hence optional stock profit zero. -/
theorem treeProfit_zero (value : Fin L → S → P) (node : Fin L) (x : Fin L → S) :
    treeProfit value 0 node x = ⟨0,zero_mem_gainAlphabet value⟩ := by
  apply Subtype.ext
  change optionalProfit (fun i : Fin (256^0) => value (stockIndex 0 node i)
    (x (stockIndex 0 node i))) = 0
  apply le_antisymm
  · apply optionalProfit_le _ le_rfl
    intro i j hij
    have hi : i = j := by apply Fin.ext; have := i.isLt; have := j.isLt; norm_num at *
    exact (hij.ne hi).elim
  · exact optionalProfit_nonneg _

/-- Finite maxima commute with forgetting a subtype certificate. -/
theorem maxFun_subtype_val {A B : Type} [Fintype A] [Nonempty A] [LinearOrder B]
    {p : B → Prop} (f : A → {b // p b}) :
    (maxFun f).val = maxFun (fun a => (f a).val) := by
  obtain ⟨i,hi⟩ := exists_eq_maxFun f
  apply le_antisymm
  · rw [←hi]
    exact le_maxFun (fun a => (f a).val) i
  · apply maxFun_le
    intro a
    exact le_maxFun f a

/-- Exact block decomposition at every concrete subtree, including repeated
physical coordinates arising below the finite cyclic representation. -/
theorem treeProfit_decomposition (value : Fin L → S → P) (d : ℕ) (node : Fin L)
    (x : Fin L → S) :
    treeProfit value (d+1) node x = max (treeCrossover value d node x)
      (maxFun fun a : Fin 256 => treeProfit value d (stockChild node a) x) := by
  apply Subtype.ext
  rw [show (max (treeCrossover value d node x)
    (maxFun fun a : Fin 256 => treeProfit value d (stockChild node a) x)).val =
      max (treeCrossover value d node x).val
        (maxFun fun a : Fin 256 => treeProfit value d (stockChild node a) x).val from rfl,
    maxFun_subtype_val]
  dsimp only [treeProfit,encodedProfit,treeCrossover,encodedCrossover]
  apply le_antisymm
  · apply optionalProfit_le
    · exact (crossover_nonneg value (fun a => stockIndex d (stockChild node a)) x).trans
        (le_max_left _ _)
    · intro i j hij
      obtain ⟨⟨a,u⟩,rfl⟩ := powBlockIndex_surjective d i
      obtain ⟨⟨a',v⟩,rfl⟩ := powBlockIndex_surjective d j
      simp only [stockIndex_child]
      rcases (powBlockIndex_lt_iff d a a' u v).mp hij with ha | ⟨ha,huv⟩
      · exact (gain_le_crossover value (fun a => stockIndex d (stockChild node a)) x
          a a' ha u v).trans (le_max_left _ _)
      · subst a'
        exact (gain_le_optionalProfit (fun i => value (stockIndex d (stockChild node a) i)
          (x (stockIndex d (stockChild node a) i))) u v huv).trans
          ((le_maxFun (fun a : Fin 256 => optionalProfit (fun i =>
            value (stockIndex d (stockChild node a) i) (x (stockIndex d (stockChild node a) i)))) a).trans
            (le_max_right _ _))
  · apply max_le
    · change crossover value (fun a => stockIndex d (stockChild node a)) x ≤ _
      rcases crossover_attained value (fun a => stockIndex d (stockChild node a)) x with
        h | ⟨a,a',ha,i,j,h⟩
      · rw [h]; exact optionalProfit_nonneg _
      · rw [h]
        have hg := gain_le_optionalProfit
          (fun i => value (stockIndex (d+1) node i) (x (stockIndex (d+1) node i)))
          (powBlockIndex d a i) (powBlockIndex d a' j)
          ((powBlockIndex_lt_iff d a a' i j).mpr (Or.inl ha))
        simpa only [stockIndex_child] using hg
    · apply maxFun_le
      intro a
      change optionalProfit (fun i => value (stockIndex d (stockChild node a) i)
        (x (stockIndex d (stockChild node a) i))) ≤
        optionalProfit (fun i => value (stockIndex (d+1) node i) (x (stockIndex (d+1) node i)))
      apply optionalProfit_le _ (optionalProfit_nonneg _)
      intro i j hij
      have hg := gain_le_optionalProfit
        (fun i => value (stockIndex (d+1) node i) (x (stockIndex (d+1) node i)))
        (powBlockIndex d a i) (powBlockIndex d a j)
        ((powBlockIndex_lt_iff d a a i j).mpr (Or.inr ⟨rfl,hij⟩))
      simpa only [stockIndex_child] using hg

end MonoidProduct.Stock.Optimization
