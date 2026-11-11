import MonoidProduct.Tropical.PureOptimizationSplit
set_option linter.style.header false
set_option maxRecDepth 65536

/-! Regression and axiom checks for the exact fixed-arity optimization split. -/
namespace MonoidProduct.Tropical.PureOptimizationSplit

-- Width two is included, and the removed entry is the actual full top.
example (M : TMat 2) : eraseTop M 0 1 = ⊥ := by simp [eraseTop]

-- An empty original word and zero public blocks return the actual identity.
example (M : Bool → TMat 4) (x : Fin (0 * 7) → Bool) :
    linProd (fun a : Fin 0 => equalBlock M x 7 a.val) 0 id = tone 4 := rfl

-- The paper's fixed arity is an instance, not an assumed block identity.
example (M : Bool → TMat 4) (hM : ∀ a, IsUtri (M a))
    (m : ℕ) (x : Fin (256 * m) → Bool) :
    linProd M (256 * m) x 0 (Fin.last 3) =
      linProd (fun a : Fin 256 => eraseTop (equalBlock M x m a.val)) 256 id 0 (Fin.last 3) ⊔
        Finset.univ.sup (fun a : Fin 256 => equalBlock M x m a.val 0 (Fin.last 3)) :=
  equalBlock_top_eq (k := 2) M hM 256 m x

end MonoidProduct.Tropical.PureOptimizationSplit

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.isUtri_eraseTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.isUtri_eraseTop

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.linProd_eraseTop_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.linProd_eraseTop_proper

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_le

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_eq

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_eq_of_principals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_eq_of_principals

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.crossing_eq_of_principals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.crossing_eq_of_principals

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.isUtri_equalBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.isUtri_equalBlock

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_prefix

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_whole

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_top_eq

