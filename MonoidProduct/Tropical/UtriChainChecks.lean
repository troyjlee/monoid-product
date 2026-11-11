import MonoidProduct.Tropical.UtriChain

set_option linter.style.header false

/-! Axiom and boundary checks for the all-subsets state-chain reduction. -/

#print axioms MonoidProduct.UtriChain.isPure
#print axioms MonoidProduct.UtriChain.product_le
#print axioms MonoidProduct.UtriChain.surjective_monotone_steps
#print axioms MonoidProduct.UtriChain.compress_path
#print axioms MonoidProduct.UtriChain.weight_eq_of_compressed
#print axioms MonoidProduct.UtriChain.path_le_chain
#print axioms MonoidProduct.UtriChain.product_eq_sup
#print axioms MonoidProduct.UtriChain.determines
#print axioms MonoidProduct.UtriChain.chain_count

namespace MonoidProduct.UtriChain

variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Empty subsets supply no endpoints, and contribute bottom. -/
example (L : σ → TMat k) {n : ℕ} (x : Fin n → σ) (s t : Fin k) :
    entry L ∅ x s t = ⊥ := by simp [entry]

/-- No states is supported without a positivity hypothesis. -/
example (L : σ → TMat 0) (hL : ∀ a, IsUtri (L a)) {n : ℕ}
    (x y : Fin n → σ)
    (h : ∀ A : Finset (Fin 0), linProd (letter L A) n x = linProd (letter L A) n y) :
    linProd L n x = linProd L n y := determines hL x y h

/-- For the empty word, reconstruction returns the identity matrix exactly. -/
example {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    (x : Fin 0 → σ) (s t : Fin k) :
    Finset.univ.sup (fun A : Finset (Fin k) => entry L A x s t) = tone k s t := by
  rw [← product_eq_sup hL, linProd_zero]

/-- Bottom original entries are reconstructed as bottom, with no optimizer
or finite-entry premise. -/
example {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    {n : ℕ} (x : Fin n → σ) (s t : Fin k) (h : linProd L n x s t = ⊥) :
    Finset.univ.sup (fun A : Finset (Fin k) => entry L A x s t) = ⊥ := by
  rw [← product_eq_sup hL, h]

end MonoidProduct.UtriChain
