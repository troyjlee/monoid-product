import MonoidProduct.Tropical.DyadicLocalProduct

set_option linter.style.header false

/-! Exact-address and algebra regressions for dyadic local products. -/

namespace MonoidProduct.DyadicNode

-- A non-root node keeps its original offset, rather than starting at zero.
example : (localAddress (⟨1, 2, by decide, by decide⟩ : DyadicNode 3) 0).val = 4 := rfl
example : (localAddress (⟨1, 2, by decide, by decide⟩ : DyadicNode 3) 1).val = 5 := rfl

-- Every node has a nonempty exact-length local word, including leaves.
example {L : ℕ} (i : Fin (2 ^ L)) : (leaf i).localAddress 0 = i := by
  apply Fin.ext
  simp [localAddress, lo, leaf]

-- The address bridge is an actual product equality for arbitrary letters.
example {S : Type} [Fintype S] [DecidableEq S] {k L : ℕ}
    (letter : S → TMat k) (x : Fin (2 ^ L) → S) (u : DyadicNode L) :
    u.product letter x = linProd letter (2 ^ u.height) (fun i => x (u.localAddress i)) :=
  u.product_eq_linProd_localAddress letter x

end MonoidProduct.DyadicNode

#print axioms MonoidProduct.nodeProd_eq_intervalWord
#print axioms MonoidProduct.DyadicNode.localAddress_injective
#print axioms MonoidProduct.DyadicNode.localAddress_strictMono
#print axioms MonoidProduct.DyadicNode.range_localAddress
#print axioms MonoidProduct.DyadicNode.product_eq_linProd_localAddress
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeProduct
