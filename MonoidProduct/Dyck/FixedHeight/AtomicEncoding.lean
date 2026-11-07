import MonoidProduct.Dyck.FixedHeight.Algebra

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Fixed-width physical representatives at every height

The normal form gives an actual word in up/down letters. Right padding adds
only physical identity letters, so each virtual query depends on one original
monoid coordinate. No compressed event oracle is introduced.
-/
namespace MonoidProduct.FixedHeight

/-- A uniform width for the normal-form representatives, including height zero. -/
abbrev atomicWidth (k : ℕ) : ℕ := 3 * k + 1

/-- The normal-form word `d^a u^(a+b) d^(b-e)`; zero is `d^(k+1)`. -/
def shortCode {k : ℕ} : DyckNF k → List Bool
  | .zero => List.replicate (k + 1) true
  | .live t => List.replicate t.a true ++ List.replicate (t.a + t.b) false ++
      List.replicate ((t.b : ℤ) - t.e).toNat true

/-- The explicit normal-form word fits the fixed physical width. -/
theorem shortCode_length {k : ℕ} (p : DyckNF k) :
    (shortCode p).length ≤ atomicWidth k := by
  cases p with
  | zero => simp [shortCode, atomicWidth]; omega
  | live t =>
    have := t.budget
    have := t.lower
    have := t.upper
    simp only [shortCode, List.length_append, List.length_replicate, atomicWidth]
    omega

/-- The unpadded representative has exactly its claimed monoid product. -/
theorem shortCode_product {k : ℕ} (p : DyckNF k) :
    ((shortCode p).map (dyckLetter k)).prod = p := by
  apply DyckNF.toEnd_injective
  change DyckNF.toEndHom k _ = _
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, DyckNF.toEndHom, MonoidHom.coe_mk, OneHom.coe_mk,
    toEnd_dyckLetter]
  cases p with
  | zero => simpa [shortCode] using (DyckNF.toEnd_zero_eq (k := k)).symm
  | live t => simpa [shortCode, mul_assoc] using (DyckNF.toEnd_live_eq t).symm

/-- Right padding by identities preserves a word's exact ordered product. -/
theorem lazyProduct_getElem (k m : ℕ) (xs : List Bool) (h : xs.length ≤ m) :
    lazyProduct k m (fun i => xs[i.val]?) = (xs.map (dyckLetter k)).prod := by
  induction m generalizing xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [lazyProduct, orderedProd_eq_prod_ofFn]
  | succ m ih =>
    cases xs with
    | nil => simp [lazyProduct, orderedProd_eq_prod_ofFn, lazyLetter]
    | cons b xs =>
      have hx : xs.length ≤ m := by simpa using h
      simp only [lazyProduct, orderedProd_eq_prod_ofFn, List.ofFn_succ,
        Fin.val_zero, List.getElem?_cons_zero, lazyLetter, List.prod_cons,
        List.map_cons, Fin.val_succ, List.getElem?_cons_succ]
      simpa only [lazyProduct, orderedProd_eq_prod_ofFn, lazyLetter] using
        congrArg (fun z => dyckLetter k b * z) (ih xs hx)

/-- The fixed-width local code uses identity letters after its actual representative. -/
def code {k : ℕ} (p : DyckNF k) (j : Fin (atomicWidth k)) : LazyLetter :=
  (shortCode p)[j.val]?

/-- Exact product preservation for every atomic code, at every height. -/
theorem code_product {k : ℕ} (p : DyckNF k) :
    lazyProduct k (atomicWidth k) (code p) = p := by
  exact (lazyProduct_getElem k _ _ (shortCode_length p)).trans (shortCode_product p)

end MonoidProduct.FixedHeight
