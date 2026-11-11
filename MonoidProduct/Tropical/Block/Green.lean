import MonoidProduct.Tropical.Block.Defs
import MonoidProduct.Aperiodic.CubeRoot.PrincipalFactor

set_option linter.style.header false

/-!
# Green classes and endpoint products

`alg:green`, the endpoint table `alg:endpoint-table` and the gap formula
`alg:gap-product` of `square-root-products-and-optimization.tex`, for a finite
aperiodic monoid `M`, and then for the diagonal monoid `D = ∏ r, D_r` of a
block configuration.

Classes are indexed by actual principal ideals: the `J`-class of `a` by
`twoIdeal a`, its `R`- and `L`-classes by `rightIdeal` and `leftIdeal`
(`Aperiodic/Ideals.lean`, `Aperiodic/CubeRoot/Green.lean`).

* `alg:green`: stability (`rEq_mul_of_twoIdeal_eq`, `lEq_mul_of_twoIdeal_eq`),
  trivial `H`-classes (`eq_of_rEq_of_lEq`), and a class is regular iff some
  product of two of its members stays in it
  (`isRegularClass_iff_exists_mul`).  Consequently a nonempty product that
  stays in the class is determined by the `R`-class of its first factor and
  the `L`-class of its last (`list_prod_eq_of_rEq_of_lEq`).
* `endpoint a R L`, the table `h_J(R, L)`: the unique element of the class of
  `a` with right ideal `R` and left ideal `L`, when there is one
  (`endpoint_eq_some_iff`).
* `alg:gap-product`: a nonempty product that stays in the class is the table
  entry at its endpoints (`endpoint_list_prod`, `endpoint_rangeProd`).  The
  hypothesis that the product *stays* in the class is used and cannot be
  dropped: a regular class need not be closed under multiplication
  (`GreenChecks.lean`).  `gapProd` handles empty gaps by the identity, not by
  a table entry.
* `numAbove a`, the number of `J`-classes strictly above `a`, strictly
  decreases going up (`numAbove_lt_of_ssubset`); `jClass_induction` is the
  resulting induction from larger classes to smaller ones.
* For block letters: `endpoint_diagHom_blockProd` and
  `diagBlock_wordMat_eq_of_endpoint` give the diagonal of a word whose diagonal
  product stays in one class from the table entry at its first and last
  letters.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

/-- A one-letter interval product is the (padded) letter. -/
lemma rangeProd_succ_self {M : Type*} [Monoid M] {n : ℕ} (x : Fin n → M) (i : ℕ) :
    rangeProd x i (i + 1) = padAt x i := by
  rw [rangeProd_succ_right x (le_refl i), rangeProd_self, one_mul]

section Green

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]

/-! ## Stability and trivial intersections (`alg:green`) -/

/-- `alg:green` (1): if `a J ab` then `a R ab`. -/
theorem rEq_mul_of_twoIdeal_eq {a b : M} (h : twoIdeal (a * b) = twoIdeal a) :
    REq a (a * b) :=
  rEq_symm (rEq_of_twoIdeal_eq_of_rLe h (rLe_iff_exists.2 ⟨b, rfl⟩))

/-- `alg:green` (1), dual: if `b J ab` then `b L ab`. -/
theorem lEq_mul_of_twoIdeal_eq {a b : M} (h : twoIdeal (a * b) = twoIdeal b) :
    LEq b (a * b) :=
  lEq_symm (lEq_of_twoIdeal_eq_of_lLe h (lLe_iff_exists.2 ⟨a, rfl⟩))

/-- `alg:green` (2): every `H`-class is a singleton. -/
theorem eq_of_rEq_of_lEq {a b : M} (hR : REq a b) (hL : LEq a b) : a = b :=
  PrincipalFactor.eq_of_rEq_of_lEq hR hL

/-- `alg:green` (3): a `J`-class is regular iff some product of two of its
members stays in it. -/
theorem isRegularClass_iff_exists_mul {a : M} :
    IsRegularClass a ↔ ∃ x y : M, twoIdeal x = twoIdeal a ∧ twoIdeal y = twoIdeal a ∧
      twoIdeal (x * y) = twoIdeal a := by
  constructor
  · intro h
    obtain ⟨e, he, hidem⟩ := isRegularClass_iff_exists_idem.1 h
    exact ⟨e, e, he, he, by rw [hidem.eq]; exact he⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    exact isRegularClass_of_mul_mem hx hy hxy

/-- A nonempty product in the class of its first factor is `R`-equivalent to
that factor. -/
theorem rEq_list_prod {l : List M} (hl : l ≠ []) (h : twoIdeal l.prod = twoIdeal (l.head hl)) :
    REq (l.head hl) l.prod := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.prod_cons] at h ⊢
  exact rEq_mul_of_twoIdeal_eq h

/-- A nonempty product in the class of its last factor is `L`-equivalent to
that factor. -/
theorem lEq_list_prod {l : List M} (hl : l ≠ []) (h : twoIdeal l.prod = twoIdeal (l.getLast hl)) :
    LEq (l.getLast hl) l.prod := by
  have hsplit : l.prod = l.dropLast.prod * l.getLast hl := by
    conv_lhs => rw [← List.dropLast_append_getLast hl]
    rw [List.prod_append, List.prod_singleton]
  rw [hsplit] at h ⊢
  exact lEq_mul_of_twoIdeal_eq h

/-- **`alg:green`, consequence**: two nonempty products whose first factors,
last factors and products all lie in one `J`-class, with `R`-equivalent first
factors and `L`-equivalent last factors, are equal. -/
theorem list_prod_eq_of_rEq_of_lEq {a : M} {l l' : List M} (hl : l ≠ []) (hl' : l' ≠ [])
    (hhead : twoIdeal (l.head hl) = twoIdeal a) (hlast : twoIdeal (l.getLast hl) = twoIdeal a)
    (hprod : twoIdeal l.prod = twoIdeal a) (hhead' : twoIdeal (l'.head hl') = twoIdeal a)
    (hlast' : twoIdeal (l'.getLast hl') = twoIdeal a) (hprod' : twoIdeal l'.prod = twoIdeal a)
    (hR : REq (l.head hl) (l'.head hl')) (hL : LEq (l.getLast hl) (l'.getLast hl')) :
    l.prod = l'.prod := by
  have hR1 := rEq_list_prod hl (hprod.trans hhead.symm)
  have hR2 := rEq_list_prod hl' (hprod'.trans hhead'.symm)
  have hL1 := lEq_list_prod hl (hprod.trans hlast.symm)
  have hL2 := lEq_list_prod hl' (hprod'.trans hlast'.symm)
  exact eq_of_rEq_of_lEq (rEq_trans (rEq_symm hR1) (rEq_trans hR hR2))
    (lEq_trans (lEq_symm hL1) (lEq_trans hL hL2))

/-- The source's form of the consequence: a nonempty product whose factors and
product all belong to the class of `a` is determined by the `R`-class of its
first factor and the `L`-class of its last factor. -/
theorem list_prod_eq_of_forall_mem {a : M} {l l' : List M} (hl : l ≠ []) (hl' : l' ≠ [])
    (hmem : ∀ b ∈ l, twoIdeal b = twoIdeal a) (hprod : twoIdeal l.prod = twoIdeal a)
    (hmem' : ∀ b ∈ l', twoIdeal b = twoIdeal a) (hprod' : twoIdeal l'.prod = twoIdeal a)
    (hR : REq (l.head hl) (l'.head hl')) (hL : LEq (l.getLast hl) (l'.getLast hl')) :
    l.prod = l'.prod :=
  list_prod_eq_of_rEq_of_lEq hl hl' (hmem _ (List.head_mem hl)) (hmem _ (List.getLast_mem hl))
    hprod (hmem' _ (List.head_mem hl')) (hmem' _ (List.getLast_mem hl')) hprod' hR hL

/-! ## The endpoint table (`alg:endpoint-table`) -/

/-- The elements of the class of `a` whose right ideal is `R` and whose left
ideal is `L`: the intersection `R ∩ L ∩ J`. -/
def endpointCell (a : M) (R L : Finset M) : Finset M :=
  Finset.univ.filter fun z => twoIdeal z = twoIdeal a ∧ rightIdeal z = R ∧ leftIdeal z = L

omit [IsAperiodicMonoid M] in
lemma mem_endpointCell {a z : M} {R L : Finset M} :
    z ∈ endpointCell a R L ↔ twoIdeal z = twoIdeal a ∧ rightIdeal z = R ∧ leftIdeal z = L := by
  simp [endpointCell]

/-- `R ∩ L ∩ J` has at most one element. -/
theorem card_endpointCell_le_one (a : M) (R L : Finset M) : (endpointCell a R L).card ≤ 1 := by
  refine Finset.card_le_one.2 fun z hz z' hz' => ?_
  rw [mem_endpointCell] at hz hz'
  exact eq_of_rEq_of_lEq (hz.2.1.trans hz'.2.1.symm) (hz.2.2.trans hz'.2.2.symm)

open Classical in
/-- **The endpoint table** `h_J(R, L)`: the unique element of the class of `a`
with right ideal `R` and left ideal `L`, or `none` when there is no such
element. -/
noncomputable def endpoint (a : M) (R L : Finset M) : Option M :=
  if h : (endpointCell a R L).Nonempty then some h.choose else none

/-- The table's specification. -/
theorem endpoint_eq_some_iff {a z : M} {R L : Finset M} :
    endpoint a R L = some z ↔ twoIdeal z = twoIdeal a ∧ rightIdeal z = R ∧ leftIdeal z = L := by
  rw [← mem_endpointCell]
  unfold endpoint
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hz
      exact Finset.card_le_one.1 (card_endpointCell_le_one a R L) _ h.choose_spec _ hz
  · simp only [false_iff]
    exact fun hz => h ⟨z, hz⟩

/-! ## Products that stay in a class (`alg:gap-product`) -/

/-- **`alg:gap-product`, list form**: a nonempty product whose first factor,
last factor and value lie in the class of `a` is the table entry at the first
factor's `R`-class and the last factor's `L`-class.  Survival of the product in
the class is a hypothesis. -/
theorem endpoint_list_prod {a : M} {l : List M} (hl : l ≠ [])
    (hhead : twoIdeal (l.head hl) = twoIdeal a) (hlast : twoIdeal (l.getLast hl) = twoIdeal a)
    (hprod : twoIdeal l.prod = twoIdeal a) :
    endpoint a (rightIdeal (l.head hl)) (leftIdeal (l.getLast hl)) = some l.prod :=
  endpoint_eq_some_iff.2 ⟨hprod, (rEq_list_prod hl (hprod.trans hhead.symm)).symm,
    (lEq_list_prod hl (hprod.trans hlast.symm)).symm⟩

/-- **`alg:gap-product`**: for `u < v`, the consecutive product
`x_u ⋯ x_{v-1}` (positions `[u, v)`), when it and its two end letters lie in the
class of `a`, is the table entry `h_J(R(x_u), L(x_{v-1}))`. -/
theorem endpoint_rangeProd {a : M} {n : ℕ} (x : Fin n → M) {u v : ℕ} (huv : u < v)
    (hfirst : twoIdeal (padAt x u) = twoIdeal a) (hlast : twoIdeal (padAt x (v - 1)) = twoIdeal a)
    (hprod : twoIdeal (rangeProd x u v) = twoIdeal a) :
    endpoint a (rightIdeal (padAt x u)) (leftIdeal (padAt x (v - 1))) = some (rangeProd x u v) := by
  have hL : rangeProd x u v = rangeProd x u (v - 1) * padAt x (v - 1) := by
    rw [← rangeProd_succ_self, rangeProd_split x (by omega) (by omega)]
    congr 1
    omega
  have hR : rangeProd x u v = padAt x u * rangeProd x (u + 1) v := by
    rw [← rangeProd_succ_self, rangeProd_split x (by omega) (by omega)]
  refine endpoint_eq_some_iff.2 ⟨hprod, ?_, ?_⟩
  · have h := hprod.trans hfirst.symm
    rw [hR] at h ⊢
    exact (rEq_mul_of_twoIdeal_eq h).symm
  · have h := hprod.trans hlast.symm
    rw [hL] at h ⊢
    exact (lEq_mul_of_twoIdeal_eq h).symm

/-- **The value of a gap** `[u, v)`: the identity for an empty gap, and
otherwise the table entry at the gap's end letters.  An empty gap never
consults the table. -/
noncomputable def gapProd (a : M) {n : ℕ} (x : Fin n → M) (u v : ℕ) : Option M :=
  if v ≤ u then some 1 else endpoint a (rightIdeal (padAt x u)) (leftIdeal (padAt x (v - 1)))

/-- **Gaps are evaluated exactly**: an empty gap gives the identity, and a
nonempty gap whose product and end letters stay in the class gives its
product. -/
theorem gapProd_eq_some {a : M} {n : ℕ} (x : Fin n → M) {u v : ℕ}
    (hsurv : u < v → twoIdeal (padAt x u) = twoIdeal a ∧ twoIdeal (padAt x (v - 1)) = twoIdeal a ∧
      twoIdeal (rangeProd x u v) = twoIdeal a) :
    gapProd a x u v = some (rangeProd x u v) := by
  unfold gapProd
  split_ifs with h
  · rw [rangeProd_eq_one_of_le x h]
  · obtain ⟨h1, h2, h3⟩ := hsurv (by omega)
    exact endpoint_rangeProd x (by omega) h1 h2 h3

end Green

/-! ## Induction over `J`-classes -/

section Induction

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M]

/-- The number of `J`-classes strictly above the class of `a`. -/
def numAbove (a : M) : ℕ := ((aboveJ a).image twoIdeal).card

/-- **Going up decreases the measure**: a strictly larger class has strictly
fewer classes above it. -/
theorem numAbove_lt_of_ssubset {a b : M} (h : twoIdeal a ⊂ twoIdeal b) :
    numAbove b < numAbove a := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩)
  · intro I hI
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hI
    exact Finset.mem_image.2 ⟨c, mem_aboveJ.2 (h.trans (mem_aboveJ.1 hc)), rfl⟩
  · have hb : twoIdeal b ∈ (aboveJ a).image twoIdeal :=
      Finset.mem_image.2 ⟨b, mem_aboveJ.2 h, rfl⟩
    rw [← heq] at hb
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 hb
    exact (ne_of_gt (mem_aboveJ.1 hc)) hcb

/-- There are fewer classes above `a` than elements of `M`. -/
theorem numAbove_lt_card (a : M) : numAbove a < Fintype.card M := by
  refine lt_of_le_of_lt Finset.card_image_le (Finset.card_lt_univ_of_notMem (x := a) ?_)
  rw [mem_aboveJ]
  exact lt_irrefl _

/-- **Induction from larger classes to smaller ones**: to prove `P a` one may
assume `P b` for every `b` in a strictly larger class. -/
theorem jClass_induction {P : M → Prop}
    (step : ∀ a, (∀ b, twoIdeal a ⊂ twoIdeal b → P b) → P a) (a : M) : P a :=
  (measure (numAbove (M := M))).wf.induction a fun a ih =>
    step a fun b hb => ih b (numAbove_lt_of_ssubset hb)

end Induction

/-! ## Block letters -/

section Block

variable {cfg : BlockConfig}

/-- **`alg:gap-product` for block letters**: if the diagonal tuples of the
first letter, the last letter and the product of a nonempty word lie in the
class of `a`, then the product's diagonal tuple is the table entry at the
first letter's `R`-class and the last letter's `L`-class. -/
theorem endpoint_diagHom_blockProd {n : ℕ} (Z : Fin (n + 1) → BlockLetter cfg) {a : cfg.Diag}
    (hfirst : twoIdeal (BlockLetter.diagHom (Z 0)) = twoIdeal a)
    (hlast : twoIdeal (BlockLetter.diagHom (Z (Fin.last n))) = twoIdeal a)
    (hprod : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a) :
    endpoint a (rightIdeal (BlockLetter.diagHom (Z 0)))
        (leftIdeal (BlockLetter.diagHom (Z (Fin.last n))))
      = some (BlockLetter.diagHom (blockProd Z)) := by
  have hl : (List.ofFn fun i => BlockLetter.diagHom (Z i)) ≠ [] := by simp
  have hhead : (List.ofFn fun i => BlockLetter.diagHom (Z i)).head hl
      = BlockLetter.diagHom (Z 0) := List.head_ofFn hl
  have hlast' : (List.ofFn fun i => BlockLetter.diagHom (Z i)).getLast hl
      = BlockLetter.diagHom (Z (Fin.last n)) := List.getLast_ofFn hl
  rw [diagHom_blockProd] at hprod ⊢
  rw [← hhead] at hfirst
  rw [← hlast'] at hlast
  rw [← hhead, ← hlast']
  exact endpoint_list_prod hl hfirst hlast hprod

/-- **Zero-weight evolution across a word is a table lookup**: under the
hypotheses of `endpoint_diagHom_blockProd`, every diagonal block of the
product matrix is the max-plus image of the corresponding component of the
table entry. -/
theorem diagBlock_wordMat_eq_of_endpoint {n : ℕ} (Z : Fin (n + 1) → BlockLetter cfg)
    {a z : cfg.Diag} (hfirst : twoIdeal (BlockLetter.diagHom (Z 0)) = twoIdeal a)
    (hlast : twoIdeal (BlockLetter.diagHom (Z (Fin.last n))) = twoIdeal a)
    (hprod : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a)
    (hz : endpoint a (rightIdeal (BlockLetter.diagHom (Z 0)))
      (leftIdeal (BlockLetter.diagHom (Z (Fin.last n)))) = some z) (r : Fin cfg.k) :
    diagBlock cfg (wordMat Z) r = ((z r : cfg.D r) : BMat (cfg.dim r)).toTrop := by
  rw [endpoint_diagHom_blockProd Z hfirst hlast hprod, Option.some.injEq] at hz
  rw [← blockProd_mat, BlockLetter.diagBlock_eq_diagHom, hz]

end Block

end MonoidProduct.BlockTriangular
