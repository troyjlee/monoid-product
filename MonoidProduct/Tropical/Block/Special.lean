import MonoidProduct.Tropical.Block.Defs
import MonoidProduct.Tropical.Unitriangular

set_option linter.style.header false

/-!
# The two special cases of the block monoid

`main:special-cases` in `square-root-products-and-optimization.tex`:

* **scalar diagonal blocks.**  With `k` blocks of size one and the trivial
  diagonal monoid `{1}`, the block letters are exactly the upper unitriangular
  max-plus matrices: `scalarMulEquiv` is a monoid isomorphism onto the
  library's `UTrop k`, through the state relabelling `scalarEquiv`, which sends
  block `r` to its unique state.  Products correspond
  (`scalarMulEquiv_blockProd`).
* **one block.**  With a single block the strictly upper part is empty, and the
  block monoid is the diagonal monoid itself: `oneBlockMulEquiv` is a monoid
  isomorphism onto `D`, so one-block products are products in `D`.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

noncomputable section

/-- The trivial monoid `{1}` is aperiodic. -/
instance isAperiodicMonoid_bot {M : Type*} [Monoid M] : IsAperiodicMonoid (⊥ : Submonoid M) where
  stabilizes a := ⟨1, one_pos, by
    have ha : a = 1 := Subtype.ext (Submonoid.mem_bot.1 a.2)
    subst ha
    simp⟩

/-! ## Relabelling the states of a matrix -/

section Reindex

variable {k d : ℕ}

/-- Max-plus multiplication commutes with relabelling the states. -/
lemma tmul_reindex (e : Fin k ≃ Fin d) (M N : TMat d) (s t : Fin k) :
    tmul M N (e s) (e t) = tmul (fun a b => M (e a) (e b)) (fun a b => N (e a) (e b)) s t := by
  simp only [tmul]
  rw [← Finset.map_univ_equiv e, Finset.sup_map]
  rfl

lemma tone_reindex (e : Fin k ≃ Fin d) (s t : Fin k) : tone d (e s) (e t) = tone k s t := by
  simp only [tone, e.injective.eq_iff]

end Reindex

/-! ## Scalar diagonal blocks -/

/-- **Scalar diagonal blocks**: `k` blocks of size one, each with the trivial
diagonal monoid `{1}`. -/
abbrev scalarConfig (k : ℕ) (hk : 0 < k) : BlockConfig where
  k := k
  k_pos := hk
  dim _ := 1
  dim_pos _ := one_pos
  D _ := ⊥
  aperiodic _ := isAperiodicMonoid_bot

variable {k : ℕ} {hk : 0 < k}

/-- Block `r` of the scalar configuration has the single state
`scalarEquiv k hk r`. -/
def scalarEquiv (k : ℕ) (hk : 0 < k) : Fin k ≃ Fin (scalarConfig k hk).d :=
  (Equiv.sigmaUnique (Fin k) fun _ => Fin 1).symm.trans (scalarConfig k hk).idx

@[simp] lemma blk_scalarEquiv (r : Fin k) : (scalarConfig k hk).blk (scalarEquiv k hk r) = r := by
  change (scalarConfig k hk).blk ((scalarConfig k hk).idx ⟨r, (default : Fin 1)⟩) = r
  exact BlockConfig.blk_idx (scalarConfig k hk) ⟨r, (default : Fin 1)⟩

lemma scalarEquiv_symm (i : Fin (scalarConfig k hk).d) :
    (scalarEquiv k hk).symm i = (scalarConfig k hk).blk i := rfl

/-- The relabelled matrix of a scalar block letter is unitriangular. -/
lemma isUtri_scalar (X : BlockLetter (scalarConfig k hk)) :
    IsUtri fun s t => X.mat (scalarEquiv k hk s) (scalarEquiv k hk t) where
  diag s := by
    change X.mat ((scalarConfig k hk).idx ⟨s, default⟩) ((scalarConfig k hk).idx ⟨s, default⟩) = 0
    rw [X.mat_idx_idx]
    have h1 : ((X.diagLabel s : (scalarConfig k hk).D s) : BMat 1) = 1 :=
      Submonoid.mem_bot.1 (X.diagLabel s).2
    rw [h1, BMat.toTrop_one]
    simp [tone]
  below s t hts := X.mat_eq_bot (by rw [blk_scalarEquiv, blk_scalarEquiv]; exact hts)

/-- A unitriangular matrix, as a scalar block letter. -/
lemma isBlockLetter_ofUtri {U : TMat k} (hU : IsUtri U) :
    IsBlockLetter (scalarConfig k hk)
      (fun i j => U ((scalarEquiv k hk).symm i) ((scalarEquiv k hk).symm j)) where
  upper i j h := hU.below _ _ h
  diag r := ⟨1, one_mem _, by
    funext a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp only [diagBlock, scalarEquiv_symm, BMat.toTrop_one, tone, ite_true]
    rw [BlockConfig.blk_idx (scalarConfig k hk) ⟨r, a⟩]
    exact hU.diag r⟩

/-- **Scalar diagonal blocks give the unitriangular monoid**: the block monoid
of the scalar configuration is isomorphic to `U_k(𝕋)` by relabelling the
states. -/
def scalarMulEquiv (k : ℕ) (hk : 0 < k) : BlockLetter (scalarConfig k hk) ≃* UTrop k where
  toFun X := UTrop.mk (fun s t => X.mat (scalarEquiv k hk s) (scalarEquiv k hk t))
    (isUtri_scalar X)
  invFun U := ⟨_, isBlockLetter_ofUtri U.isUtri⟩
  left_inv X := BlockLetter.ext (by
    funext i j
    simp only [UTrop.val_mk, Equiv.apply_symm_apply])
  right_inv U := UTrop.ext (by
    funext s t
    simp only [UTrop.val_mk, Equiv.symm_apply_apply])
  map_mul' X Y := UTrop.ext (by
    funext s t
    simp only [UTrop.val_mk, UTrop.val_mul, BlockLetter.mul_mat, tmul_reindex])

@[simp] lemma scalarMulEquiv_val (X : BlockLetter (scalarConfig k hk)) (s t : Fin k) :
    (scalarMulEquiv k hk X).val s t = X.mat (scalarEquiv k hk s) (scalarEquiv k hk t) := rfl

/-- **Products correspond**: the relabelled full product of scalar block letters
is the product, in `U_k(𝕋)`, of the corresponding unitriangular matrices. -/
theorem scalarMulEquiv_blockProd {n : ℕ} (Z : Fin n → BlockLetter (scalarConfig k hk)) :
    scalarMulEquiv k hk (blockProd Z) = (List.ofFn fun i => scalarMulEquiv k hk (Z i)).prod := by
  rw [blockProd, map_list_prod, List.map_ofFn]
  rfl

/-- The entries of a scalar product are the entries of the unitriangular
product. -/
theorem wordMat_scalarEquiv {n : ℕ} (Z : Fin n → BlockLetter (scalarConfig k hk)) (s t : Fin k) :
    wordMat Z (scalarEquiv k hk s) (scalarEquiv k hk t)
      = (List.ofFn fun i => scalarMulEquiv k hk (Z i)).prod.val s t := by
  rw [← scalarMulEquiv_blockProd, scalarMulEquiv_val, blockProd_mat]

/-! ## One block -/

/-- **One block**: a single diagonal block of size `m` with diagonal monoid
`D`. -/
abbrev oneBlock (m : ℕ) (hm : 0 < m) (D : Submonoid (BMat m)) [IsAperiodicMonoid D] :
    BlockConfig where
  k := 1
  k_pos := one_pos
  dim _ := m
  dim_pos _ := hm
  D _ := D
  aperiodic _ := inferInstance

variable {m : ℕ} {hm : 0 < m} {D : Submonoid (BMat m)} [IsAperiodicMonoid D]

/-- In a one-block configuration every state is in block `0`. -/
lemma oneBlock_idx_symm (i : Fin (oneBlock m hm D).d) :
    (oneBlock m hm D).idx ⟨0, ((oneBlock m hm D).idx.symm i).2⟩ = i := by
  have h0 : ((oneBlock m hm D).idx.symm i).1 = 0 := Subsingleton.elim _ _
  conv_rhs => rw [← (oneBlock m hm D).idx_symm i]
  congr 1
  exact Sigma.ext h0.symm HEq.rfl

/-- The matrix of a one-block letter is the image of its diagonal label. -/
lemma oneBlock_mat (X : BlockLetter (oneBlock m hm D)) (i j : Fin (oneBlock m hm D).d) :
    X.mat i j = ((X.diagLabel 0 : D) : BMat m).toTrop ((oneBlock m hm D).idx.symm i).2
      ((oneBlock m hm D).idx.symm j).2 := by
  conv_lhs => rw [← oneBlock_idx_symm i, ← oneBlock_idx_symm j]
  exact X.mat_idx_idx 0 _ _

/-- An element of `D`, as a one-block letter. -/
lemma isBlockLetter_oneBlock (A : D) :
    IsBlockLetter (oneBlock m hm D)
      (fun i j => (A : BMat m).toTrop ((oneBlock m hm D).idx.symm i).2
        ((oneBlock m hm D).idx.symm j).2) where
  upper i j h := absurd h (by simp [Subsingleton.elim ((oneBlock m hm D).blk j)
    ((oneBlock m hm D).blk i)])
  diag r := ⟨A, A.2, by
    funext a b
    have hr : r = 0 := Subsingleton.elim _ _
    subst hr
    simp [diagBlock]⟩

/-- **One block gives the diagonal monoid**: the block monoid of a one-block
configuration is isomorphic to `D` by the diagonal projection. -/
def oneBlockMulEquiv : BlockLetter (oneBlock m hm D) ≃* D where
  toFun X := X.diagLabel 0
  invFun A := ⟨_, isBlockLetter_oneBlock A⟩
  left_inv X := BlockLetter.ext (by
    funext i j
    exact (oneBlock_mat X i j).symm)
  right_inv A := by
    refine Subtype.ext (BMat.toTrop_injective ?_)
    rw [← BlockLetter.diagBlock_eq]
    funext a b
    simp [diagBlock]
  map_mul' X Y := by
    have := congrFun (BlockLetter.diagHom.map_mul X Y) 0
    simpa only [BlockLetter.diagHom_apply, Pi.mul_apply] using this

/-- The isomorphism is the diagonal label of the single block. -/
@[simp] lemma oneBlockMulEquiv_apply (X : BlockLetter (oneBlock m hm D)) :
    oneBlockMulEquiv X = X.diagLabel 0 := rfl

/-- **One-block products are products in `D`.** -/
theorem oneBlockMulEquiv_blockProd {n : ℕ} (Z : Fin n → BlockLetter (oneBlock m hm D)) :
    oneBlockMulEquiv (blockProd Z) = (List.ofFn fun i => oneBlockMulEquiv (Z i)).prod := by
  rw [blockProd, map_list_prod, List.map_ofFn]
  rfl

end

end MonoidProduct.BlockTriangular
