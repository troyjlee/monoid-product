import MonoidProduct.Tropical.LinProd
import MonoidProduct.Aperiodic.Defs
import Mathlib.Algebra.BigOperators.Fin
import QuantumQueryComplexity.Quantum.Complexity

set_option linter.style.header false

/-!
# Block upper triangular max-plus matrices

The setting of `main:statement` and `alg:section` in
`square-root-products-and-optimization.tex`.  Fix `k ≥ 1` blocks of positive
sizes `d₁, …, d_k` and, for each block `r`, a finite aperiodic monoid `D_r` of
Boolean `d_r × d_r` matrices.  A *block letter* is a max-plus matrix

```text
 X = [ A₁   B₁₂  ⋯  B₁ₖ ]
     [ -∞   A₂   ⋯  B₂ₖ ]
     [  ⋮        ⋱   ⋮  ]
     [ -∞   ⋯   -∞  A_k ]
```

whose diagonal blocks are the max-plus images of elements `A_r ∈ D_r`
(Boolean one is `0`, Boolean zero is `-∞`) and whose strictly upper blocks are
arbitrary elements of `Trop = WithBot ℝ`.  Diagonal blocks need not be
triangular: inside a block a Boolean transition may move to a smaller ordinary
state.

* `BMat m`: Boolean matrices under the Boolean product `(∨, ∧)`, with the
  injective max-plus embedding `BMat.toTrop` (`toTrop_mul`, `toTrop_one`).
* `BlockConfig`: the fixed structure `k, d_r, D_r`.  States are `Fin cfg.d`
  with `d = ∑ d_r`, identified with the disjoint union `Σ r, Fin d_r` by the
  explicit equivalence `cfg.idx`; `cfg.blk` is the block of a state.
* `IsBlockLetter`, `BlockLetter cfg`: block letters, a monoid under max-plus
  multiplication, and `BlockLetter.diagHom`, the diagonal projection to the
  product monoid `D = ∏ r, D_r`, a monoid homomorphism.
* `wordMat`, `fullProd`: the full product of a word, with
  `fullProd_eq_linProd` identifying it with the library's `linProd`.
* `ProductSqrtBound cfg`: the target statement of `main:statement`, with its
  quantifier order fixed: one coefficient for the configuration, then every
  finite record alphabet, every letter map and every length.  It is a
  definition only; nothing here proves it.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

noncomputable section

/-! ## Aperiodicity of finite products -/

/-- A finite product of aperiodic monoids is aperiodic: take the largest of the
coordinates' stabilisation exponents. -/
instance isAperiodicMonoid_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, IsAperiodicMonoid (M i)] : IsAperiodicMonoid (∀ i, M i) where
  stabilizes a := by
    have := Fintype.ofFinite ι
    choose N _ hpow using fun i => IsAperiodicMonoid.stabilizes (a i)
    refine ⟨Finset.univ.sup N + 1, Nat.succ_pos _, ?_⟩
    funext i
    simp only [Pi.pow_apply]
    exact pow_stab (hpow i) (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _))

/-! ## Boolean matrices -/

/-- A Boolean `m × m` matrix.  Multiplication is over the Boolean semiring
`(∨, ∧)`. -/
@[ext]
structure BMat (m : ℕ) where
  /-- The entry in row `a` and column `b`. -/
  entry : Fin m → Fin m → Bool
  deriving DecidableEq, Fintype

namespace BMat

variable {m : ℕ}

/-- The Boolean product: `(A * B) a b` holds iff `A a v` and `B v b` for some `v`. -/
instance : Mul (BMat m) :=
  ⟨fun A B => ⟨fun a b => decide (∃ v, A.entry a v = true ∧ B.entry v b = true)⟩⟩

/-- The Boolean identity matrix. -/
instance : One (BMat m) := ⟨⟨fun a b => decide (a = b)⟩⟩

lemma mul_entry_eq_true {A B : BMat m} {a b : Fin m} :
    (A * B).entry a b = true ↔ ∃ v, A.entry a v = true ∧ B.entry v b = true :=
  decide_eq_true_iff

lemma one_entry_eq_true {a b : Fin m} : (1 : BMat m).entry a b = true ↔ a = b :=
  decide_eq_true_iff

instance : Monoid (BMat m) where
  mul_assoc A B C := by
    ext a b
    rw [Bool.eq_iff_iff]
    simp only [mul_entry_eq_true]
    constructor
    · rintro ⟨w, ⟨v, hav, hvw⟩, hwb⟩
      exact ⟨v, hav, w, hvw, hwb⟩
    · rintro ⟨v, hav, w, hvw, hwb⟩
      exact ⟨w, ⟨v, hav, hvw⟩, hwb⟩
  one_mul A := by
    ext a b
    rw [Bool.eq_iff_iff, mul_entry_eq_true]
    constructor
    · rintro ⟨v, hav, hvb⟩
      rw [one_entry_eq_true] at hav
      subst hav
      exact hvb
    · intro h
      exact ⟨a, one_entry_eq_true.2 rfl, h⟩
  mul_one A := by
    ext a b
    rw [Bool.eq_iff_iff, mul_entry_eq_true]
    constructor
    · rintro ⟨v, hav, hvb⟩
      rw [one_entry_eq_true] at hvb
      subst hvb
      exact hav
    · intro h
      exact ⟨b, h, one_entry_eq_true.2 rfl⟩

/-- The max-plus image of a Boolean matrix: Boolean one is `0`, Boolean zero
is `-∞`. -/
noncomputable def toTrop (A : BMat m) : TMat m :=
  fun a b => if A.entry a b = true then 0 else ⊥

lemma toTrop_apply (A : BMat m) (a b : Fin m) :
    A.toTrop a b = if A.entry a b = true then 0 else ⊥ := rfl

/-- Every entry of a Boolean matrix's image is `0` or `-∞`. -/
lemma toTrop_eq_zero_or_bot (A : BMat m) (a b : Fin m) :
    A.toTrop a b = 0 ∨ A.toTrop a b = ⊥ := by
  rw [toTrop_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The embedding is multiplicative**: max-plus multiplication of the images
is Boolean multiplication. -/
theorem toTrop_mul (A B : BMat m) : (A * B).toTrop = tmul A.toTrop B.toTrop := by
  funext a b
  simp only [toTrop, tmul]
  by_cases h : ∃ v, A.entry a v = true ∧ B.entry v b = true
  · rw [ite_eq_left (mul_entry_eq_true.2 h)]
    obtain ⟨v, hav, hvb⟩ := h
    refine le_antisymm ?_ (Finset.sup_le fun w _ => ?_)
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun w =>
        (if A.entry a w = true then (0 : Trop) else ⊥) +
          (if B.entry w b = true then (0 : Trop) else ⊥)) (Finset.mem_univ v))
      simp [hav, hvb]
    · split_ifs <;> simp
  · rw [ite_eq_right fun h' => h (mul_entry_eq_true.1 h')]
    symm
    refine (Finset.sup_eq_bot_iff _ _).2 fun w _ => ?_
    by_cases hw : A.entry a w = true
    · have hb : ¬ B.entry w b = true := fun hb => h ⟨w, hw, hb⟩
      simp [hw, hb]
    · simp [hw]

/-- The identity goes to the max-plus identity. -/
theorem toTrop_one : (1 : BMat m).toTrop = tone m := by
  funext a b
  simp only [toTrop, tone, one_entry_eq_true]

/-- Read a Boolean matrix back from its max-plus image. -/
noncomputable def ofTrop (M : TMat m) : BMat m := ⟨fun a b => decide (M a b = 0)⟩

@[simp] theorem ofTrop_toTrop (A : BMat m) : ofTrop A.toTrop = A := by
  ext a b
  change decide (A.toTrop a b = 0) = A.entry a b
  rw [toTrop_apply]
  cases A.entry a b <;> simp

/-- The max-plus embedding is faithful. -/
theorem toTrop_injective : Function.Injective (toTrop (m := m)) := fun A B h => by
  rw [← ofTrop_toTrop A, h, ofTrop_toTrop]

end BMat

/-! ## The fixed configuration -/

/-- **The fixed structure**: a positive number `k` of diagonal blocks, positive
block sizes, and for each block a finite aperiodic monoid of Boolean matrices
(finiteness is automatic for Boolean matrices of a fixed size).  A `Submonoid`
contains the identity matrix, as the source allows. -/
structure BlockConfig where
  /-- The number of diagonal blocks. -/
  k : ℕ
  k_pos : 0 < k
  /-- The size of each diagonal block. -/
  dim : Fin k → ℕ
  dim_pos : ∀ r, 0 < dim r
  /-- The diagonal monoid of block `r`. -/
  D : (r : Fin k) → Submonoid (BMat (dim r))
  /-- Each diagonal monoid is aperiodic. -/
  aperiodic : ∀ r, IsAperiodicMonoid (D r)

namespace BlockConfig

variable (cfg : BlockConfig)

instance (r : Fin cfg.k) : IsAperiodicMonoid (cfg.D r) := cfg.aperiodic r

noncomputable instance (r : Fin cfg.k) : Fintype (cfg.D r) := Fintype.ofFinite _

/-- The total dimension `d = d₁ + ⋯ + d_k`. -/
def d : ℕ := ∑ r, cfg.dim r

/-- The explicit equivalence between the disjoint union of the block state
sets and the states `Fin d`. -/
def idx : (Σ r : Fin cfg.k, Fin (cfg.dim r)) ≃ Fin cfg.d := finSigmaFinEquiv

/-- The block containing a state. -/
def blk (i : Fin cfg.d) : Fin cfg.k := (cfg.idx.symm i).1

@[simp] lemma blk_idx (p : Σ r : Fin cfg.k, Fin (cfg.dim r)) : cfg.blk (cfg.idx p) = p.1 := by
  simp [blk]

/-- Every state is a block state. -/
lemma idx_symm (i : Fin cfg.d) : cfg.idx (cfg.idx.symm i) = i := cfg.idx.apply_symm_apply i

/-- The diagonal monoid `D = D₁ × ⋯ × D_k`, the monoid carrying the Green
classes of `alg:green`. -/
abbrev Diag : Type := (r : Fin cfg.k) → cfg.D r

/-- A supremum over all states is a supremum over block states. -/
lemma sup_univ_eq_sup_idx (f : Fin cfg.d → Trop) :
    Finset.univ.sup f = Finset.univ.sup fun p => f (cfg.idx p) := by
  rw [← Finset.map_univ_equiv cfg.idx, Finset.sup_map]
  rfl

end BlockConfig

variable {cfg : BlockConfig}

/-! ## Block letters -/

/-- Everything strictly below the block diagonal is `-∞`. -/
def IsBlockUpper (cfg : BlockConfig) (M : TMat cfg.d) : Prop :=
  ∀ i j, cfg.blk j < cfg.blk i → M i j = ⊥

/-- The diagonal block `r` of a matrix, in local coordinates. -/
def diagBlock (cfg : BlockConfig) (M : TMat cfg.d) (r : Fin cfg.k) : TMat (cfg.dim r) :=
  fun a b => M (cfg.idx ⟨r, a⟩) (cfg.idx ⟨r, b⟩)

/-- **A block letter**: block upper triangular, with every diagonal block the
max-plus image of an element of the corresponding diagonal monoid.  The
strictly upper blocks are unrestricted. -/
structure IsBlockLetter (cfg : BlockConfig) (M : TMat cfg.d) : Prop where
  upper : IsBlockUpper cfg M
  diag : ∀ r, ∃ A ∈ cfg.D r, diagBlock cfg M r = A.toTrop

/-- What a block letter is, unfolded: `-∞` strictly below the block diagonal,
and on each diagonal block `r` the entries `A a b ∈ {0, -∞}` of the max-plus
image of some `A ∈ D_r`. -/
theorem isBlockLetter_iff {M : TMat cfg.d} :
    IsBlockLetter cfg M ↔ (∀ i j, cfg.blk j < cfg.blk i → M i j = ⊥) ∧
      ∀ r, ∃ A ∈ cfg.D r, ∀ a b, M (cfg.idx ⟨r, a⟩) (cfg.idx ⟨r, b⟩) =
        if A.entry a b = true then 0 else ⊥ := by
  constructor
  · rintro ⟨hup, hdiag⟩
    refine ⟨hup, fun r => ?_⟩
    obtain ⟨A, hA, h⟩ := hdiag r
    exact ⟨A, hA, fun a b => congrFun (congrFun h a) b⟩
  · rintro ⟨hup, hdiag⟩
    refine ⟨hup, fun r => ?_⟩
    obtain ⟨A, hA, h⟩ := hdiag r
    exact ⟨A, hA, funext fun a => funext fun b => h a b⟩

lemma isBlockUpper_tone : IsBlockUpper cfg (tone cfg.d) := fun i j h => by
  have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
  simp [tone, hij]

lemma diagBlock_tone (r : Fin cfg.k) : diagBlock cfg (tone cfg.d) r = tone (cfg.dim r) := by
  funext a b
  simp only [diagBlock, tone, cfg.idx.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and]

/-- Block upper triangularity is closed under max-plus multiplication. -/
lemma IsBlockUpper.tmul {M N : TMat cfg.d} (hM : IsBlockUpper cfg M) (hN : IsBlockUpper cfg N) :
    IsBlockUpper cfg (tmul M N) := fun i j hij => by
  refine (Finset.sup_eq_bot_iff _ _).2 fun v _ => ?_
  rcases lt_or_ge (cfg.blk v) (cfg.blk i) with h | h
  · rw [hM i v h, WithBot.bot_add]
  · rw [hN v j (lt_of_lt_of_le hij h), WithBot.add_bot]

/-- **The diagonal projection is multiplicative**: a diagonal block of a
product of block upper triangular matrices is the product of the diagonal
blocks.  A path from block `r` back to block `r` cannot leave the block. -/
lemma diagBlock_tmul {M N : TMat cfg.d} (hM : IsBlockUpper cfg M) (hN : IsBlockUpper cfg N)
    (r : Fin cfg.k) :
    diagBlock cfg (tmul M N) r = tmul (diagBlock cfg M r) (diagBlock cfg N r) := by
  funext a b
  simp only [diagBlock, tmul]
  rw [cfg.sup_univ_eq_sup_idx]
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rcases p with ⟨r', c⟩
    rcases lt_trichotomy r' r with h | rfl | h
    · rw [hM _ _ (by simpa using h), WithBot.bot_add]
      exact bot_le
    · exact Finset.le_sup (f := fun c => M (cfg.idx ⟨r', a⟩) (cfg.idx ⟨r', c⟩) +
        N (cfg.idx ⟨r', c⟩) (cfg.idx ⟨r', b⟩)) (Finset.mem_univ c)
    · rw [hN _ _ (by simpa using h), WithBot.add_bot]
      exact bot_le
  · exact Finset.le_sup (f := fun p : Σ r : Fin cfg.k, Fin (cfg.dim r) =>
      M (cfg.idx ⟨r, a⟩) (cfg.idx p) + N (cfg.idx p) (cfg.idx ⟨r, b⟩))
      (Finset.mem_univ (⟨r, c⟩ : Σ r : Fin cfg.k, Fin (cfg.dim r)))

lemma isBlockLetter_tone : IsBlockLetter cfg (tone cfg.d) where
  upper := isBlockUpper_tone
  diag r := ⟨1, one_mem _, by rw [diagBlock_tone, BMat.toTrop_one]⟩

/-- Block letters are closed under max-plus multiplication. -/
lemma IsBlockLetter.tmul {M N : TMat cfg.d} (hM : IsBlockLetter cfg M)
    (hN : IsBlockLetter cfg N) : IsBlockLetter cfg (tmul M N) where
  upper := hM.upper.tmul hN.upper
  diag r := by
    obtain ⟨A, hA, hMA⟩ := hM.diag r
    obtain ⟨B, hB, hNB⟩ := hN.diag r
    exact ⟨A * B, mul_mem hA hB, by rw [diagBlock_tmul hM.upper hN.upper, hMA, hNB,
      BMat.toTrop_mul]⟩

/-- Same-block entries of a block letter are `0` or `-∞`: stays inside a block
carry no weight. -/
lemma IsBlockLetter.eq_zero_or_bot {M : TMat cfg.d} (hM : IsBlockLetter cfg M) {i j : Fin cfg.d}
    (h : cfg.blk i = cfg.blk j) : M i j = 0 ∨ M i j = ⊥ := by
  obtain ⟨⟨r, a⟩, rfl⟩ := cfg.idx.surjective i
  obtain ⟨⟨r', b⟩, rfl⟩ := cfg.idx.surjective j
  simp only [BlockConfig.blk_idx] at h
  subst h
  obtain ⟨A, -, hA⟩ := hM.diag r
  have := congrFun (congrFun hA a) b
  simp only [diagBlock] at this
  rw [this]
  exact BMat.toTrop_eq_zero_or_bot A a b

/-- **The block letters of a configuration**: the matrix together with the
proof of its shape.  A query returns the whole matrix. -/
@[ext]
structure BlockLetter (cfg : BlockConfig) where
  /-- The full max-plus matrix. -/
  mat : TMat cfg.d
  isBlockLetter : IsBlockLetter cfg mat

namespace BlockLetter

instance : Mul (BlockLetter cfg) :=
  ⟨fun X Y => ⟨tmul X.mat Y.mat, X.isBlockLetter.tmul Y.isBlockLetter⟩⟩

instance : One (BlockLetter cfg) := ⟨⟨tone cfg.d, isBlockLetter_tone⟩⟩

@[simp] lemma mul_mat (X Y : BlockLetter cfg) : (X * Y).mat = tmul X.mat Y.mat := rfl

@[simp] lemma one_mat : (1 : BlockLetter cfg).mat = tone cfg.d := rfl

/-- **The block monoid** `𝓑(D₁, …, D_k)`. -/
instance : Monoid (BlockLetter cfg) where
  mul_assoc X Y Z := BlockLetter.ext (tmul_assoc _ _ _)
  one_mul X := BlockLetter.ext (tone_tmul _)
  mul_one X := BlockLetter.ext (tmul_tone _)

/-- The diagonal label of block `r`, read off the matrix (no extra oracle). -/
noncomputable def diagLabel (X : BlockLetter cfg) (r : Fin cfg.k) : cfg.D r :=
  ⟨BMat.ofTrop (diagBlock cfg X.mat r), by
    obtain ⟨A, hA, h⟩ := X.isBlockLetter.diag r
    rw [h, BMat.ofTrop_toTrop]
    exact hA⟩

/-- The diagonal block is the image of the diagonal label. -/
theorem diagBlock_eq (X : BlockLetter cfg) (r : Fin cfg.k) :
    diagBlock cfg X.mat r = ((X.diagLabel r : cfg.D r) : BMat (cfg.dim r)).toTrop := by
  obtain ⟨A, -, h⟩ := X.isBlockLetter.diag r
  rw [h]
  change A.toTrop = (BMat.ofTrop (diagBlock cfg X.mat r)).toTrop
  rw [h, BMat.ofTrop_toTrop]

/-- A same-block entry in local coordinates. -/
theorem mat_idx_idx (X : BlockLetter cfg) (r : Fin cfg.k) (a b : Fin (cfg.dim r)) :
    X.mat (cfg.idx ⟨r, a⟩) (cfg.idx ⟨r, b⟩)
      = ((X.diagLabel r : cfg.D r) : BMat (cfg.dim r)).toTrop a b :=
  congrFun (congrFun (X.diagBlock_eq r) a) b

/-- Lower blocks are `-∞`. -/
theorem mat_eq_bot (X : BlockLetter cfg) {i j : Fin cfg.d} (h : cfg.blk j < cfg.blk i) :
    X.mat i j = ⊥ :=
  X.isBlockLetter.upper i j h

/-- **The diagonal projection `δ : 𝓑 → D`**, a monoid homomorphism. -/
noncomputable def diagHom : BlockLetter cfg →* cfg.Diag where
  toFun X r := X.diagLabel r
  map_one' := by
    funext r
    refine Subtype.ext (BMat.toTrop_injective ?_)
    rw [← diagBlock_eq]
    simp [diagBlock_tone, BMat.toTrop_one]
  map_mul' X Y := by
    funext r
    refine Subtype.ext (BMat.toTrop_injective ?_)
    rw [← diagBlock_eq]
    simp only [Pi.mul_apply, Submonoid.coe_mul, BMat.toTrop_mul, ← diagBlock_eq, mul_mat]
    exact diagBlock_tmul X.isBlockLetter.upper Y.isBlockLetter.upper r

lemma diagHom_apply (X : BlockLetter cfg) (r : Fin cfg.k) : diagHom X r = X.diagLabel r := rfl

/-- The diagonal block of a letter is the image of its diagonal tuple. -/
theorem diagBlock_eq_diagHom (X : BlockLetter cfg) (r : Fin cfg.k) :
    diagBlock cfg X.mat r = ((diagHom X r : cfg.D r) : BMat (cfg.dim r)).toTrop :=
  X.diagBlock_eq r

/-! ### Building a letter from its blocks -/

/-- The diagonal part of `build A`, on block states: the max-plus image of
`A r` on the diagonal block `r`, and `-∞` between different blocks. -/
def diagEntry (A : cfg.Diag) (p q : Σ r : Fin cfg.k, Fin (cfg.dim r)) : Trop :=
  if h : p.1 = q.1 then
    ((A p.1 : cfg.D _) : BMat _).toTrop p.2 (Fin.cast (congrArg cfg.dim h.symm) q.2)
  else ⊥

lemma diagEntry_mk_mk (A : cfg.Diag) (r : Fin cfg.k) (a b : Fin (cfg.dim r)) :
    diagEntry A ⟨r, a⟩ ⟨r, b⟩ = ((A r : cfg.D r) : BMat _).toTrop a b := by
  simp [diagEntry]

/-- The entry of `build A B` at a pair of states: `B` strictly above the block
diagonal, the max-plus image of `A r` on the diagonal block `r`, and `-∞`
below. -/
def buildEntry (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) (i j : Fin cfg.d) : Trop :=
  if cfg.blk i < cfg.blk j then B i j else diagEntry A (cfg.idx.symm i) (cfg.idx.symm j)

lemma buildEntry_idx_idx (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) (r : Fin cfg.k)
    (a b : Fin (cfg.dim r)) :
    buildEntry A B (cfg.idx ⟨r, a⟩) (cfg.idx ⟨r, b⟩) = ((A r : cfg.D r) : BMat _).toTrop a b := by
  have hlt : ¬ cfg.blk (cfg.idx ⟨r, a⟩) < cfg.blk (cfg.idx ⟨r, b⟩) := by simp
  rw [buildEntry, ite_eq_right hlt, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    diagEntry_mk_mk]

lemma isBlockLetter_buildEntry (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) :
    IsBlockLetter cfg (buildEntry A B) where
  upper i j h := by
    have h1 : ¬ cfg.blk i < cfg.blk j := not_lt.2 h.le
    have h2 : ¬ (cfg.idx.symm i).1 = (cfg.idx.symm j).1 := fun e => (ne_of_gt h) e
    rw [buildEntry, ite_eq_right h1, diagEntry, dite_eq_right h2]
  diag r := ⟨A r, (A r).2, by
    funext a b
    exact buildEntry_idx_idx A B r a b⟩

/-- **The block letter with diagonal tuple `A` and strictly upper entries
`B`** (the entries of `B` on or below the block diagonal are ignored). -/
def build (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) : BlockLetter cfg :=
  ⟨buildEntry A B, isBlockLetter_buildEntry A B⟩

lemma build_mat_of_lt (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) {i j : Fin cfg.d}
    (h : cfg.blk i < cfg.blk j) : (build A B).mat i j = B i j := by
  simp [build, buildEntry, h]

lemma build_mat_idx_idx (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) (r : Fin cfg.k)
    (a b : Fin (cfg.dim r)) :
    (build A B).mat (cfg.idx ⟨r, a⟩) (cfg.idx ⟨r, b⟩) = ((A r : cfg.D r) : BMat _).toTrop a b :=
  buildEntry_idx_idx A B r a b

/-- The diagonal tuple of `build A B` is `A`. -/
theorem diagHom_build (A : cfg.Diag) (B : Fin cfg.d → Fin cfg.d → Trop) :
    diagHom (build A B) = A := by
  funext r
  refine Subtype.ext (BMat.toTrop_injective ?_)
  rw [diagHom_apply, ← diagBlock_eq]
  funext a b
  exact build_mat_idx_idx A B r a b

/-- Every block letter is built from its diagonal tuple and its own entries. -/
theorem build_diagHom (X : BlockLetter cfg) : build (diagHom X) X.mat = X := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := cfg.idx.surjective i
  obtain ⟨⟨r', b⟩, rfl⟩ := cfg.idx.surjective j
  rcases lt_trichotomy r r' with h | rfl | h
  · exact build_mat_of_lt _ _ (by simpa using h)
  · rw [build_mat_idx_idx, X.mat_idx_idx, diagHom_apply]
  · rw [X.mat_eq_bot (by simpa using h), (build _ _).mat_eq_bot (by simpa using h)]

end BlockLetter

/-! ## Products of words -/

section Words

variable {k : ℕ}

-- `linProd` carries the alphabet instances of its section without using them.
set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- Renaming the alphabet of a tropical word. -/
lemma linProd_comp {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (letter : σ → TMat k) (g : τ → σ) :
    ∀ (n : ℕ) (x : Fin n → τ),
      linProd letter n (fun i => g (x i)) = linProd (fun a => letter (g a)) n x
  | 0, _ => rfl
  | n + 1, x => by
      rw [linProd_succ, linProd_succ]
      congr 1
      exact linProd_comp letter g n fun i => x i.castSucc

end Words

/-- The full max-plus product `Z₀ ⊗ ⋯ ⊗ Z_{n-1}` of a word of block letters. -/
noncomputable def wordMat {n : ℕ} (Z : Fin n → BlockLetter cfg) : TMat cfg.d :=
  linProd (fun i => (Z i).mat) n id

/-- The product of a word in the block monoid. -/
def blockProd {n : ℕ} (Z : Fin n → BlockLetter cfg) : BlockLetter cfg := (List.ofFn Z).prod

@[simp] lemma wordMat_zero (Z : Fin 0 → BlockLetter cfg) : wordMat Z = tone cfg.d := rfl


lemma wordMat_succ {n : ℕ} (Z : Fin (n + 1) → BlockLetter cfg) :
    wordMat Z = tmul (wordMat fun i => Z i.castSucc) (Z (Fin.last n)).mat := by
  rw [wordMat, linProd_succ, wordMat]
  congr 1
  exact linProd_comp (fun i => (Z i).mat) Fin.castSucc n id

/-- A one-letter word multiplies to its letter. -/
lemma wordMat_one (Z : Fin 1 → BlockLetter cfg) : wordMat Z = (Z 0).mat := by
  rw [wordMat_succ, wordMat_zero, tone_tmul]
  rfl

/-- **The tropical product is the monoid product.** -/
theorem blockProd_mat : ∀ {n : ℕ} (Z : Fin n → BlockLetter cfg), (blockProd Z).mat = wordMat Z
  | 0, Z => by simp [blockProd]
  | n + 1, Z => by
      rw [wordMat_succ, ← blockProd_mat, blockProd, blockProd, List.ofFn_succ', List.prod_concat,
        BlockLetter.mul_mat]

/-- A word of identity letters multiplies to the identity matrix. -/
theorem wordMat_const_one (n : ℕ) :
    wordMat (fun _ : Fin n => (1 : BlockLetter cfg)) = tone cfg.d := by
  rw [← blockProd_mat, blockProd, List.prod_eq_one fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rfl]
  rfl

/-- The product matrix of a word is again a block letter. -/
theorem isBlockLetter_wordMat {n : ℕ} (Z : Fin n → BlockLetter cfg) :
    IsBlockLetter cfg (wordMat Z) := by
  rw [← blockProd_mat]
  exact (blockProd Z).isBlockLetter

/-- **Lower blocks of a product are `-∞`.** -/
theorem wordMat_eq_bot_of_blk_lt {n : ℕ} (Z : Fin n → BlockLetter cfg) {s t : Fin cfg.d}
    (h : cfg.blk t < cfg.blk s) : wordMat Z s t = ⊥ :=
  (isBlockLetter_wordMat Z).upper s t h

/-- The diagonal tuple of a product is the product of the diagonal tuples. -/
theorem diagHom_blockProd {n : ℕ} (Z : Fin n → BlockLetter cfg) :
    BlockLetter.diagHom (blockProd Z) = (List.ofFn fun i => BlockLetter.diagHom (Z i)).prod := by
  rw [blockProd, map_list_prod, List.map_ofFn]
  rfl

/-- **Diagonal blocks of a product are Boolean products**: the diagonal block
`r` of the full product is the max-plus image of the product, in `D_r`, of the
letters' diagonal labels. -/
theorem diagBlock_wordMat {n : ℕ} (Z : Fin n → BlockLetter cfg) (r : Fin cfg.k) :
    diagBlock cfg (wordMat Z) r
      = (((List.ofFn fun i => BlockLetter.diagHom (Z i)).prod r : cfg.D r) :
          BMat (cfg.dim r)).toTrop := by
  rw [← blockProd_mat, BlockLetter.diagBlock_eq_diagHom, diagHom_blockProd]

/-- The full product of a word over a record alphabet `S`, read through a
letter map. -/
noncomputable def fullProd {S : Type} (letter : S → BlockLetter cfg) {n : ℕ} (x : Fin n → S) :
    TMat cfg.d :=
  wordMat fun i => letter (x i)

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- For a finite alphabet, `fullProd` is the library's ordered tropical product
`linProd`. -/
theorem fullProd_eq_linProd {S : Type} [Fintype S] [DecidableEq S] (letter : S → BlockLetter cfg)
    {n : ℕ} (x : Fin n → S) :
    fullProd letter x = linProd (fun a => (letter a).mat) n x :=
  (linProd_comp (fun a => (letter a).mat) x n id).symm

@[simp] lemma fullProd_zero {S : Type} (letter : S → BlockLetter cfg) (x : Fin 0 → S) :
    fullProd letter x = tone cfg.d := rfl

/-! ## The target statement -/

/-- **The target statement of `main:statement`** for a fixed configuration:
one coefficient `C ≥ 0`, chosen before the alphabet, such that for every
finite record alphabet `S`, every letter map `S → 𝓑(D₁, …, D_k)` and every
length `n`, the exact full product (the whole matrix) is computed with error at
most `1/3` by an algorithm making an attained number `q ≤ C·√n` of queries,
each returning one complete record.  For `n ≥ 1` this is the paper's
`⌈C√n⌉` query bound.  `C` may depend on the configuration only.

This is a definition; `BlockTriangular.productSqrtBound` (`Jones/LevelOne.lean`) proves it for
every configuration. -/
def ProductSqrtBound (cfg : BlockConfig) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S] (letter : S → BlockLetter cfg)
    (n : ℕ), ∃ q ∈ QueryCounts (id : (Fin n → S) → Fin n → S)
      (fun x : Fin n → S => fullProd letter x) (1 / 3), (q : ℝ) ≤ C * Real.sqrt n

/-- The target statement, unfolded. -/
theorem productSqrtBound_iff :
    ProductSqrtBound cfg ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S]
      (letter : S → BlockLetter cfg) (n : ℕ), ∃ q ∈ QueryCounts (id : (Fin n → S) → Fin n → S)
        (fun x : Fin n → S => linProd (fun i : Fin n => (letter (x i)).mat) n id) (1 / 3),
          (q : ℝ) ≤ C * Real.sqrt n :=
  Iff.rfl

/-- **The empty word costs no query**: its product is the identity matrix. -/
theorem zero_mem_queryCounts_fullProd_zero {S : Type} [Fintype S] [DecidableEq S]
    (letter : S → BlockLetter cfg) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ∈ QueryCounts (id : (Fin 0 → S) → Fin 0 → S)
      (fun x : Fin 0 → S => fullProd letter x) ε :=
  mem_queryCounts (computesWithErrorOn_const _ (tone cfg.d) (fun _ => rfl) hε)

end

end MonoidProduct.BlockTriangular
