import MonoidProduct.Tropical.Block.RootInstances
import MonoidProduct.Tropical.Block.RootQuery

set_option linter.style.header false

/-!
# The block theorem for diagonal monoids with root families

The block theorem `productSqrtBound_of_diagonalRoot` needs one diagonal square-root family for
the diagonal monoid `cfg.Diag = D₁ × ⋯ × D_k`.  By `DiagonalRootFamily.pi` it suffices to have one
for each diagonal block, and by `jg:division-closure` for a monoid that each block divides.  This
gives the block theorem unconditionally for several classes of diagonal blocks:

* `productSqrtBound_of_blocks`: every diagonal block has a root family;
  `productSqrtBound_of_divides`: every diagonal block divides a monoid with a root family;
* `productSqrtBound_of_comm`: commutative diagonal blocks (finite and aperiodic by the
  configuration); `boolDiagConfig`, `productSqrtBound_boolDiag`: max-plus upper triangular
  matrices whose diagonal entries are `0` or `-∞`;
* `utriSubmonoid m` (the upper unitriangular Boolean `m × m` matrices, a copy of `UT_m(𝔹)`),
  `productSqrtBound_of_le_utri`: diagonal blocks of unitriangular Boolean matrices;
  `utriConfig`, `productSqrtBound_utriConfig`: the full unitriangular blocks;
* `dyckBoolHom` (the faithful Boolean representation of the partial-translation monoid `Mₖ` by
  its action on the heights `0, …, k`), `partialTranslations k` (its image),
  `productSqrtBound_of_embeds_dyck`: diagonal blocks embedding in some `Mₖ`;
  `dyckConfig`, `productSqrtBound_dyckConfig`: one block of partial translations (`M₁ = B₂¹`).

The general case, every finite aperiodic diagonal monoid, needs the Jones square-root theorem
and Auinger's generation theorem; it is `BlockTriangular.productSqrtBound`
(`Jones/LevelOne.lean`).
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

variable {cfg : BlockConfig}

/-! ## From the blocks to the diagonal monoid -/

/-- **The diagonal family of the diagonal monoid** from one family per block: `2 ∑ᵣ Aᵣ`. -/
theorem diagonalRootFamily_diag {A : Fin cfg.k → ℝ}
    (h : ∀ r, DiagonalRootFamily (cfg.D r) (A r)) :
    DiagonalRootFamily cfg.Diag (2 * ∑ r, A r) :=
  DiagonalRootFamily.pi h

theorem hasRootFamily_diag (h : ∀ r, HasRootFamily (cfg.D r)) : HasRootFamily cfg.Diag :=
  HasRootFamily.pi h

/-- The block theorem from a root family of the diagonal monoid. -/
theorem productSqrtBound_of_hasRootFamily (h : HasRootFamily cfg.Diag) : ProductSqrtBound cfg := by
  obtain ⟨A, hA⟩ := hasRootFamily_iff.1 h
  exact productSqrtBound_of_diagonalRoot hA

/-- **The block theorem when every diagonal block has a root family.** -/
theorem productSqrtBound_of_blocks (h : ∀ r, HasRootFamily (cfg.D r)) : ProductSqrtBound cfg :=
  productSqrtBound_of_hasRootFamily (hasRootFamily_diag h)

/-- **The block theorem when every diagonal block divides a monoid with a root family.** -/
theorem productSqrtBound_of_divides
    (h : ∀ r, ∃ (M : Type) (_ : Monoid M), HasRootFamily M ∧ Divides (cfg.D r) M) :
    ProductSqrtBound cfg :=
  productSqrtBound_of_blocks fun r => by
    obtain ⟨M, _, hM, hd⟩ := h r
    exact hM.of_divides hd

/-- **Commutative diagonal blocks.** -/
theorem productSqrtBound_of_comm (h : ∀ r (a b : cfg.D r), a * b = b * a) :
    ProductSqrtBound cfg :=
  productSqrtBound_of_blocks fun r => by
    let _ : CommMonoid (cfg.D r) := { (inferInstance : Monoid (cfg.D r)) with mul_comm := h r }
    have : IsAperiodicMonoid (cfg.D r) := cfg.aperiodic r
    exact hasRootFamily_comm (cfg.D r)

/-! ## Diagonal entries `0` or `-∞` -/

/-- The entries of a Boolean `1 × 1` product. -/
private theorem rb_mul_entry_one (A B : BMat 1) (a b : Fin 1) :
    (A * B).entry a b = (A.entry 0 0 && B.entry 0 0) := by
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  rw [Bool.eq_iff_iff, BMat.mul_entry_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, hv'⟩
    obtain rfl := Subsingleton.elim v 0
    exact ⟨hv, hv'⟩
  · rintro ⟨hv, hv'⟩
    exact ⟨0, hv, hv'⟩

/-- Boolean `1 × 1` matrices are idempotent. -/
private theorem rb_mul_self_one (A : BMat 1) : A * A = A := by
  ext a b
  rw [rb_mul_entry_one, Bool.and_self]
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  rfl

/-- Boolean `1 × 1` matrices commute. -/
private theorem rb_mul_comm_one (A B : BMat 1) : A * B = B * A := by
  ext a b
  rw [rb_mul_entry_one, rb_mul_entry_one, Bool.and_comm]

/-- Boolean `1 × 1` matrices are idempotent, so `BMat 1` is aperiodic. -/
theorem isAperiodic_top_one : IsAperiodicMonoid (⊤ : Submonoid (BMat 1)) :=
  ⟨fun a => ⟨1, one_pos, Subtype.ext (by
    rw [pow_one, pow_two, Submonoid.coe_mul, rb_mul_self_one])⟩⟩

/-- **Boolean diagonal entries**: `k` blocks of size one, each diagonal entry `0` or `-∞`. -/
abbrev boolDiagConfig (k : ℕ) (hk : 0 < k) : BlockConfig where
  k := k
  k_pos := hk
  dim _ := 1
  dim_pos _ := one_pos
  D _ := ⊤
  aperiodic _ := isAperiodic_top_one

/-- **Max-plus upper triangular products with diagonal entries `0` or `-∞`**, unconditionally. -/
theorem productSqrtBound_boolDiag (k : ℕ) (hk : 0 < k) :
    ProductSqrtBound (boolDiagConfig k hk) :=
  productSqrtBound_of_comm fun _ a b => Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact rb_mul_comm_one _ _)

/-! ## Unitriangular Boolean diagonal blocks -/

/-- **The upper unitriangular Boolean matrices** (`UT_m(𝔹)`). -/
def utriSubmonoid (m : ℕ) : Submonoid (BMat m) where
  carrier := {A | IsBUtri A.entry}
  mul_mem' hA hB := IsBUtri.bmul hA hB
  one_mem' := isBUtri_bone

/-- The copy of `UT_m(𝔹)`: the same matrices. -/
def utriHom (m : ℕ) : utriSubmonoid m →* BUT m where
  toFun A := ⟨A.1.entry, A.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem utriHom_injective (m : ℕ) : Function.Injective (utriHom m) := fun _ _ h =>
  Subtype.ext (BMat.ext (congrArg BUT.mat h))

theorem hasRootFamily_utri (m : ℕ) : HasRootFamily (utriSubmonoid m) :=
  (hasRootFamily_but m).comap (utriHom m) (utriHom_injective m)

/-- Unitriangular Boolean matrices are aperiodic: their powers increase and stabilise. -/
theorem isAperiodic_utriSubmonoid (m : ℕ) : IsAperiodicMonoid (utriSubmonoid m) := by
  refine ⟨fun A => ?_⟩
  have hmono : Monotone fun j : ℕ => ((A : BMat m) ^ j).entry := by
    refine monotone_nat_of_le_succ fun j a b => ?_
    rw [Bool.le_iff_imp]
    intro hj
    rw [pow_succ, BMat.mul_entry_eq_true]
    exact ⟨b, hj, A.2.diag b⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨_, hmono⟩
  refine ⟨n + 1, Nat.succ_pos n, Subtype.ext ?_⟩
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  ext a b
  have h1 : ((A : BMat m) ^ n).entry = ((A : BMat m) ^ (n + 1)).entry :=
    hn (n + 1) (Nat.le_succ n)
  have h2 : ((A : BMat m) ^ n).entry = ((A : BMat m) ^ (n + 1 + 1)).entry :=
    hn (n + 1 + 1) (by omega)
  rw [← h1, ← h2]

/-- **Diagonal blocks of unitriangular Boolean matrices.** -/
theorem productSqrtBound_of_le_utri (h : ∀ r, cfg.D r ≤ utriSubmonoid (cfg.dim r)) :
    ProductSqrtBound cfg :=
  productSqrtBound_of_blocks fun r =>
    (hasRootFamily_utri _).comap (Submonoid.inclusion (h r)) (Submonoid.inclusion_injective (h r))

/-- **Full unitriangular Boolean diagonal blocks** of sizes `m r`. -/
abbrev utriConfig (k : ℕ) (hk : 0 < k) (m : Fin k → ℕ) (hm : ∀ r, 0 < m r) : BlockConfig where
  k := k
  k_pos := hk
  dim := m
  dim_pos := hm
  D r := utriSubmonoid (m r)
  aperiodic r := isAperiodic_utriSubmonoid (m r)

theorem productSqrtBound_utriConfig (k : ℕ) (hk : 0 < k) (m : Fin k → ℕ) (hm : ∀ r, 0 < m r) :
    ProductSqrtBound (utriConfig k hk m hm) :=
  productSqrtBound_of_le_utri fun _ => le_rfl

/-! ## Partial-translation diagonal blocks -/

/-- **The Boolean representation of `Mₖ`**: entry `(a, b)` holds iff the partial translation
sends height `a` to height `b`. -/
def dyckBoolHom (k : ℕ) : DyckNF k →* BMat (k + 1) where
  toFun x := ⟨fun a b => decide (x.toEnd.run (some a) = some b)⟩
  map_one' := by
    ext a b
    change decide _ = decide (a = b)
    simp [DyckNF.toEnd_one]
  map_mul' x y := by
    ext a b
    rw [Bool.eq_iff_iff, BMat.mul_entry_eq_true]
    simp only [decide_eq_true_eq, DyckNF.toEnd_mul, ThenEnd.mul_run]
    rcases hx : x.toEnd.run (some a) with _ | w
    · simp
    · simp

/-- The representation is faithful. -/
theorem dyckBoolHom_injective (k : ℕ) : Function.Injective (dyckBoolHom k) := by
  intro x y hxy
  have he : ∀ a b, x.toEnd.run (some a) = some b ↔ y.toEnd.run (some a) = some b := fun a b => by
    have := congrArg (fun A : BMat (k + 1) => A.entry a b) hxy
    simpa [dyckBoolHom] using this
  refine DyckNF.toEnd_injective (ThenEnd.ext fun s => ?_)
  rcases s with _ | a
  · rw [DyckNF.toEnd_run_none, DyckNF.toEnd_run_none]
  · exact Option.ext fun b => he a b

/-- **The partial translations of `{0, …, k}`** as Boolean matrices. -/
def partialTranslations (k : ℕ) : Submonoid (BMat (k + 1)) := MonoidHom.mrange (dyckBoolHom k)

theorem hasRootFamily_partialTranslations (k : ℕ) : HasRootFamily (partialTranslations k) :=
  (hasRootFamily_dyck k).map (dyckBoolHom k).mrangeRestrict
    (MonoidHom.mrangeRestrict_surjective _)

theorem isAperiodic_partialTranslations (k : ℕ) : IsAperiodicMonoid (partialTranslations k) := by
  unfold partialTranslations
  refine ⟨fun a => ?_⟩
  obtain ⟨x, rfl⟩ := MonoidHom.mrangeRestrict_surjective (dyckBoolHom k) a
  obtain ⟨N, hN, hx⟩ := IsAperiodicMonoid.stabilizes x
  exact ⟨N, hN, by rw [← map_pow, ← map_pow, hx]⟩

/-- **Diagonal blocks embedding in partial-translation monoids.** -/
theorem productSqrtBound_of_embeds_dyck
    (h : ∀ r, ∃ (k : ℕ) (φ : cfg.D r →* DyckNF k), Function.Injective φ) :
    ProductSqrtBound cfg :=
  productSqrtBound_of_blocks fun r => by
    obtain ⟨k, φ, hφ⟩ := h r
    exact (hasRootFamily_dyck k).comap φ hφ

/-- **One block of partial translations** of `{0, …, h}`. -/
abbrev dyckConfig (h : ℕ) : BlockConfig where
  k := 1
  k_pos := one_pos
  dim _ := h + 1
  dim_pos _ := Nat.succ_pos h
  D _ := partialTranslations h
  aperiodic _ := isAperiodic_partialTranslations h

theorem productSqrtBound_dyckConfig (h : ℕ) : ProductSqrtBound (dyckConfig h) :=
  productSqrtBound_of_blocks fun _ => hasRootFamily_partialTranslations h

end MonoidProduct.BlockTriangular
