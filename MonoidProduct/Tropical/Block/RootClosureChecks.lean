import MonoidProduct.Tropical.Block.RootBlocks

set_option linter.style.header false

/-!
# Regression checks for division closure and the diagonal root families

* `hasRootFamily_A2`, `hasRootFamily_B2`: the two five-element Rees monoids with identity.
* `hasRootFamily_four_kinds`: a direct product of one monoid of each proved kind (Boolean
  unitriangular, partial translations, Rees, commutative aperiodic: `Fin 2` under
  multiplication).
* `diagonalRootFamily_pi_empty`: the empty direct product has the family with coefficient `0`.
* `divides_partialTranslations`: the Boolean partial translations divide `Mₖ`.
* `productSqrtBound_boolDiag_three`, `productSqrtBound_dyck_one` (`M₁ = B₂¹`),
  `productSqrtBound_utri_two_three`: concrete configurations, unconditionally.
* `mixedConfig`, `productSqrtBound_mixed`: two blocks of different kinds, partial translations
  of `{0, 1}` and the unitriangular Boolean `3 × 3` matrices.
-/

namespace MonoidProduct.BlockTriangular.RootClosureChecks

open QuantumQueryComplexity

/-- **`A₂¹`.** -/
theorem hasRootFamily_A2 : HasRootFamily Infix.A2 :=
  hasRootFamily_rees _

/-- **`B₂¹`.** -/
theorem hasRootFamily_B2 : HasRootFamily Infix.B2 :=
  hasRootFamily_rees _

/-- `Fin 2` under multiplication is idempotent, hence aperiodic. -/
private theorem rcc_isAperiodic_fin_two : IsAperiodicMonoid (Fin 2) :=
  ⟨fun a => ⟨1, one_pos, by fin_cases a <;> decide⟩⟩

/-- **One monoid of each kind**, in one direct product. -/
theorem hasRootFamily_four_kinds : HasRootFamily (BUT 3 × DyckNF 2 × Infix.B2 × Fin 2) := by
  have := rcc_isAperiodic_fin_two
  exact (hasRootFamily_but 3).prod <| (hasRootFamily_dyck 2).prod <|
    hasRootFamily_B2.prod (hasRootFamily_comm (Fin 2))

/-- **The empty direct product** costs nothing. -/
theorem diagonalRootFamily_pi_empty (F : Empty → Type) [∀ i, Monoid (F i)]
    [∀ i, DecidableEq (F i)] : DiagonalRootFamily ((i : Empty) → F i) 0 := by
  simpa using DiagonalRootFamily.pi (F := F) (A := fun _ => 0) (fun i => i.elim)

/-- The Boolean partial translations divide `Mₖ`. -/
theorem divides_partialTranslations (k : ℕ) : Divides (partialTranslations k) (DyckNF k) :=
  Divides.of_surjective (dyckBoolHom k).mrangeRestrict (MonoidHom.mrangeRestrict_surjective _)

/-- Three diagonal entries in `{0, -∞}`. -/
theorem productSqrtBound_boolDiag_three : ProductSqrtBound (boolDiagConfig 3 (by norm_num)) :=
  productSqrtBound_boolDiag 3 _

/-- One block of partial translations of `{0, 1}` (`M₁ = B₂¹`). -/
theorem productSqrtBound_dyck_one : ProductSqrtBound (dyckConfig 1) :=
  productSqrtBound_dyckConfig 1

/-- Two full unitriangular Boolean blocks, of sizes `2` and `3`. -/
theorem productSqrtBound_utri_two_three :
    ProductSqrtBound (utriConfig 2 (by norm_num) ![2, 3] (by decide)) :=
  productSqrtBound_utriConfig _ _ _ _

/-- **Two blocks of different kinds**: partial translations of `{0, 1}`, then the unitriangular
Boolean `3 × 3` matrices. -/
abbrev mixedConfig : BlockConfig where
  k := 2
  k_pos := by norm_num
  dim := ![2, 3]
  dim_pos := by decide
  D := Fin.cases (partialTranslations 1) (Fin.cases (utriSubmonoid 3) fun j => j.elim0)
  aperiodic := Fin.cases (isAperiodic_partialTranslations 1)
    (Fin.cases (isAperiodic_utriSubmonoid 3) fun j => j.elim0)

theorem productSqrtBound_mixed : ProductSqrtBound mixedConfig := by
  refine productSqrtBound_of_blocks fun r => ?_
  refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) r
  · exact hasRootFamily_partialTranslations 1
  · exact hasRootFamily_utri 3

end MonoidProduct.BlockTriangular.RootClosureChecks
