import MonoidProduct.Tropical.Block.Paths
import MonoidProduct.Tropical.Block.Special

set_option linter.style.header false

/-!
# Regression checks for block letters and block paths

Literal finite examples for `Tropical/Block/Defs.lean` and
`Tropical/Block/Paths.lean`.

* `resetConfig`: two blocks of size two, each with the aperiodic diagonal
  monoid `{1, reset}`, where `reset` sends every local state to local state
  `0`.  The Boolean reset moves *down* in ordinary state index, so a block
  diagonal need not be triangular.
* `resetLetter` has diagonal `(reset, 1)` and no strictly upper entry;
  `jumpLetter` has identity diagonal and the single strictly upper entry `5`,
  from local state `0` of block `0` to local state `0` of block `1`.
* `entry_jump_direct`: a letter-by-letter check that the direct jump from
  local state `1` is missing, while the reset from local state `1` to local
  state `0` is allowed (`entry_reset_down`).
* `wordMat_reset_jump`: the product `resetLetter ⊗ jumpLetter` has entry `5`
  from local state `1` of block `0` to block `1`.  The only finite term passes
  through local state `0` of block `0` (`reset_jump_middle`), which has the
  smaller state index (`st_lt`).
* `wordMat_reset_jump_missing`: the entry from local state `0` to local state
  `1` of block `0` is `-∞`, so every block path between them has weight `-∞`
  (`all_bpaths_missing`).
* Zero letters, one letter and identity words.
-/

namespace MonoidProduct.BlockTriangular.AlgebraChecks

open QuantumQueryComplexity

/-- The Boolean reset: every local state moves to local state `0`. -/
def resetMat : BMat 2 := ⟨fun _ b => decide (b = 0)⟩

lemma resetMat_mul_self : resetMat * resetMat = resetMat := by
  ext a b
  rw [Bool.eq_iff_iff, BMat.mul_entry_eq_true]
  simp [resetMat]

lemma fin2_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

/-- The diagonal monoid `{1, reset}`. -/
def resetMonoid : Submonoid (BMat 2) where
  carrier := {A | A = 1 ∨ A = resetMat}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro A B (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inr resetMat_mul_self

/-- Both elements are idempotent, so the monoid is aperiodic. -/
instance : IsAperiodicMonoid resetMonoid where
  stabilizes a := by
    refine ⟨1, one_pos, Subtype.ext ?_⟩
    rcases a with ⟨A, rfl | rfl⟩
    · simp
    · change resetMat ^ 1 = resetMat ^ 2
      rw [pow_one, pow_two, resetMat_mul_self]

/-- Two blocks of size two, each with diagonal monoid `{1, reset}`. -/
abbrev resetConfig : BlockConfig where
  k := 2
  k_pos := two_pos
  dim _ := 2
  dim_pos _ := two_pos
  D _ := resetMonoid
  aperiodic _ := inferInstance

/-- Local state `a` of block `r`. -/
abbrev st (r a : Fin 2) : Fin resetConfig.d := resetConfig.idx ⟨r, a⟩

/-- The reset, as a diagonal label. -/
def reset : resetMonoid := ⟨resetMat, Or.inr rfl⟩

/-- Diagonal `(reset, 1)`, nothing strictly above the block diagonal. -/
noncomputable def resetLetter : BlockLetter resetConfig :=
  BlockLetter.build (fun r => if r = 0 then reset else 1) fun _ _ => ⊥

/-- Identity diagonal and the single strictly upper entry `5`, from local
state `0` of block `0` to local state `0` of block `1`. -/
noncomputable def jumpLetter : BlockLetter resetConfig :=
  BlockLetter.build 1 fun i j => if i = st 0 0 ∧ j = st 1 0 then ((5 : ℝ) : Trop) else ⊥

lemma resetLetter_mat (a r c : Fin 2) :
    resetLetter.mat (st 0 a) (st r c) = if r = 0 ∧ c = 0 then 0 else ⊥ := by
  obtain rfl | rfl := fin2_cases r
  · rw [resetLetter, BlockLetter.build_mat_idx_idx]
    simp [reset, resetMat, BMat.toTrop_apply]
  · rw [resetLetter, BlockLetter.build_mat_of_lt _ _ (by simp)]
    simp

lemma jumpLetter_mat (r c : Fin 2) :
    jumpLetter.mat (st r c) (st 1 0) = if r = 0 ∧ c = 0 then ((5 : ℝ) : Trop)
      else if r = 1 ∧ c = 0 then 0 else ⊥ := by
  obtain rfl | rfl := fin2_cases r
  · rw [jumpLetter, BlockLetter.build_mat_of_lt _ _ (by simp)]
    simp [resetConfig.idx.injective.eq_iff]
  · rw [jumpLetter, BlockLetter.build_mat_idx_idx]
    obtain rfl | rfl := fin2_cases c <;> simp [BMat.toTrop_apply, BMat.one_entry_eq_true]

/-- The Boolean reset moves from local state `1` down to local state `0`. -/
theorem entry_reset_down : resetLetter.mat (st 0 1) (st 0 0) = 0 := by
  rw [resetLetter_mat]
  simp

/-- The direct jump from local state `1` of block `0` is missing. -/
theorem entry_jump_direct : jumpLetter.mat (st 0 1) (st 1 0) = ⊥ := by
  rw [jumpLetter_mat]
  simp

lemma wordMat_pair (X Y : BlockLetter resetConfig) : wordMat ![X, Y] = tmul X.mat Y.mat := by
  rw [wordMat_succ, wordMat_one]
  rfl

/-- **A downward move inside a block, then a jump**: the product entry from
local state `1` of block `0` to local state `0` of block `1` is `5`.  The only
finite term moves from local state `1` to local state `0` inside block `0`
before the jump (`reset_jump_middle`). -/
theorem wordMat_reset_jump :
    wordMat ![resetLetter, jumpLetter] (st 0 1) (st 1 0) = ((5 : ℝ) : Trop) := by
  rw [wordMat_pair, tmul, resetConfig.sup_univ_eq_sup_idx]
  refine le_antisymm (Finset.sup_le fun p _ => ?_) ?_
  · rcases p with ⟨r, c⟩
    change resetLetter.mat (st 0 1) (st r c) + jumpLetter.mat (st r c) (st 1 0) ≤ _
    rw [resetLetter_mat, jumpLetter_mat]
    obtain rfl | rfl := fin2_cases r <;> obtain rfl | rfl := fin2_cases c <;> simp
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun p =>
      resetLetter.mat (st 0 1) (resetConfig.idx p) + jumpLetter.mat (resetConfig.idx p) (st 1 0))
      (Finset.mem_univ (⟨0, 0⟩ : Σ _ : Fin 2, Fin 2)))
    change _ = resetLetter.mat (st 0 1) (st 0 0) + jumpLetter.mat (st 0 0) (st 1 0)
    rw [resetLetter_mat, jumpLetter_mat]
    simp

/-- **The finite path moves down**: in `resetLetter ⊗ jumpLetter`, the only
middle state giving a finite term from local state `1` of block `0` to block
`1` is local state `0` of block `0`, which has the smaller state index. -/
theorem reset_jump_middle (p : Σ _ : Fin 2, Fin 2)
    (hp : resetLetter.mat (st 0 1) (resetConfig.idx p) + jumpLetter.mat (resetConfig.idx p) (st 1 0)
      ≠ ⊥) : p = ⟨0, 0⟩ := by
  rcases p with ⟨r, c⟩
  change resetLetter.mat (st 0 1) (st r c) + jumpLetter.mat (st r c) (st 1 0) ≠ ⊥ at hp
  rw [resetLetter_mat, jumpLetter_mat] at hp
  obtain rfl | rfl := fin2_cases r <;> obtain rfl | rfl := fin2_cases c <;> simp at hp ⊢

/-- Local state `0` of block `0` has a smaller state index than local state `1`. -/
theorem st_lt : st 0 0 < st 0 1 := by
  rw [Fin.lt_def]
  change (finSigmaFinEquiv (⟨0, 0⟩ : Σ _ : Fin 2, Fin 2) : ℕ) <
    (finSigmaFinEquiv (⟨0, 1⟩ : Σ _ : Fin 2, Fin 2) : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  simp

/-- **Missing paths**: the reset never reaches local state `1` of block `0`,
and the identity keeps it there, so this entry is `-∞`. -/
theorem wordMat_reset_jump_missing :
    wordMat ![resetLetter, jumpLetter] (st 0 0) (st 0 1) = ⊥ := by
  rw [wordMat_pair, tmul, resetConfig.sup_univ_eq_sup_idx]
  refine (Finset.sup_eq_bot_iff _ _).2 fun p _ => ?_
  rcases p with ⟨r, c⟩
  change resetLetter.mat (st 0 0) (st r c) + jumpLetter.mat (st r c) (st 0 1) = ⊥
  rw [resetLetter_mat]
  obtain rfl | rfl := fin2_cases r <;> obtain rfl | rfl := fin2_cases c
  · rw [jumpLetter, BlockLetter.build_mat_idx_idx]
    simp [BMat.toTrop_apply, BMat.one_entry_eq_true]
  all_goals simp

/-- Consequently every block path between those states has weight `-∞`. -/
theorem all_bpaths_missing :
    ∀ h ∈ bpathMono resetConfig 2 (st 0 0) (st 0 1),
      tpathWeight (fun j => (![resetLetter, jumpLetter] j).mat) id h = ⊥ :=
  (wordMat_eq_bot_iff _ _ _).1 wordMat_reset_jump_missing

/-- The empty word multiplies to the identity matrix. -/
example (Z : Fin 0 → BlockLetter resetConfig) : wordMat Z = tone resetConfig.d := wordMat_zero Z

/-- A one-letter word multiplies to its letter. -/
example : wordMat ![resetLetter] = resetLetter.mat := wordMat_one _

/-- A word of identity letters multiplies to the identity matrix. -/
example : wordMat (fun _ : Fin 3 => (1 : BlockLetter resetConfig)) = tone resetConfig.d :=
  wordMat_const_one 3

/-- The diagonal tuple of `resetLetter ⊗ jumpLetter` is `(reset, 1)`. -/
example : BlockLetter.diagHom (blockProd ![resetLetter, jumpLetter])
    = fun r => if r = 0 then reset else 1 := by
  rw [diagHom_blockProd]
  simp [resetLetter, jumpLetter, BlockLetter.diagHom_build]

end MonoidProduct.BlockTriangular.AlgebraChecks
