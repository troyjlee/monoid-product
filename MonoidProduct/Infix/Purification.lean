import QuantumQueryComplexity.Duality.GramOn
import QuantumQueryComplexity.SchurMultiplier
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The finite Gram-matrix core of adaptive purification

This file formalizes the geometric Gram kernel used in Lemma `infix-purify`
of `constant.tex`. It does not postulate, or construct, the capped quantum
separator procedure. A preparation factorization and validity factors are
separate prerequisites, not consequences of this file.
-/

namespace MonoidProduct.Infix.Purification

open Matrix QuantumQueryComplexity
open scoped Matrix
open Filter

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The entrywise geometric kernel, not the matrix inverse. -/
noncomputable def geometricKernel (B : Matrix X X ℝ) : Matrix X X ℝ :=
  fun x y => (1 - B x y)⁻¹

/-- Entrywise natural powers of a positive semidefinite matrix remain PSD. -/
theorem posSemidef_entrywise_pow {B : Matrix X X ℝ} (hB : B.PosSemidef) (k : ℕ) :
    (Matrix.of fun x y => B x y ^ k).PosSemidef := by
  induction k with
  | zero => simpa using (posSemidef_allOnes (n := X))
  | succ k ih =>
      have heq : (Matrix.of fun x y => B x y ^ (k + 1)) =
          (Matrix.of fun x y => B x y ^ k) ⊙ B := by
        ext x y; simp [Matrix.hadamard_apply, pow_succ]
      rw [heq]
      exact ih.hadamard hB

/-- The convergent entrywise geometric series of a PSD kernel is again PSD.
Finite rank-one decomposition therefore supplies finite-dimensional vectors. -/
theorem geometricKernel_posSemidef {B : Matrix X X ℝ} (hB : B.PosSemidef)
    (hsmall : ∀ x y, |B x y| < 1) : (geometricKernel B).PosSemidef := by
  let S : ℕ → Matrix X X ℝ := fun n => ∑ k ∈ Finset.range n, Matrix.of fun x y => B x y ^ k
  have hS (n : ℕ) : (S n).PosSemidef :=
    Matrix.posSemidef_sum _ (fun k _ => posSemidef_entrywise_pow hB k)
  have hlim : Tendsto S atTop (nhds (geometricKernel B)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    simpa [S, Matrix.sum_apply, geometricKernel] using
      (hasSum_geometric_of_norm_lt_one (ξ := B x y)
        (by simpa only [Real.norm_eq_abs] using hsmall x y)).tendsto_sum_nat
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hlim (Eventually.of_forall hS)

/-- A finite family realizing the geometric Gram kernel, with its exact norms. -/
theorem exists_geometric_gram {B : Matrix X X ℝ} (hB : B.PosSemidef)
    (hsmall : ∀ x y, |B x y| < 1) :
    ∃ (d : ℕ) (r : X → Fin d → ℝ),
      (∀ x y, ∑ j, r x j * r y j = (1 - B x y)⁻¹) ∧
      (∀ x, ∑ j, r x j * r x j = (1 - B x x)⁻¹) := by
  obtain ⟨d, r, hr⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (geometricKernel_posSemidef hB hsmall)
  have heq (x y : X) : ∑ j, r j x * r j y = (1 - B x y)⁻¹ := by
    have h := congrFun₂ hr x y
    simpa [geometricKernel, Matrix.sum_apply, Matrix.vecMulVec_apply] using h.symm
  exact ⟨d, fun x j => r j x, heq, fun x => heq x x⟩


/-- Cauchy--Schwarz for a real positive semidefinite kernel. -/
theorem entry_sq_le_diag_mul {B : Matrix X X ℝ} (hB : B.PosSemidef) (x y : X) :
    B x y ^ 2 ≤ B x x * B y y := by
  obtain ⟨d, r, hr⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  have heq (x y : X) : B x y = ∑ j, r j x * r j y := by
    rw [hr]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  simpa only [heq, ← pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => r j x) (fun j => r j y))

/-- Diagonal mass strictly below one ensures convergence at every entry. -/
theorem entry_abs_lt_one {B : Matrix X X ℝ} (hB : B.PosSemidef)
    (hdiag : ∀ x, B x x < 1) (x y : X) : |B x y| < 1 := by
  have hsq := entry_sq_le_diag_mul hB x y
  have hx : 0 ≤ B x x := hB.diag_nonneg
  have hy : 0 ≤ B y y := hB.diag_nonneg
  have hxy : B x x * B y y < 1 := by nlinarith [hdiag x, hdiag y]
  have habs := sq_abs (B x y)
  nlinarith [abs_nonneg (B x y)]

/-- The purified Gram kernel. The good mass is `A`, and the bad mass is `B`. -/
noncomputable def purifiedKernel (A B : Matrix X X ℝ) : Matrix X X ℝ :=
  A ⊙ geometricKernel B

/-- Exact purification preserves positivity and normalizes every input state. -/
theorem purifiedKernel_state {A B : Matrix X X ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdiag : ∀ x, B x x < 1) (hnorm : ∀ x, A x x + B x x = 1) :
    (purifiedKernel A B).PosSemidef ∧ ∀ x, purifiedKernel A B x x = 1 := by
  refine ⟨hA.hadamard (geometricKernel_posSemidef hB (entry_abs_lt_one hB hdiag)), ?_⟩
  intro x
  have hs : 1 - B x x ≠ 0 := ne_of_gt (sub_pos.mpr (hdiag x))
  have hAx : A x x = 1 - B x x := by linarith [hnorm x]
  simp [purifiedKernel, geometricKernel, Matrix.hadamard_apply, hAx, hs]

/-- The algebraic identity behind the exact purifier, with no approximation. -/
theorem purifiedKernel_complement {A B : Matrix X X ℝ}
    (hsmall : ∀ x y, |B x y| < 1) (x y : X) :
    1 - purifiedKernel A B x y =
      (1 - A x y - B x y) * geometricKernel B x y := by
  have hb : 1 - B x y ≠ 0 := by
    have := (abs_lt.mp (hsmall x y)).2
    linarith
  simp only [purifiedKernel, geometricKernel, Matrix.hadamard_apply]
  field_simp
  ring

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- Tensor every query-witness vector with a state whose Gram matrix is `R`. -/
noncomputable def tensorGram (G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ)
    (R : Matrix X X ℝ) : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ :=
  G ⊙ R.submatrix Prod.fst Prod.fst

/-- Tensoring PSD witnesses with a PSD kernel preserves finite Gram positivity. -/
theorem tensorGram_posSemidef
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ} {R : Matrix X X ℝ}
    (hG : G.PosSemidef) (hR : R.PosSemidef) : (tensorGram G R).PosSemidef :=
  hG.hadamard (hR.submatrix Prod.fst)

/-- Tensoring multiplies the filtered kernel entrywise. -/
theorem gramROn_tensorGram (read : X → ι → σ)
    (G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ) (R : Matrix X X ℝ) :
    gramROn read (tensorGram G R) = gramROn read G ⊙ R := by
  ext x y
  simp only [gramROn_apply, tensorGram, Matrix.hadamard_apply,
    Matrix.submatrix_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Tensoring multiplies both loads by the diagonal entry, input by input. -/
theorem gramCostOn_tensorGram
    (G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ) (R : Matrix X X ℝ)
    (b : Bool) (x : X) :
    gramCostOn (tensorGram G R) b x = gramCostOn G b x * R x x := by
  simp [gramCostOn, tensorGram, Matrix.hadamard_apply, Matrix.submatrix_apply,
    Finset.sum_mul]

/-- The input-dependent purifier at the Gram-factor level. The numerator
factorization is a premise; the conclusion constructs exact complement factors
of the normalized kernel. This is not a quantum-procedure existence assertion. -/
theorem purify_factorization (read : X → ι → σ)
    {A B : Matrix X X ℝ}
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ} {W : X → ℝ} {δ : ℝ}
    (hG : G.PosSemidef) (hB : B.PosSemidef) (hδ : 0 < δ)
    (hs : ∀ x, δ ≤ 1 - B x x)
    (hfactor : ∀ x y, gramROn read G x y = 1 - A x y - B x y)
    (hload : ∀ b x, gramCostOn G b x ≤ W x) :
    ∃ H : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn read H x y = 1 - purifiedKernel A B x y) ∧
      (∀ b x, gramCostOn H b x ≤ W x / δ) := by
  have hdiag (x : X) : B x x < 1 := by linarith [hs x]
  have hsmall := entry_abs_lt_one hB hdiag
  refine ⟨tensorGram G (geometricKernel B),
    tensorGram_posSemidef hG (geometricKernel_posSemidef hB hsmall), ?_, ?_⟩
  · intro x y
    rw [gramROn_tensorGram, Matrix.hadamard_apply, hfactor,
      purifiedKernel_complement hsmall]
  · intro b x
    have hW : 0 ≤ W x := (gramCostOn_nonneg hG b x).trans (hload b x)
    have hspos : 0 < 1 - B x x := hδ.trans_le (hs x)
    rw [gramCostOn_tensorGram, geometricKernel]
    calc gramCostOn G b x * (1 - B x x)⁻¹
        ≤ W x * (1 - B x x)⁻¹ :=
          mul_le_mul_of_nonneg_right (hload b x) (inv_nonneg.mpr hspos.le)
      _ ≤ W x / δ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hW hδ (hs x)


/-- Restrict a state Gram matrix to one Boolean value of a validity predicate. -/
noncomputable def restrictKernel (C : Matrix X X ℝ) (v : X → Bool) (b : Bool) :
    Matrix X X ℝ := Matrix.of fun x y => if v x = b ∧ v y = b then C x y else 0

/-- Projecting onto valid (or invalid) labels preserves Gram positivity. -/
theorem restrictKernel_posSemidef {C : Matrix X X ℝ} (hC : C.PosSemidef)
    (v : X → Bool) (b : Bool) : (restrictKernel C v b).PosSemidef := by
  let e : X → ℝ := fun x => if v x = b then 1 else 0
  have he : (vecMulVec e e).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star e
  have heq : restrictKernel C v b = C ⊙ vecMulVec e e := by
    ext x y
    simp only [restrictKernel, Matrix.of_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply, e]
    by_cases hx : v x = b <;> by_cases hy : v y = b <;> simp [hx, hy]
  rw [heq]
  exact hC.hadamard he

variable {P : Type} [Fintype P]

/-- Sum of the good (`b=true`) or bad (`b=false`) label Gram matrices. -/
noncomputable def labelGram (C : P → Matrix X X ℝ) (v : P → X → Bool) (b : Bool) :
    Matrix X X ℝ := ∑ p, restrictKernel (C p) (v p) b

/-- Label projections and their orthogonal sum are PSD. -/
theorem labelGram_posSemidef {C : P → Matrix X X ℝ} (hC : ∀ p, (C p).PosSemidef)
    (v : P → X → Bool) (b : Bool) : (labelGram C v b).PosSemidef :=
  Matrix.posSemidef_sum _ (fun p _ => restrictKernel_posSemidef (hC p) (v p) b)

/-- Good and bad diagonal masses exhaust the original state mass. -/
theorem labelGram_diag_add (C : P → Matrix X X ℝ) (v : P → X → Bool) (x : X) :
    labelGram C v true x x + labelGram C v false x x = ∑ p, C p x x := by
  simp only [labelGram, Matrix.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases h : v p x <;> simp [restrictKernel, h]

/-- The numerator correction is exactly the mass of labels whose validity
changes between the two inputs. -/
theorem labelGram_numerator (C : P → Matrix X X ℝ) (v : P → X → Bool) (x y : X) :
    1 - labelGram C v true x y - labelGram C v false x y =
      1 - (∑ p, C p x y) + ∑ p, if v p x = v p y then 0 else C p x y := by
  have heq : (∑ p, C p x y) = labelGram C v true x y + labelGram C v false x y +
      ∑ p, if v p x = v p y then 0 else C p x y := by
    simp only [labelGram, Matrix.sum_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases hx : v p x <;> cases hy : v p y <;> simp [restrictKernel, hx, hy]
  linarith

/-- Filtered query kernels commute with finite orthogonal sums. -/
theorem gramROn_sum (read : X → ι → σ)
    (G : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ) :
    gramROn read (∑ p, G p) = ∑ p, gramROn read (G p) := by
  ext x y
  simp only [gramROn_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : read x i = read y i <;> simp [hi]

/-- Loads commute with finite orthogonal sums. -/
theorem gramCostOn_sum (G : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ)
    (b : Bool) (x : X) : gramCostOn (∑ p, G p) b x = ∑ p, gramCostOn (G p) b x := by
  simp only [gramCostOn, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Add preparation factors and the labelwise validity corrections. -/
noncomputable def correctedGram
    (G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ)
    (C : P → Matrix X X ℝ)
    (V : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ) :=
  G + ∑ p, tensorGram (V p) (C p)

/-- The corrected numerator witnesses are genuine finite PSD witnesses. -/
theorem correctedGram_posSemidef
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    {C : P → Matrix X X ℝ}
    {V : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    (hG : G.PosSemidef) (hC : ∀ p, (C p).PosSemidef) (hV : ∀ p, (V p).PosSemidef) :
    (correctedGram G C V).PosSemidef :=
  hG.add (Matrix.posSemidef_sum _ (fun p _ => tensorGram_posSemidef (hV p) (hC p)))

/-- Preparation plus validity factors give exactly the purifier numerator. -/
theorem correctedGram_factor (read : X → ι → σ)
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    {C : P → Matrix X X ℝ}
    {V : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    (v : P → X → Bool)
    (hprep : ∀ x y, gramROn read G x y = 1 - ∑ p, C p x y)
    (hvalid : ∀ p x y, gramROn read (V p) x y = if v p x = v p y then 0 else 1) :
    ∀ x y, gramROn read (correctedGram G C V) x y =
      1 - labelGram C v true x y - labelGram C v false x y := by
  intro x y
  rw [correctedGram, gramROn_add, Matrix.add_apply, gramROn_sum,
    Matrix.sum_apply, hprep, labelGram_numerator]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [gramROn_tensorGram, Matrix.hadamard_apply, hvalid]
  split_ifs <;> simp

/-- The validity charge is the probability-weighted verification load, not a
worst-case maximum over labels. -/
theorem correctedGram_load
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    {C : P → Matrix X X ℝ}
    {V : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    {T : X → ℝ} {S : P → X → ℝ}
    (hC : ∀ p, (C p).PosSemidef)
    (hprep : ∀ b x, gramCostOn G b x ≤ 2 * T x)
    (hvalid : ∀ p b x, gramCostOn (V p) b x ≤ S p x) :
    ∀ b x, gramCostOn (correctedGram G C V) b x ≤
      2 * T x + ∑ p, C p x x * S p x := by
  intro b x
  rw [correctedGram, gramCostOn_add, gramCostOn_sum]
  apply add_le_add (hprep b x)
  apply Finset.sum_le_sum
  intro p _
  rw [gramCostOn_tensorGram, mul_comm]
  exact mul_le_mul_of_nonneg_left (hvalid p b x) (hC p).diag_nonneg

/-- Exact input-dependent Gram purification, including the probability-weighted
validity cost. The assumptions explicitly supply the preparation factors and
Boolean validity factors; constructing them from a capped expected-query
quantum procedure is a separate theorem not supplied here. -/
theorem purify_labels (read : X → ι → σ)
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    {C : P → Matrix X X ℝ}
    {V : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    (v : P → X → Bool) {T : X → ℝ} {S : P → X → ℝ} {δ : ℝ}
    (hG : G.PosSemidef) (hC : ∀ p, (C p).PosSemidef) (hV : ∀ p, (V p).PosSemidef)
    (hδ : 0 < δ) (hnorm : ∀ x, ∑ p, C p x x = 1)
    (hs : ∀ x, δ ≤ labelGram C v true x x)
    (hprep : ∀ x y, gramROn read G x y = 1 - ∑ p, C p x y)
    (hprepLoad : ∀ b x, gramCostOn G b x ≤ 2 * T x)
    (hvalid : ∀ p x y, gramROn read (V p) x y = if v p x = v p y then 0 else 1)
    (hvalidLoad : ∀ p b x, gramCostOn (V p) b x ≤ S p x) :
    let A := labelGram C v true
    let B := labelGram C v false
    (purifiedKernel A B).PosSemidef ∧ (∀ x, purifiedKernel A B x x = 1) ∧
    ∃ H : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn read H x y = 1 - purifiedKernel A B x y) ∧
      (∀ b x, gramCostOn H b x ≤ (2 * T x + ∑ p, C p x x * S p x) / δ) := by
  dsimp only
  have hn (x : X) : labelGram C v true x x + labelGram C v false x x = 1 :=
    (labelGram_diag_add C v x).trans (hnorm x)
  have hs' (x : X) : δ ≤ 1 - labelGram C v false x x := by linarith [hs x, hn x]
  have hb (x : X) : labelGram C v false x x < 1 := by linarith [hs' x]
  have hstate := purifiedKernel_state (labelGram_posSemidef hC v true)
    (labelGram_posSemidef hC v false) hb hn
  refine ⟨hstate.1, hstate.2, ?_⟩
  exact purify_factorization read (correctedGram_posSemidef hG hC hV)
    (labelGram_posSemidef hC v false) hδ hs'
    (correctedGram_factor read v hprep hvalid)
    (correctedGram_load hC hprepLoad hvalidLoad)


/-- The Gram matrix of one purified first-label component. -/
noncomputable def purifiedLabel (C : P → Matrix X X ℝ) (v : P → X → Bool)
    (p : P) : Matrix X X ℝ :=
  restrictKernel (C p) (v p) true ⊙ geometricKernel (labelGram C v false)

/-- Purification retains each first label in a separate finite Gram space. -/
theorem purifiedLabel_posSemidef {C : P → Matrix X X ℝ}
    (hC : ∀ p, (C p).PosSemidef) (v : P → X → Bool)
    (hbad : ∀ x, labelGram C v false x x < 1) (p : P) :
    (purifiedLabel C v p).PosSemidef := by
  have hB := labelGram_posSemidef hC v false
  exact (restrictKernel_posSemidef (hC p) (v p) true).hadamard
    (geometricKernel_posSemidef hB (entry_abs_lt_one hB hbad))

/-- Orthogonally summing the first-label spaces gives the purified state kernel. -/
theorem sum_purifiedLabel (C : P → Matrix X X ℝ) (v : P → X → Bool) :
    (∑ p, purifiedLabel C v p) =
      purifiedKernel (labelGram C v true) (labelGram C v false) := by
  ext x y
  simp [purifiedLabel, purifiedKernel, labelGram, Matrix.sum_apply,
    Matrix.hadamard_apply, Finset.sum_mul]

/-- The first-label distribution is the original distribution conditioned on
validity. An invalid label has exactly zero probability. -/
theorem purifiedLabel_diag (C : P → Matrix X X ℝ) (v : P → X → Bool)
    (hnorm : ∀ x, ∑ p, C p x x = 1) (p : P) (x : X) :
    purifiedLabel C v p x x =
      if v p x = true then C p x x / labelGram C v true x x else 0 := by
  have hmass := (labelGram_diag_add C v x).trans (hnorm x)
  have hden : 1 - labelGram C v false x x = labelGram C v true x x := by linarith
  simp only [purifiedLabel, Matrix.hadamard_apply, restrictKernel, Matrix.of_apply,
    and_self, geometricKernel, hden]
  split_ifs <;> simp [div_eq_mul_inv]

/-- Invalid first labels have zero overlap with every input, not merely small
probability. -/
theorem purifiedLabel_invalid (C : P → Matrix X X ℝ) (v : P → X → Bool)
    (p : P) (x y : X) (hx : v p x = false) : purifiedLabel C v p x y = 0 := by
  simp [purifiedLabel, restrictKernel, Matrix.hadamard_apply, hx]

/-- Realization of a finite PSD kernel as an actual finite family of vectors. -/
theorem exists_gram_vectors {C : Matrix X X ℝ} (hC : C.PosSemidef) :
    ∃ (d : ℕ) (r : X → Fin d → ℝ), ∀ x y, ∑ j, r x j * r y j = C x y := by
  obtain ⟨d, r, hr⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hC
  refine ⟨d, fun x j => r j x, ?_⟩
  intro x y
  have h := congrFun₂ hr x y
  simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using h.symm

/-- Finite-dimensional unit states with valid first labels and the exact
conditional distribution. This supplies the state, not just its formal Gram
entries; each label is assigned its own orthogonal coordinate block. -/
theorem exists_purified_label_vectors {C : P → Matrix X X ℝ}
    (hC : ∀ p, (C p).PosSemidef) (v : P → X → Bool)
    (hnorm : ∀ x, ∑ p, C p x x = 1)
    (hgood : ∀ x, 0 < labelGram C v true x x) :
    ∃ (d : P → ℕ) (r : (p : P) → X → Fin (d p) → ℝ),
      (∀ x y, ∑ p, ∑ j, r p x j * r p y j =
        purifiedKernel (labelGram C v true) (labelGram C v false) x y) ∧
      (∀ x, ∑ p, ∑ j, r p x j * r p x j = 1) ∧
      (∀ p x, ∑ j, r p x j * r p x j =
        if v p x = true then C p x x / labelGram C v true x x else 0) ∧
      (∀ p x, v p x = false → ∀ j, r p x j = 0) := by
  have hn (x : X) : labelGram C v true x x + labelGram C v false x x = 1 :=
    (labelGram_diag_add C v x).trans (hnorm x)
  have hb (x : X) : labelGram C v false x x < 1 := by linarith [hgood x, hn x]
  choose d r hr using fun p => exists_gram_vectors (purifiedLabel_posSemidef hC v hb p)
  have hs (x y : X) : (∑ p, ∑ j, r p x j * r p y j) =
      purifiedKernel (labelGram C v true) (labelGram C v false) x y := by
    simp only [hr]
    have h := congrFun₂ (sum_purifiedLabel C v) x y
    simpa only [Matrix.sum_apply] using h
  have hstate := purifiedKernel_state (labelGram_posSemidef hC v true)
    (labelGram_posSemidef hC v false) hb hn
  refine ⟨d, r, hs, fun x => (hs x x).trans (hstate.2 x), ?_, ?_⟩
  · intro p x
    rw [hr]
    exact purifiedLabel_diag C v hnorm p x
  · intro p x hx j
    have hz : ∑ j, r p x j * r p x j = 0 := by
      rw [hr, purifiedLabel_invalid C v p x x hx]
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (r p x j))).mp hz j (Finset.mem_univ _)
    exact mul_self_eq_zero.mp he


/-- Every finite PSD query Gram matrix supplies actual two-family vectors,
with the same filtered kernel and the same input-dependent loads. -/
theorem exists_kernel_vectors (read : X → ι → σ)
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ} (hG : G.PosSemidef) :
    ∃ (d : ℕ) (u v : X → ι → Fin d → ℝ),
      (∀ x y, (∑ i, if read x i = read y i then 0 else ∑ j, u x i j * v y i j) =
        gramROn read G x y) ∧
      (∀ x, ∑ i, ∑ j, u x i j * u x i j = gramCostOn G false x) ∧
      (∀ x, ∑ i, ∑ j, v x i j * v x i j = gramCostOn G true x) := by
  obtain ⟨d, r, hr⟩ := exists_gram_vectors hG
  refine ⟨d, (fun x i j => r (x, i, false) j),
    (fun x i j => r (x, i, true) j), ?_, ?_, ?_⟩
  · intro x y
    simp only [hr, gramROn_apply]
  · intro x
    simp only [hr, gramCostOn]
  · intro x
    simp only [hr, gramCostOn]

end MonoidProduct.Infix.Purification
