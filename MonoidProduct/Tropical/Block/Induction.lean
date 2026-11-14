import MonoidProduct.Tropical.Block.ClassStep

set_option linter.style.header false

/-!
# The class induction of the block theorem

`main:block-product` of `square-root-products-and-optimization.tex`, conditional on the diagonal
square-root family: the class step (`classFamily_step`) is iterated over the finitely many
`J`-classes, from larger classes to smaller ones, along the measure `numAbove` of `alg:green`.

* `classConst cfg A m`: the coefficient of the classes with `m` classes above them
  (`alg:finite-recurrence`): `stepConst` of the previous one, starting from the classes with no
  class strictly above them.  It depends only on the configuration and `A`; the recursion is
  over the finitely many classes, not over the word length, so no logarithm of `n` enters.
* `classFamily_all`: every class has its weighted products with coefficient
  `classConst cfg A (numAbove a)`; `classFamily_uniform`: one coefficient for all classes.
* `hasProfile_product_of_diagonalRoot`: on every finite promise, the weighted product of the
  whole word: the diagonal tuple of the word first (its class), then the routine of that class
  on its fiber.  Profile `productConst cfg A · √n`.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open MonoidProduct.Tropical.ExactHistory MonoidProduct.HiddenAtoms.Unitriangular

variable {cfg : BlockConfig}

/-- A class family keeps its bound under a larger coefficient. -/
theorem ClassFamily.mono {b : cfg.Diag} {C C' : ℝ} (h : ClassFamily cfg b C) (hCC : C ≤ C') :
    ClassFamily cfg b C' := by
  intro S _ _ letter X _ n read hx
  classical
  exact (h S letter X n read hx).mono fun _ =>
    mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _)

/-- **The factor of the class step**, depending only on the configuration:
`stepConst cfg A C = stepFactor cfg · (1 + A + C)` (`alg:finite-recurrence`). -/
noncomputable def stepFactor (cfg : BlockConfig) : ℝ :=
  30 * (10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 *
    (1 + (Fintype.card (ObjIdx cfg) : ℝ) * utriConst cfg.k))

theorem stepConst_eq (A C : ℝ) : stepConst cfg A C = stepFactor cfg * (1 + A + C) := by
  unfold stepConst blockCoef stepFactor
  ring

theorem one_le_stepFactor : 1 ≤ stepFactor cfg := by
  unfold stepFactor
  have h1 : (1 : ℝ) ≤ ((cfg.k : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h2 : (1 : ℝ) ≤ 1 + (Fintype.card (ObjIdx cfg) : ℝ) * utriConst cfg.k :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (utriConst_nonneg _))
  have h3 : (1 : ℝ) ≤ ((cfg.k : ℝ) + 1) ^ 2 *
      (1 + (Fintype.card (ObjIdx cfg) : ℝ) * utriConst cfg.k) := by
    nlinarith
  nlinarith

theorem stepConst_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ stepConst cfg A C := by
  rw [stepConst_eq]
  have := (one_le_stepFactor (cfg := cfg))
  positivity

/-- The class step does not decrease the coefficient. -/
theorem le_stepConst {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) : C ≤ stepConst cfg A C := by
  rw [stepConst_eq]
  have := (one_le_stepFactor (cfg := cfg))
  nlinarith

theorem stepConst_mono {A C C' : ℝ} (h : C ≤ C') :
    stepConst cfg A C ≤ stepConst cfg A C' := by
  rw [stepConst_eq, stepConst_eq]
  have := (one_le_stepFactor (cfg := cfg))
  nlinarith

/-- **The coefficients of the class induction** (`alg:finite-recurrence`): the classes with `m`
classes above them have coefficient `classConst cfg A m`. -/
noncomputable def classConst (cfg : BlockConfig) (A : ℝ) : ℕ → ℝ
  | 0 => stepConst cfg A 0
  | m + 1 => stepConst cfg A (classConst cfg A m)

theorem classConst_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : 0 ≤ classConst cfg A m := by
  induction m with
  | zero => exact stepConst_nonneg hA le_rfl
  | succ m ih => exact stepConst_nonneg hA ih

theorem classConst_mono {A : ℝ} (hA : 0 ≤ A) : Monotone (classConst cfg A) :=
  monotone_nat_of_le_succ fun m => le_stepConst hA (classConst_nonneg hA m)

/-- **Every class** (`main:block-product`, the induction): the weighted products of the class of
`a`, with coefficient `classConst cfg A (numAbove a)`. -/
theorem classFamily_all {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A) (a : cfg.Diag) :
    ClassFamily cfg a (classConst cfg A (numAbove a)) := by
  have hA0 := hA.nonneg
  refine jClass_induction (P := fun a => ClassFamily cfg a (classConst cfg A (numAbove a)))
    (fun a ih => ?_) a
  cases h : numAbove a with
  | zero =>
    refine classFamily_step hA le_rfl fun b hb => ?_
    have := numAbove_lt_of_ssubset hb
    omega
  | succ m =>
    refine classFamily_step hA (classConst_nonneg hA0 m) fun b hb => ?_
    have hlt := numAbove_lt_of_ssubset hb
    exact (ih b hb).mono (classConst_mono hA0 (by omega))

/-- One coefficient for every class. -/
theorem classFamily_uniform {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A) (a : cfg.Diag) :
    ClassFamily cfg a (classConst cfg A (Fintype.card cfg.Diag)) :=
  (classFamily_all hA a).mono (classConst_mono hA.nonneg (numAbove_lt_card a).le)

/-- **The coefficient of the block theorem**, conditional on the diagonal family `A`. -/
noncomputable def productConst (cfg : BlockConfig) (A : ℝ) : ℝ :=
  2 * (A + classConst cfg A (Fintype.card cfg.Diag))

theorem productConst_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ productConst cfg A := by
  have := classConst_nonneg (cfg := cfg) hA (Fintype.card cfg.Diag)
  unfold productConst
  positivity

/-- **The weighted product of the whole word**, on every finite promise: the diagonal tuple
first, then the routine of its class on each fiber.  Profile `productConst cfg A · √n`. -/
theorem hasProfile_product_of_diagonalRoot {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A)
    {S X : Type} [Finite S] [DecidableEq S] [Fintype X] (letter : S → BlockLetter cfg) {n : ℕ}
    (read : X → Fin n → S) :
    HasProfile read (fun x => wprod letter read x 0 n)
      (fun _ => productConst cfg A * Real.sqrt n) := by
  classical
  have := Fintype.ofFinite S
  have hs := (hasProfile_dprod hA letter read 0 n).seq (g := fun x => wprod letter read x 0 n)
    (d := fun _ => classConst cfg A (Fintype.card cfg.Diag) * Real.sqrt n) fun d =>
      classFamily_uniform hA d S letter {x // dprod letter read x 0 n = d} n
        (fun z => read z.1) fun z => congrArg twoIdeal z.2
  refine (hs.output (fun x => wprod letter read x 0 n) fun x y h =>
    congrArg Prod.snd h).mono fun _ => le_of_eq ?_
  rw [Nat.sub_zero, productConst]
  ring

end MonoidProduct.BlockTriangular.Hulls
