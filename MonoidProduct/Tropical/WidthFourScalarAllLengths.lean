import MonoidProduct.Tropical.WidthFourScalarOptimizer
import MonoidProduct.Tropical.FiniteScalarValidation
import MonoidProduct.Tropical.PaidThresholdPadding

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Unconditional exact scalar optimization at every length
The actual capped native preparation is purified by exact scalar validators.
Identity padding is then removed from the dual vectors before extraction on
original oracle positions. Exact factors do not mean zero-error execution.
-/
namespace MonoidProduct.Tropical.WidthFourScalar
open QuantumQueryComplexity ExactHistory LocalQuery.PaidThresholdPadding
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators
variable {S X : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}

/-- Actual native preparation and threshold validation give this universal
power-length scalar coefficient after purification and the output mask. -/
noncomputable def powerDualConstant : ℝ :=
  3 * (2 * (48 * scalarOptimizerCoefficient + 2) +
    4 * LocalQuery.PaidThresholdAllLengths.dualConstant)

/-- The constructed power-length scalar coefficient is nonnegative. -/
theorem powerDualConstant_nonneg : 0 ≤ powerDualConstant := by
  unfold powerDualConstant
  have h := scalarOptimizerCoefficient_nonneg
  have h' := LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg
  positivity

open Classical in
/-- Purifying the actual capped 256-way preparation constructs exact scalar
factors. No preparation, decision, optimizer or validation premise remains. -/
theorem power_hasDual (hL : ∀ s, IsPure (letter s)) (D : ℕ) :
    HasDual (fun x : Fin (256 ^ D) → S => linProd letter (256 ^ D) x 0 3)
      (powerDualConstant * Real.sqrt (256 ^ D : ℕ)) := by
  classical
  obtain ⟨A, hcost, hsuccess, hcap⟩ := power_preparation hL D
  let decode : Option (ScalarEntry letter hL) → Trop := fun p => p.elim ⊥ Subtype.val
  have hmass (x : Fin (256 ^ D) → S) : (2 / 3 : ℝ) ≤
      ∑ p, if linProd letter (256 ^ D) x 0 3 = decode p then A.prob x p else 0 := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun p => if linProd letter (256 ^ D) x 0 3 = decode p then A.prob x p else 0)
      (fun p _ => by
        split_ifs
        · exact A.prob_nonneg x p
        · exact le_rfl)
      (Finset.mem_univ (some (encodeTop hL id x)))
    have hg : linProd letter (256 ^ D) x 0 3 = decode (some (encodeTop hL id x)) := rfl
    rw [ite_eq_left hg] at hs
    linarith [hs, hsuccess x]
  have hd := FiniteScalarValidation.widthFour_of_preparation hL A decode
    ((48 * scalarOptimizerCoefficient + 2) * Real.sqrt (256 ^ D : ℕ))
    (fun x => (hcost x).trans hcap) hmass
  convert hd using 1
  unfold powerDualConstant
  ring

/-- A power of 256 encloses any nonempty input within a universal factor 256. -/
theorem power_envelope {n : ℕ} (hn : 0 < n) :
    n ≤ 256 ^ (Nat.log 256 n + 1) ∧ 256 ^ (Nat.log 256 n + 1) ≤ 256 * n := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by norm_num) n).le
  · rw [pow_succ]
    have h := Nat.pow_log_le_self 256 (by omega : n ≠ 0)
    omega

/-- The resulting square-root overhead is at most sixteen. -/
theorem sqrt_power_envelope {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((256 ^ (Nat.log 256 n + 1) : ℕ) : ℝ) ≤ 16 * Real.sqrt n := by
  have h : ((256 ^ (Nat.log 256 n + 1) : ℕ) : ℝ) ≤ 256 * (n : ℝ) := by
    exact_mod_cast (power_envelope hn).2
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have ht := Real.sq_sqrt (Nat.cast_nonneg (256 ^ (Nat.log 256 n + 1)) :
    (0 : ℝ) ≤ ((256 ^ (Nat.log 256 n + 1) : ℕ) : ℝ))
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have ht0 := Real.sqrt_nonneg (((256 ^ (Nat.log 256 n + 1) : ℕ) : ℝ))
  nlinarith

/-- The universal all-length exact scalar coefficient, including padding. -/
noncomputable def scalarDualConstant : ℝ := 16 * powerDualConstant

/-- The all-length scalar coefficient is nonnegative. -/
theorem scalarDualConstant_nonneg : 0 ≤ scalarDualConstant :=
  mul_nonneg (by norm_num) powerDualConstant_nonneg

open Classical in
/-- The exact top value of every pure four-state product has unconditional
square-root dual factors. All padded positions are removed by restriction;
empty products are handled directly with zero vectors. -/
theorem scalar_hasDual (hL : ∀ s, IsPure (letter s)) (n : ℕ) :
    HasDual (fun x : Fin n → S => linProd letter n x 0 3)
      (scalarDualConstant * Real.sqrt n) := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero, Real.sqrt_zero, mul_zero] using
      (hasDual_const (f := fun x : Fin 0 → S => linProd letter 0 x 0 3)
        (fun _ _ => rfl))
  · have hn : 0 < n := Nat.pos_of_ne_zero hn
    let D := Nat.log 256 n + 1
    have hlen : n ≤ 256 ^ D := (power_envelope hn).1
    let e : Fin n → Fin (256 ^ D) := Fin.castLE hlen
    have hi : Function.Injective e := Fin.castLE_injective hlen
    have hin (x y : Fin n → S) (i : Fin n) :
        padWord (256 ^ D) x (e i) = padWord (256 ^ D) y (e i) ↔ x i = y i := by
      simp [padWord, e, i.isLt]
    have hout (x y : Fin n → S) (j : Fin (256 ^ D)) (hj : ∀ i, e i ≠ j) :
        padWord (256 ^ D) x j = padWord (256 ^ D) y j := by
      have hnj : ¬ j.val < n := by
        intro hnj
        exact hj ⟨j.val, hnj⟩ (Fin.ext rfl)
      simp [padWord, hnj]
    have hd := (power_hasDual (pure_optLetter hL) D).restrict hi hin hout
    have hd' : HasDual (fun x : Fin n → S => linProd letter n x 0 3)
        (powerDualConstant * Real.sqrt (256 ^ D : ℕ)) := hd.ofKer (fun x y => by
      rw [linProd_padWord letter hlen, linProd_padWord letter hlen])
    apply hd'.mono
    have hs := mul_le_mul_of_nonneg_left (sqrt_power_envelope hn) powerDualConstant_nonneg
    unfold scalarDualConstant
    dsimp [D] at *
    nlinarith

variable [Fintype X] [DecidableEq X] {n : ℕ}

/-- Exact scalar factors on any finite original input promise and read map. -/
theorem scalar_profile (hL : ∀ s, IsPure (letter s)) (read : X → Fin n → S) :
    HasProfile read (fun x => linProd letter n (read x) 0 3)
      (fun _ => scalarDualConstant * Real.sqrt n) :=
  HasProfile.of_hasDualOn ((scalar_hasDual hL n).hasDualOn.comap read)

/-- An unconditional homogeneous bounded-error query bound for the exact scalar
value, independent of alphabet cardinality and numerical precision. -/
theorem scalar_qQueryOn_upper (hL : ∀ s, IsPure (letter s)) (read : X → Fin n → S) :
    (qQueryOn read (fun x => linProd letter n (read x) 0 3) (1 / 3) : ℝ) ≤
      (16384 * scalarDualConstant) * Real.sqrt n := by
  have h := qQueryOn_third_le_of_hasDualOn_hom
    ((scalar_profile hL read).hasDualOn (fun _ => le_rfl))
    (mul_nonneg scalarDualConstant_nonneg (Real.sqrt_nonneg _))
  simpa only [mul_assoc] using h

end MonoidProduct.Tropical.WidthFourScalar
