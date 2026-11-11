import MonoidProduct.Tropical.PaidRootComposition
import Mathlib.Data.Nat.Log

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Identity padding transfers width-four threshold bounds to arbitrary lengths.
The dyadic bound is an explicit hypothesis; padding introduces no query positions
in the resulting original-word dual solution. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding
open QuantumQueryComplexity ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S]

/-- The actual strict top-entry threshold, for any length including zero. -/
noncomputable def threshold (letter : S → TMat 4) (τ : ℝ) {n : ℕ}
    (x : Fin n → S) : Bool := by
  classical
  exact decide ((τ : Trop) < linProd letter n x 0 3)

/-- Original letters occupy the initial positions; all artificial positions
return the public identity symbol without inspecting the input. -/
def padWord {n : ℕ} (N : ℕ) (x : Fin n → S) (i : Fin N) : Option S :=
  if h : i.val < n then some (x ⟨i.val, h⟩) else none

/-- Identity padding preserves pure letters, hence remains in width four. -/
theorem pure_optLetter {k : ℕ} {letter : S → TMat k}
    (hL : ∀ s, IsPure (letter s)) : ∀ s, IsPure (optLetter letter s)
  | some s => hL s
  | none => ⟨isUtri_tone, fun s t h => by
      simp only [optLetter, tone]
      exact ite_eq_right (by intro he; subst t; omega)⟩

/-- The padded matrix is exactly the original ordered product, not merely an
upper bound or a threshold-equivalent substitute. -/
theorem linProd_padWord {k n N : ℕ} (letter : S → TMat k)
    (h : n ≤ N) (x : Fin n → S) :
    linProd (optLetter letter) N (padWord N x) = linProd letter n x := by
  induction N, h using Nat.le_induction with
  | base =>
    have he : padWord n x = some ∘ x := by
      funext i
      simp [padWord, i.isLt]
    rw [he, ← DyadicNode.PaidRootThreshold.linProd_comp]
    rfl
  | succ N h ih =>
    rw [linProd_succ]
    have he : (fun i : Fin N => padWord (N + 1) x i.castSucc) = padWord N x := rfl
    rw [he, ih]
    simp [padWord, show ¬ N < n by omega, optLetter]

/-- The dyadic target on an identity-padded input is the original global
threshold, with no omitted suffix. -/
theorem threshold_padWord {n L : ℕ} (letter : S → TMat 4) (τ : ℝ)
    (h : n ≤ 2 ^ L) (x : Fin n → S) :
    PaidRootComposition.threshold (optLetter letter) τ (padWord (2 ^ L) x) =
      threshold letter τ x := by
  simp only [PaidRootComposition.threshold, threshold, linProd_padWord letter h]

/-- Freeze the artificial oracle positions and retain only the original
positions. The restriction theorem charges neither an alphabet factor nor
queries to the known identities. -/
theorem hasDual_of_padded {n L : ℕ} (letter : S → TMat 4) (τ : ℝ)
    (h : n ≤ 2 ^ L) {C : ℝ}
    (hd : HasDual (PaidRootComposition.threshold (optLetter letter) τ
      (L := L)) C) : HasDual (threshold letter τ (n := n)) C := by
  let e : Fin n → Fin (2 ^ L) := Fin.castLE h
  have hi : Function.Injective e := Fin.castLE_injective h
  have hin (x y : Fin n → S) (i : Fin n) :
      padWord (2 ^ L) x (e i) = padWord (2 ^ L) y (e i) ↔ x i = y i := by
    simp [padWord, e, i.isLt]
  have hout (x y : Fin n → S) (j : Fin (2 ^ L))
      (hj : ∀ i, e i ≠ j) : padWord (2 ^ L) x j = padWord (2 ^ L) y j := by
    have hn : ¬ j.val < n := by
      intro hn
      exact hj ⟨j.val, hn⟩ (Fin.ext rfl)
    simp [padWord, hn]
  have hr := hd.restrict hi hin hout
  exact hr.ofKer (fun x y => by rw [threshold_padWord letter τ h,
    threshold_padWord letter τ h])

/-- The empty product's off-diagonal top entry is bottom, so every real strict
threshold is false and needs no queries. -/
theorem threshold_zero (letter : S → TMat 4) (τ : ℝ) (x : Fin 0 → S) :
    threshold letter τ x = false := by
  simp [threshold, linProd, tone]

/-- Empty words have a zero-cost dual rather than paying for a padded singleton. -/
theorem hasDual_zero (letter : S → TMat 4) (τ : ℝ) :
    HasDual (threshold letter τ (n := 0)) 0 :=
  hasDual_const (fun x y => (threshold_zero letter τ x).trans
    (threshold_zero letter τ y).symm)

/-- A dyadic length enclosing any nonempty word is at most twice its length. -/
theorem dyadic_envelope {n : ℕ} (hn : 0 < n) :
    n ≤ 2 ^ (Nat.log 2 n + 1) ∧ 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by norm_num) n).le
  · rw [pow_succ]
    have hh := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    omega

/-- Padding enlarges square-root cost by at most the universal factor two. -/
theorem sqrt_dyadic_envelope {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
  have hh : ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (dyadic_envelope hn).2
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have ht := Real.sq_sqrt (Nat.cast_nonneg (2 ^ (Nat.log 2 n + 1)) :
    (0 : ℝ) ≤ ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ))
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have htn := Real.sqrt_nonneg (((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ))
  nlinarith

/-- Any pure-width-four dyadic bound on the identity-extended alphabet yields
the same original threshold for every length, with universal factor two.
The dyadic theorem remains explicit, so this states no unproved recursion. -/
theorem hasDual_all_lengths (letter : S → TMat 4) (τ : ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (dyadic : ∀ L, HasDual (PaidRootComposition.threshold (optLetter letter) τ
      (L := L)) (C * Real.sqrt ((2 ^ L : ℕ) : ℝ))) (n : ℕ) :
    HasDual (threshold letter τ (n := n)) (2 * C * Real.sqrt n) := by
  by_cases hn : n = 0
  · subst n
    simpa using hasDual_zero letter τ
  · have hn : 0 < n := Nat.pos_of_ne_zero hn
    exact (hasDual_of_padded letter τ (dyadic_envelope hn).1
      (dyadic (Nat.log 2 n + 1))).mono (by
        have hh := mul_le_mul_of_nonneg_left (sqrt_dyadic_envelope hn) hC
        nlinarith)

/-- The arbitrary-length bound can be restricted to any original input promise
without changing its oracle or its uniform pointwise profile. -/
theorem profile_all_lengths [Fintype X] [DecidableEq X]
    (letter : S → TMat 4) (τ : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (dyadic : ∀ L, HasDual (PaidRootComposition.threshold (optLetter letter) τ
      (L := L)) (C * Real.sqrt ((2 ^ L : ℕ) : ℝ)))
    {n : ℕ} (read : X → Fin n → S) :
    HasProfile read (fun x => threshold letter τ (read x))
      (fun _ => 2 * C * Real.sqrt n) := by
  exact HasProfile.of_hasDualOn
    ((hasDual_all_lengths letter τ C hC dyadic n).hasDualOn.comap read)

end MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding
