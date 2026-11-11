/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientValidity
import QuantumQueryComplexity.Quantum.ReadAll

/-!
# Actual-product recovery and total labeled-hull verification

The nonzero right-deleted quotient product lifts uniquely to the original
monoid. One exact physical letter read then recovers the whole minimal-hull
product. The quotient homomorphism and its nonzero lift are explicit algebraic
inputs; no concrete Jones quotient oracle is asserted.
-/

namespace MonoidProduct.Jones.QuotientSearch
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
attribute [local instance] Classical.propDecidable

variable {S Q M : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  [Monoid M] [Fintype M] [DecidableEq M]

/-- A total section of a quotient map on its nonzero image. Its arbitrary
value at zero permits continuations after every erroneous oracle answer. -/
structure NonzeroLift (φ : M →* Q) where
  lift : Q → M
  correct : ∀ m, φ m ≠ 0 → lift (φ m) = m

/-- Homomorphisms preserve every physical interval product, including empty
and reversed windows. -/
theorem map_winProd (φ : M →* Q) (letter : S → M) {n : ℕ}
    (x : Fin n → S) (a b : ℕ) :
    φ (winProd letter x a b) = product (φ ∘ letter) x ⟨a, b⟩ := by
  unfold product winProd rangeProd
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact map_padAt φ (fun i => letter (x i)) (a + k)

/-- Read one original physical symbol and interpret it in the original monoid.
The operation is an actual one-query algorithm pulled back to its address. -/
noncomputable def readLetter (letter : S → M) {n : ℕ} (i : Fin n) :
    Preparation (Fin n) S M :=
  (Preparation.ofQAlg (readAllAlg (ι := Fin 1) (σ := S)
    (fun r => (r 0).elim 1 letter)) 1).pullback (fun _ => i)

/-- The physical letter read is exact on every input. -/
theorem readLetter_correct (letter : S → M) {n : ℕ} (i : Fin n) (x : Fin n → S) :
    (readLetter letter i).prob x (letter (x i)) = 1 := by
  rw [readLetter, pullback_prob, ofQAlg_prob]
  have h := readAllAlg_prob (ι := Fin 1) (σ := S)
    (fun r => (r 0).elim 1 letter) (fun _ => x i)
  simpa only [Fintype.card_fin, Option.elim, Function.comp_def] using h

/-- One physical query is charged to the exact endpoint read. -/
theorem readLetter_cost (letter : S → M) {n : ℕ} (i : Fin n) (x : Fin n → S) :
    (readLetter letter i).cost x = 1 := by
  simp [readLetter, Preparation.pullback, Preparation.ofQAlg]

/-- Recover a proposed interval's product from its right-deleted quotient
product and final physical letter. Malformed intervals return identity. -/
noncomputable def recoverProduct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ) :
    Preparation (Fin n) S M :=
  if h : a.val < b.val then
    let i : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
    (F.block ⟨a.val, b.val - 1⟩
      (by have := b.isLt; change b.val - 1 ≤ n; omega) depth).bind fun p =>
      (readLetter letter i).bind fun m => Preparation.pure (L.lift p * m)
  else Preparation.pure 1

/-- A nonzero right deletion is exactly the algebraic promise needed to
recover the actual product; this holds for every genuine minimal interval. -/
theorem recoverProduct_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ)
    (x : Fin n → S) (hab : a.val < b.val)
    (hn : product (φ ∘ letter) x ⟨a.val, b.val - 1⟩ ≠ 0) :
    1 - (1 / 8 : ℝ)^(depth + 1) ≤
      (recoverProduct φ L letter F a b depth).prob x (winProd letter x a.val b.val) := by
  have hb : b.val - 1 < n := by have := b.isLt; omega
  let i : Fin n := ⟨b.val - 1, hb⟩
  let p := product (φ ∘ letter) x ⟨a.val, b.val - 1⟩
  have hlift : L.lift p = winProd letter x a.val (b.val - 1) := by
    dsimp only [p]
    rw [← map_winProd φ letter x]
    apply L.correct
    rwa [map_winProd φ letter x]
  have hp : L.lift p * letter (x i) = winProd letter x a.val b.val := by
    rw [hlift]
    have he : b.val - 1 + 1 = b.val := by omega
    have h := rangeProd_succ_right (fun j => letter (x j))
      (show a.val ≤ b.val - 1 from by omega)
    rw [he, padAt_of_lt _ hb] at h
    exact h.symm
  rw [recoverProduct, dite_eq_left hab]
  let cont := fun q : Q =>
    (readLetter letter i).bind fun m => Preparation.pure (L.lift q * m)
  have hread := readLetter_correct letter i x
  have hcont : 1 - (0 : ℝ) ≤ (cont p).prob x (winProd letter x a.val b.val) := by
    have h := bind_correct_of_label (readLetter letter i)
      (fun m => Preparation.pure (L.lift p * m)) x (letter (x i))
      (winProd letter x a.val b.val) (ε := 0) (δ := 0) (by norm_num)
      (by simpa using le_of_eq hread.symm) (by simp [pure_prob, hp])
    simpa only [sub_zero] using h
  have h := bind_correct_of_label
    (F.block ⟨a.val, b.val - 1⟩ (show b.val - 1 ≤ n from hb.le) depth)
    cont x p (winProd letter x a.val b.val) (by norm_num) (F.correct _ _ _ x) hcont
  simpa only [sub_zero] using h

/-- The expected actual-product recovery cost bound holds on every input, even
if the proposed interval is not minimal or a quotient answer is incorrect. -/
theorem recoverProduct_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ)
    (x : Fin n → S) :
    (recoverProduct φ L letter F a b depth).cost x ≤
      F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) + 1 := by
  have hC := F.nonneg
  rw [recoverProduct]
  split
  next hab =>
    have hb : b.val - 1 < n := by have := b.isLt; omega
    let i : Fin n := ⟨b.val - 1, hb⟩
    have hcont (p : Q) : ((readLetter letter i).bind fun m =>
        Preparation.pure (L.lift p * m)).cost x ≤ 1 := by
      have h := bind_cost_le _ _ x (le_of_eq (readLetter_cost letter i x))
        (fun m => (show (Preparation.pure (L.lift p * m) : Preparation (Fin n) S M).cost x ≤ 0
          from le_rfl))
      simpa only [add_zero] using h
    have hp := F.cost ⟨a.val, b.val - 1⟩ hb.le depth x
    have hs : Real.sqrt ((b.val - 1 - a.val : ℕ) : ℝ) ≤
        Real.sqrt ((b.val - a.val : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show b.val - 1 - a.val ≤ b.val - a.val by omega))
    have hcap := hp.trans (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ F.coefficient * (depth + 1) by positivity))
    exact bind_cost_le _ _ x hcap hcont
  next hab => change 0 ≤ _; positivity

/-- Total specification of a minimal hull together with its actual monoid value. -/
noncomputable def productLabelValid (φ : M →* Q) (letter : S → M) {n : ℕ}
    (a b : Fin (n + 1)) (v : M) (x : Fin n → S) : Bool :=
  decide (Minimal (φ ∘ letter) x a.val b.val ∧ winProd letter x a.val b.val = v)

/-- After a reported minimality success, recover and compare the actual value.
An erroneous acceptance still has the same unconditional recovery cost cap. -/
noncomputable def checkProductLabel (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (v : M) (depth : ℕ) :
    Preparation (Fin n) S Bool :=
  (checkMinimal F a b depth).bind fun valid =>
    if valid then (recoverProduct φ L letter F a b depth).bind fun m =>
      Preparation.pure (decide (m = v))
    else Preparation.pure false

/-- Actual-product label verification is correct on every input and every
proposed label, with no minimality or label-validity premise. -/
theorem checkProductLabel_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (v : M) (depth : ℕ)
    (x : Fin n → S) :
    1 - 4 * (1 / 8 : ℝ)^(depth + 1) ≤
      (checkProductLabel φ L letter F a b v depth).prob x
        (productLabelValid φ letter a b v x) := by
  have heps : 0 ≤ (1 / 8 : ℝ)^(depth + 1) := by positivity
  let cont := fun valid : Bool =>
    if valid then (recoverProduct φ L letter F a b depth).bind fun m =>
      Preparation.pure (decide (m = v))
    else Preparation.pure false
  by_cases hm : Minimal (φ ∘ letter) x a.val b.val
  · have hv : minimalValid (letter := φ ∘ letter) a b x = true := by
      simp [minimalValid, hm]
    have hout : productLabelValid φ letter a b v x =
        decide (winProd letter x a.val b.val = v) := by simp [productLabelValid, hm]
    have hr := recoverProduct_correct φ L letter F a b depth x hm.lt hm.deleteRight
    have hc := bind_correct_of_label (recoverProduct φ L letter F a b depth)
      (fun m => Preparation.pure (decide (m = v))) x (winProd letter x a.val b.val)
      (decide (winProd letter x a.val b.val = v)) (δ := 0) (by norm_num) hr
      (by simp [pure_prob])
    have hc' : 1 - (1 / 8 : ℝ)^(depth + 1) ≤
        (cont true).prob x (productLabelValid φ letter a b v x) := by
      simp only [cont, ite_true, hout]
      simpa only [sub_zero] using hc
    have hmin := checkMinimal_correct F a b depth x
    rw [hv] at hmin
    have h := bind_correct_of_label (checkMinimal F a b depth) cont x true
      (productLabelValid φ letter a b v x) heps hmin hc'
    change 1 - 4 * (1 / 8 : ℝ)^(depth + 1) ≤
      ((checkMinimal F a b depth).bind cont).prob x _
    linarith
  · have hv : minimalValid (letter := φ ∘ letter) a b x = false := by
      simp [minimalValid, hm]
    have hout : productLabelValid φ letter a b v x = false := by
      simp [productLabelValid, hm]
    have hc : 1 - (0 : ℝ) ≤ (cont false).prob x (productLabelValid φ letter a b v x) := by
      simp [cont, hout, pure_prob]
    have hmin := checkMinimal_correct F a b depth x
    rw [hv] at hmin
    have h := bind_correct_of_label (checkMinimal F a b depth) cont x false
      (productLabelValid φ letter a b v x) (by norm_num) hmin hc
    change 1 - 4 * (1 / 8 : ℝ)^(depth + 1) ≤
      ((checkMinimal F a b depth).bind cont).prob x _
    linarith

/-- Uniform expected physical cost of total labeled-hull verification. -/
theorem checkProductLabel_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (v : M) (depth : ℕ)
    (x : Fin n → S) :
    (checkProductLabel φ L letter F a b v depth).cost x ≤
      4 * F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) + 1 := by
  have hC := F.nonneg
  have hr := recoverProduct_cost φ L letter F a b depth x
  have hc (valid : Bool) :
      (if valid then (recoverProduct φ L letter F a b depth).bind fun m =>
          Preparation.pure (decide (m = v))
        else Preparation.pure false).cost x ≤
      F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) + 1 := by
    cases valid
    · change 0 ≤ _; positivity
    · have h := bind_cost_le _ _ x hr (fun m =>
        (show (Preparation.pure (decide (m = v)) : Preparation (Fin n) S Bool).cost x ≤ 0
          from le_rfl))
      simpa only [add_zero, ite_true] using h
  have h := bind_cost_le _ _ x (checkMinimal_cost F a b depth x) hc
  apply h.trans
  ring_nf
  exact le_rfl

/-- The additive endpoint read is absorbed by the literal root span. Empty or
reversed candidates take zero queries, so the bound also holds at span zero. -/
theorem checkProductLabel_cost_root (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (v : M) (depth : ℕ)
    (x : Fin n → S) :
    (checkProductLabel φ L letter F a b v depth).cost x ≤
      (4 * F.coefficient * (depth + 1) + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) := by
  have hC := F.nonneg
  by_cases hab : a.val < b.val
  · have hs : 1 ≤ Real.sqrt ((b.val - a.val : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ b.val - a.val by omega))
    have h := checkProductLabel_cost φ L letter F a b v depth x
    nlinarith
  · have hz : (checkProductLabel φ L letter F a b v depth).cost x = 0 := by
      rw [checkProductLabel, checkMinimal, dite_eq_right hab, bind_cost]
      simp only [pure_prob]
      simp [Preparation.pure]
    rw [hz]
    positivity

end MonoidProduct.Jones.QuotientSearch
