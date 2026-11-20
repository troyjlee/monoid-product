/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientProductRecovery

/-!
# Reconstruction from the first and the latest crossing

`square-root-products-and-optimization.tex`, proofs of `jt:recover-layer` and
`jt:rectangular-lift`.  A finite monoid `M`, a quotient map `φ : M →* Q` onto a finite monoid with
zero that lifts nonzero values (`NonzeroLift`), and a verified product family for `φ` on the
physical letters (`WordFamily (φ ∘ letter)`) are given.  The target is `f (x₁ ⋯ x_N)` for a
homomorphism `f : M →* O`.

* `OutputFamily O g`: a verified preparation family for a function `g` of words, the analogue of
  `WordFamily` for any output; `PredFamily` is the Boolean case (here: the rank-loss predicate of
  a Jones quotient), and `OutputFamily.toWordFamily` recovers a `WordFamily`.
* `recoverSuffix`: the mirror image of `recoverProduct`; a window's product from its first
  physical letter and the lift of its left-deleted quotient product.
* `reconstruct`: compute the quotient product; a nonzero value lifts.  Otherwise ask the
  predicate; if it holds, return the prescribed value `zero`.  Otherwise find the first prefix
  `[0, b)` and the latest suffix `[a, N)` with zero quotient product by cached bisection
  (`cached`), recover their actual products `A`, `B` (each from an adjacent nonzero quotient
  product and one queried boundary letter), and return `combine A B`.  The two crossing intervals
  may overlap: `combine` is supplied by the caller, and is never assumed to be multiplication.
* `reconstruct_correct`: if `combine` is correct on every zero prefix and zero suffix of a word
  with zero quotient product and false predicate, and `zero` is correct when the predicate holds,
  then the error is at most `(1/8)^(depth+1)`.  `reconstruct_cost`: the expected cost is at most
  `(521 C_F + 3 C_G + 2) (depth + 1) √N` on every input, an average over all branches with the
  erroneous ones included.
* `reconstructFamily`: the result as a verified family for `f` of the product.
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

set_option linter.unusedSectionVars false

variable {S Q M O : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  [Monoid M] [Fintype M] [DecidableEq M] [Monoid O] [Fintype O] [DecidableEq O]

/-- A verified preparation family for a function `g` of words of every length: expected cost
`coefficient · (depth + 1) · √n` and error at most `(1/8)^(depth+1)` on every input.  For
`g n x = wordProd letter x` with values in a monoid with zero it is a `WordFamily`
(`OutputFamily.toWordFamily`). -/
structure OutputFamily (O : Type) [DecidableEq O] (g : (n : ℕ) → (Fin n → S) → O) where
  /-- The cost coefficient. -/
  coefficient : ℝ
  /-- The coefficient is nonnegative. -/
  nonneg : 0 ≤ coefficient
  /-- The preparation at each length and depth. -/
  trial : (n depth : ℕ) → Preparation (Fin n) S O
  /-- The expected-cost bound on every input. -/
  cost : ∀ n depth x, (trial n depth).cost x ≤ coefficient * (depth + 1) * Real.sqrt (n : ℝ)
  /-- The success bound on every input. -/
  correct : ∀ n depth x, 1 - (1 / 8 : ℝ) ^ (depth + 1) ≤ (trial n depth).prob x (g n x)

/-- A verified preparation family for a Boolean property of words. -/
abbrev PredFamily (pred : (n : ℕ) → (Fin n → S) → Bool) := OutputFamily Bool pred

/-- The same family for a pointwise equal function. -/
def OutputFamily.congr {g g' : (n : ℕ) → (Fin n → S) → O} (F : OutputFamily O g)
    (h : ∀ n x, g n x = g' n x) : OutputFamily O g' where
  coefficient := F.coefficient
  nonneg := F.nonneg
  trial := F.trial
  cost := F.cost
  correct n depth x := h n x ▸ F.correct n depth x

/-- A family for the products of words in a finite monoid with zero is a `WordFamily`. -/
def OutputFamily.toWordFamily {letter : S → Q}
    (F : OutputFamily Q fun _ x => wordProd letter x) : WordFamily letter where
  coefficient := F.coefficient
  nonneg := F.nonneg
  trial := F.trial
  cost := F.cost
  correct := F.correct

/-- The constant-false predicate needs no queries. -/
def PredFamily.never : PredFamily (S := S) (fun _ _ => false) where
  coefficient := 0
  nonneg := le_rfl
  trial _ _ := Preparation.pure false
  cost _ _ _ := by
    change (0 : ℝ) ≤ _
    rw [zero_mul, zero_mul]
  correct _ d _ := by
    rw [pure_prob, ite_eq_left rfl]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (d + 1)
    linarith

/-- A homomorphism maps the product of a word to the product of the mapped word. -/
theorem map_wordProd (f : M →* O) (letter : S → M) {n : ℕ} (x : Fin n → S) :
    f (wordProd letter x) = wordProd (f ∘ letter) x :=
  MonoidProduct.map_wordProd f letter x

/-- One link of a bind chain: a good intermediate label, with both errors absorbed into a
prescribed budget. -/
private theorem bind_step {I T U R : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [DecidableEq T] [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R]
    {P : Preparation I T U} {K : U → Preparation I T R} {x : I → T} (u : U) {r : R}
    {ε δ η : ℝ} (hδ : 0 ≤ δ) (hP : 1 - ε ≤ P.prob x u) (hK : 1 - δ ≤ (K u).prob x r)
    (h : ε + δ ≤ η) : 1 - η ≤ (P.bind K).prob x r := by
  have := bind_correct_of_label P K x u r hδ hP hK
  linarith

/-- One link of a cost chain: a uniform continuation cap adds to the first cap. -/
private theorem bind_cost_step {I T U R : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [DecidableEq T] [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R]
    {P : Preparation I T U} {K : U → Preparation I T R} {x : I → T} {c d e : ℝ}
    (hP : P.cost x ≤ c) (hK : ∀ u, (K u).cost x ≤ d) (h : c + d ≤ e) :
    (P.bind K).cost x ≤ e :=
  (bind_cost_le P K x hP hK).trans h

/-- Recover a proposed window's product from its first physical letter and the lift of its
left-deleted quotient product: the mirror image of `recoverProduct`.  Malformed windows return
the identity. -/
noncomputable def recoverSuffix (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ) :
    Preparation (Fin n) S M :=
  if h : a.val < b.val then
    (readLetter letter ⟨a.val, by have := b.isLt; omega⟩).bind fun m =>
      (F.block ⟨a.val + 1, b.val⟩ (by have := b.isLt; change b.val ≤ n; omega) depth).bind
        fun p => Preparation.pure (m * L.lift p)
  else Preparation.pure 1

/-- A nonzero left deletion is the algebraic promise needed to recover the window's product. -/
theorem recoverSuffix_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ)
    (x : Fin n → S) (hab : a.val < b.val)
    (hn : product (φ ∘ letter) x ⟨a.val + 1, b.val⟩ ≠ 0) :
    1 - (1 / 8 : ℝ) ^ (depth + 1) ≤
      (recoverSuffix φ L letter F a b depth).prob x (winProd letter x a.val b.val) := by
  have ha : a.val < n := by have := b.isLt; omega
  have hb : b.val ≤ n := by have := b.isLt; omega
  let i : Fin n := ⟨a.val, ha⟩
  let p := product (φ ∘ letter) x ⟨a.val + 1, b.val⟩
  have hlift : L.lift p = winProd letter x (a.val + 1) b.val := by
    dsimp only [p]
    rw [← map_winProd φ letter x]
    apply L.correct
    rwa [map_winProd φ letter x]
  have hp : letter (x i) * L.lift p = winProd letter x a.val b.val := by
    rw [hlift]
    have h := rangeProd_split (fun j => letter (x j))
      (show a.val ≤ a.val + 1 by omega) (show a.val + 1 ≤ b.val by omega)
    rw [rangeProd_singleton _ ha] at h
    exact h
  rw [recoverSuffix, dite_eq_left hab]
  refine bind_step (letter (x i)) (ε := 0) (δ := (1 / 8 : ℝ) ^ (depth + 1))
    (by positivity) (by rw [readLetter_correct letter i x]; norm_num) ?_ (by norm_num)
  refine bind_step p (ε := (1 / 8 : ℝ) ^ (depth + 1)) (δ := 0) le_rfl
    (F.correct _ hb depth x) ?_ (by norm_num)
  rw [pure_prob, ite_eq_left hp]
  norm_num

/-- The expected recovery cost bound holds on every input and every proposed window. -/
theorem recoverSuffix_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ)
    (x : Fin n → S) :
    (recoverSuffix φ L letter F a b depth).cost x ≤
      F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) + 1 := by
  have hC := F.nonneg
  rw [recoverSuffix]
  split
  next hab =>
    have ha : a.val < n := by have := b.isLt; omega
    have hb : b.val ≤ n := by have := b.isLt; omega
    let i : Fin n := ⟨a.val, ha⟩
    have hp := F.cost ⟨a.val + 1, b.val⟩ hb depth x
    have hs : Real.sqrt ((b.val - (a.val + 1) : ℕ) : ℝ) ≤
        Real.sqrt ((b.val - a.val : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show b.val - (a.val + 1) ≤ b.val - a.val by omega))
    have hcap := hp.trans (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ F.coefficient * (depth + 1) by positivity))
    have hcont (m : M) : ((F.block ⟨a.val + 1, b.val⟩ hb depth).bind fun p =>
        Preparation.pure (m * L.lift p)).cost x ≤
          F.coefficient * (depth + 1) * Real.sqrt ((b.val - a.val : ℕ) : ℝ) := by
      have h := bind_cost_le _ _ x hcap (fun p =>
        (show (Preparation.pure (m * L.lift p) : Preparation (Fin n) S M).cost x ≤ 0
          from le_rfl))
      simpa only [add_zero] using h
    have h := bind_cost_le _ _ x (le_of_eq (readLetter_cost letter i x)) hcont
    linarith
  next hab => change 0 ≤ _; positivity

/-- **Reconstruction from the first and the latest crossing.**  See the module docstring. -/
noncomputable def reconstruct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M) (f : M →* O)
    (F : WordFamily (φ ∘ letter)) {pred : (n : ℕ) → (Fin n → S) → Bool} (G : PredFamily pred)
    (combine : M → M → O) (zero : O) (n depth : ℕ) : Preparation (Fin n) S O :=
  if hn : 0 < n then
    (F.trial n (depth + 2)).bind fun q =>
      if q = 0 then
        (G.trial n (depth + 2)).bind fun lost =>
          if lost then Preparation.pure zero
          else (cached F.toBlocks false depth 0 n hn le_rfl 1).bind fun b =>
            (recoverProduct φ L letter F.toBlocks 0 b (depth + 2)).bind fun A =>
              (cached F.toBlocks true depth 0 n hn le_rfl 1).bind fun a =>
                (recoverSuffix φ L letter F.toBlocks a (Fin.last n) (depth + 2)).bind fun B =>
                  Preparation.pure (combine A B)
      else Preparation.pure (f (L.lift q))
  else Preparation.pure 1

/-- **Correctness of the reconstruction**: error at most `(1/8)^(depth+1)` on every input. -/
theorem reconstruct_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M) (f : M →* O)
    (F : WordFamily (φ ∘ letter)) {pred : (n : ℕ) → (Fin n → S) → Bool} (G : PredFamily pred)
    (combine : M → M → O) (zero : O)
    (hzero : ∀ (n : ℕ) (x : Fin n → S), φ (wordProd letter x) = 0 → pred n x = true →
      f (wordProd letter x) = zero)
    (hcomb : ∀ (n : ℕ) (x : Fin n → S) (b a : ℕ), b ≤ n → a ≤ n →
      φ (wordProd letter x) = 0 → pred n x = false →
      φ (winProd letter x 0 b) = 0 → φ (winProd letter x a n) = 0 →
      combine (winProd letter x 0 b) (winProd letter x a n) = f (wordProd letter x))
    (n depth : ℕ) (x : Fin n → S) :
    1 - (1 / 8 : ℝ) ^ (depth + 1) ≤
      (reconstruct φ L letter f F G combine zero n depth).prob x (f (wordProd letter x)) := by
  set ε := (1 / 8 : ℝ) ^ (depth + 3) with hε
  have heps : 0 ≤ ε := by positivity
  have hbudget : 8 * ε ≤ (1 / 8 : ℝ) ^ (depth + 1) := by
    have he : ε = (1 / 8 : ℝ) ^ (depth + 1) * (1 / 64) := by
      rw [hε, show depth + 3 = (depth + 1) + 2 by ring, pow_add]
      norm_num
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (depth + 1)
    rw [he]
    linarith
  by_cases hn : 0 < n
  · rw [reconstruct, dite_eq_left hn]
    have hF : 1 - ε ≤ (F.trial n (depth + 2)).prob x (φ (wordProd letter x)) := by
      rw [map_wordProd φ letter x]
      exact F.correct n (depth + 2) x
    refine bind_step (φ (wordProd letter x)) (δ := 7 * ε) (by positivity) hF ?_
      (by linarith)
    by_cases hq : φ (wordProd letter x) = 0
    · rw [ite_eq_left hq]
      have hG := G.correct n (depth + 2) x
      cases hpred : pred n x
      · rw [hpred] at hG
        refine bind_step false (δ := 6 * ε) (by positivity) hG ?_ (by linarith)
        rw [ite_eq_right Bool.false_ne_true]
        have hz : product (φ ∘ letter) x ⟨0, n⟩ = 0 := by
          rw [← map_winProd φ letter x, ← wordProd_eq_winProd]
          exact hq
        have h1 : ∀ t, product (φ ∘ letter) x ⟨t, t⟩ ≠ 0 := fun t => by
          rw [product_empty _ _ _ le_rfl]
          exact one_ne_zero
        -- the first zero prefix
        have hex : ∃ t, product (φ ∘ letter) x ⟨0, t⟩ = 0 := ⟨n, hz⟩
        have hfn : Nat.find hex ≤ n := Nat.find_min' hex hz
        let first : Fin (n + 1) := ⟨Nat.find hex, by omega⟩
        have hf : ∀ t, product (φ ∘ letter) x ⟨0, t⟩ = 0 ↔ first.val ≤ t := fun t =>
          ⟨fun h => Nat.find_min' hex h,
            fun h => zero_of_contains le_rfl (Nat.zero_le _) h (Nat.find_spec hex)⟩
        have hf0 : 0 < first.val := by
          by_contra h0
          exact h1 0 ((hf 0).mpr (by omega))
        have hfirst : 1 - 2 * ε ≤ (cached F.toBlocks false depth 0 n hn le_rfl 1).prob x first :=
          cachedCore_prefix_correct F.toBlocks (n - 0) depth 0 n hn le_rfl 1 x 0 le_rfl
            (product_empty _ _ _ le_rfl).symm first hf hf0 hfn (by omega)
        refine bind_step first (δ := 4 * ε) (by positivity) hfirst ?_ (by linarith)
        have hA := recoverProduct_correct φ L letter F.toBlocks 0 first (depth + 2) x hf0
          (by
            rw [Fin.val_zero]
            intro h
            have := (hf _).mp h
            omega)
        rw [Fin.val_zero] at hA
        refine bind_step (winProd letter x 0 first.val) (δ := 3 * ε) (by positivity) hA ?_
          (by linarith)
        -- the latest zero suffix
        let last : Fin (n + 1) :=
          ⟨Nat.findGreatest (fun t => product (φ ∘ letter) x ⟨t, n⟩ = 0) n,
            Nat.lt_succ_of_le (Nat.findGreatest_le n)⟩
        have hlz : product (φ ∘ letter) x ⟨last.val, n⟩ = 0 :=
          Nat.findGreatest_spec (P := fun t => product (φ ∘ letter) x ⟨t, n⟩ = 0)
            (Nat.zero_le n) hz
        have hlle : last.val ≤ n := Nat.findGreatest_le n
        have hl : ∀ t, product (φ ∘ letter) x ⟨t, n⟩ = 0 ↔ t ≤ last.val := fun t => by
          refine ⟨fun h => ?_, fun h => zero_of_contains h hlle le_rfl hlz⟩
          by_cases htn : t ≤ n
          · exact Nat.le_findGreatest htn h
          · exact absurd h (by rw [product_empty _ _ _ (show n ≤ t by omega)]; exact one_ne_zero)
        have hln : last.val < n := by
          by_contra hc
          have he : last.val = n := by omega
          rw [he] at hlz
          exact h1 n hlz
        have hlast : 1 - 2 * ε ≤ (cached F.toBlocks true depth 0 n hn le_rfl 1).prob x last :=
          cachedCore_suffix_correct F.toBlocks (n - 0) depth 0 n hn le_rfl 1 x n le_rfl
            (product_empty _ _ _ le_rfl).symm last hl (Nat.zero_le _) hln (by omega)
        refine bind_step last (δ := ε) heps hlast ?_ (by linarith)
        have hB := recoverSuffix_correct φ L letter F.toBlocks last (Fin.last n) (depth + 2) x
          hln (by
            rw [Fin.val_last]
            intro h
            have := (hl _).mp h
            omega)
        rw [Fin.val_last] at hB
        refine bind_step (winProd letter x last.val n) (δ := 0) le_rfl hB ?_ (by linarith)
        have hc := hcomb n x first.val last.val hfn hln.le hq hpred
          (by rw [map_winProd φ letter x]; exact (hf _).mpr le_rfl)
          (by rw [map_winProd φ letter x]; exact hlz)
        rw [pure_prob, ite_eq_left hc]
        norm_num
      · rw [hpred] at hG
        refine bind_step true (δ := 0) le_rfl hG ?_ (by linarith)
        rw [ite_eq_left rfl, pure_prob, ite_eq_left (hzero n x hq hpred).symm]
        norm_num
    · rw [ite_eq_right hq, pure_prob, ite_eq_left (by rw [L.correct _ hq])]
      linarith
  · rw [reconstruct, dite_eq_right hn, pure_prob, ite_eq_left]
    · linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (depth + 1)]
    · have h1 : wordProd letter x = 1 := by
        rw [wordProd_eq_winProd]
        exact rangeProd_eq_one_of_le _ (by omega)
      rw [h1, map_one]

/-- **Cost of the reconstruction**: the expected cost on every input, an average over all
branches with the erroneous ones included. -/
theorem reconstruct_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M) (f : M →* O)
    (F : WordFamily (φ ∘ letter)) {pred : (n : ℕ) → (Fin n → S) → Bool} (G : PredFamily pred)
    (combine : M → M → O) (zero : O) (n depth : ℕ) (x : Fin n → S) :
    (reconstruct φ L letter f F G combine zero n depth).cost x ≤
      (521 * F.coefficient + 3 * G.coefficient + 2) * (depth + 1) * Real.sqrt (n : ℝ) := by
  have hC := F.nonneg
  have hCG := G.nonneg
  by_cases hn : 0 < n
  · rw [reconstruct, dite_eq_left hn]
    have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hd : (0 : ℝ) ≤ depth := Nat.cast_nonneg _
    have hwin : ∀ w : ℕ, w ≤ n → Real.sqrt (w : ℝ) ≤ Real.sqrt (n : ℝ) := fun w hw =>
      Real.sqrt_le_sqrt (by exact_mod_cast hw)
    have hCs := mul_nonneg hC (Real.sqrt_nonneg (n : ℝ))
    have hCds := mul_nonneg hd hCs
    have hGs := mul_nonneg hCG (Real.sqrt_nonneg (n : ℝ))
    have hGds := mul_nonneg hd hGs
    have hds := mul_nonneg hd (Real.sqrt_nonneg (n : ℝ))
    have hcast : ((depth + 2 : ℕ) : ℝ) + 1 = depth + 3 := by push_cast; ring
    have hFc : (F.trial n (depth + 2)).cost x ≤
        F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) := by
      have h := F.cost n (depth + 2) x
      rwa [hcast] at h
    have hGc : (G.trial n (depth + 2)).cost x ≤
        G.coefficient * (depth + 3) * Real.sqrt (n : ℝ) := by
      have h := G.cost n (depth + 2) x
      rwa [hcast] at h
    have hcached (right : Bool) : (cached F.toBlocks right depth 0 n hn le_rfl 1).cost x ≤
        16 * F.coefficient * (depth + 16) * Real.sqrt (n : ℝ) :=
      cached_cost F.toBlocks right depth 0 n hn le_rfl 1 x
    have hA (b : Fin (n + 1)) :
        (recoverProduct φ L letter F.toBlocks 0 b (depth + 2)).cost x ≤
          F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1 := by
      have h : (recoverProduct φ L letter F.toBlocks 0 b (depth + 2)).cost x ≤
          F.coefficient * (((depth + 2 : ℕ) : ℝ) + 1) *
            Real.sqrt ((b.val - (0 : Fin (n + 1)).val : ℕ) : ℝ) + 1 :=
        recoverProduct_cost φ L letter F.toBlocks 0 b (depth + 2) x
      rw [hcast] at h
      have hw := mul_le_mul_of_nonneg_left
        (hwin (b.val - (0 : Fin (n + 1)).val) (by have := b.isLt; omega))
        (mul_nonneg hC (show (0 : ℝ) ≤ depth + 3 by positivity))
      linarith
    have hB (a : Fin (n + 1)) :
        (recoverSuffix φ L letter F.toBlocks a (Fin.last n) (depth + 2)).cost x ≤
          F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1 := by
      have h : (recoverSuffix φ L letter F.toBlocks a (Fin.last n) (depth + 2)).cost x ≤
          F.coefficient * (((depth + 2 : ℕ) : ℝ) + 1) *
            Real.sqrt (((Fin.last n).val - a.val : ℕ) : ℝ) + 1 :=
        recoverSuffix_cost φ L letter F.toBlocks a (Fin.last n) (depth + 2) x
      rw [hcast] at h
      have hw := mul_le_mul_of_nonneg_left
        (hwin ((Fin.last n).val - a.val) (by rw [Fin.val_last]; omega))
        (mul_nonneg hC (show (0 : ℝ) ≤ depth + 3 by positivity))
      linarith
    refine bind_cost_step hFc (d := G.coefficient * (depth + 3) * Real.sqrt (n : ℝ) +
      (32 * F.coefficient * (depth + 16) * Real.sqrt (n : ℝ) +
        2 * (F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1))) (fun q => ?_)
      (by linarith)
    by_cases hq : q = 0
    · rw [ite_eq_left hq]
      refine bind_cost_step hGc (fun lost => ?_) le_rfl
      cases lost
      · rw [ite_eq_right Bool.false_ne_true]
        refine bind_cost_step (hcached false) (fun b => ?_)
          (d := F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1 +
            (16 * F.coefficient * (depth + 16) * Real.sqrt (n : ℝ) +
              (F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1))) (by linarith)
        refine bind_cost_step (hA b) (fun A => ?_)
          (d := 16 * F.coefficient * (depth + 16) * Real.sqrt (n : ℝ) +
            (F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1)) (by linarith)
        refine bind_cost_step (hcached true) (fun a => ?_)
          (d := F.coefficient * (depth + 3) * Real.sqrt (n : ℝ) + 1) (by linarith)
        refine bind_cost_step (hB a) (d := 0) (fun B => ?_) (by linarith)
        exact le_rfl
      · rw [ite_eq_left rfl]
        change (0 : ℝ) ≤ _
        linarith
    · rw [ite_eq_right hq]
      change (0 : ℝ) ≤ _
      linarith
  · rw [reconstruct, dite_eq_right hn]
    have h0 : (n : ℝ) = 0 := by exact_mod_cast (show n = 0 by omega)
    rw [h0, Real.sqrt_zero, mul_zero]
    exact le_rfl

/-- The reconstruction as a verified family for `f` of the product. -/
noncomputable def reconstructFamily (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (f : M →* O) (F : WordFamily (φ ∘ letter)) {pred : (n : ℕ) → (Fin n → S) → Bool}
    (G : PredFamily pred) (combine : M → M → O) (zero : O)
    (hzero : ∀ (n : ℕ) (x : Fin n → S), φ (wordProd letter x) = 0 → pred n x = true →
      f (wordProd letter x) = zero)
    (hcomb : ∀ (n : ℕ) (x : Fin n → S) (b a : ℕ), b ≤ n → a ≤ n →
      φ (wordProd letter x) = 0 → pred n x = false →
      φ (winProd letter x 0 b) = 0 → φ (winProd letter x a n) = 0 →
      combine (winProd letter x 0 b) (winProd letter x a n) = f (wordProd letter x)) :
    OutputFamily O fun _ x => f (wordProd letter x) where
  coefficient := 521 * F.coefficient + 3 * G.coefficient + 2
  nonneg := by have := F.nonneg; have := G.nonneg; positivity
  trial := reconstruct φ L letter f F G combine zero
  cost := reconstruct_cost φ L letter f F G combine zero
  correct := reconstruct_correct φ L letter f F G combine zero hzero hcomb

/-- The coefficient of the reconstructed family. -/
theorem reconstructFamily_coefficient (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (f : M →* O) (F : WordFamily (φ ∘ letter)) {pred : (n : ℕ) → (Fin n → S) → Bool}
    (G : PredFamily pred) (combine : M → M → O) (zero : O) hzero hcomb :
    (reconstructFamily φ L letter f F G combine zero hzero hcomb).coefficient =
      521 * F.coefficient + 3 * G.coefficient + 2 := rfl

end MonoidProduct.Jones.QuotientSearch
