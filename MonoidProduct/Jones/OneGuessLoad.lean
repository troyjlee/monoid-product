/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.OneGuessScale

/-!
# The load of the one-allowance source sampler

`square-root-products-and-optimization.tex`, proof of `js:one-guess`, the load
`js:one-guess-load`: on every input, the query load plus all non-EMPTY validity loads of the
one-allowance sampler are at most `C_t A_W (1 + log(B + 2))^c h(s)`, with
`A_W = B^β (κ (κ + W))^{1/4}` and `h(s) = (1 + log (s + 2))^d / (s + 1)^γ`.

* `isolation_charge`: fresh isolation after a stop at `2^i` charges at most
  `K A_W (2^i)^{-α} (1 + log(B 2^i + 2))^c` (`js:isolated-finder`).  The finder on the thinned
  sub-host (block size `B' = 128 · 2^i · B`, allowance `W' = C_F (κ + W) / (128 · 2^i)`) costs
  `A B'^{θ/2} (ℓ W')^{1/4} (1 + log(B' + 2))^c` with `ℓ = hi + 1 - lo ≤ 4 B κ`
  (`CompositeThinning.length_lt_pieceBase`), which is `O(A_W (2^i)^{-α})` by
  `SamplerBudget.isolated_cap_le`.  The successor and bridge searches and the validity loads of
  the emitted labels cost `O(C √(min (W' + 1, ℓ)))`, and `√(min (W' + 1, ℓ)) ≤ (2 W' ℓ)^{1/4}`
  once the finder runs (`W' ≥ 1`), again `O(A_W (2^i)^{-α})`.
* `oneGuess_load`: count-scale estimation (`OneGuessScale.scale_cost_le`) plus the stopping
  probabilities (`OneGuessScale.scale_stop_le`) times the isolation charges: premature stops by
  `SamplerBudget.premature_sum_le`, late stops by the geometric tail; EMPTY and FAIL carry no
  non-EMPTY load.
* `oneGuess_empty_le`: EMPTY is output only after a stop at block size one, so on an input with
  `s ≥ 1` it has probability at most `1 / (B (s + 1))`.
* `oneGuess_empty_charge`: hence the weighted false-EMPTY validity load of one allowance, with the
  level-`t` dual of the host, is at most `C A_W (1 + log(B + 2))^c / (s + 1)^γ` when `s ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget ScaleEstimation SourceIsolation
open DenseHost EligibleFinding RecordRecovery Lifting Transfer SamplerPurification
open scoped BigOperators

variable {k t : ℕ}

/-! ### The labels -/

section Labels

variable {S Q : Type} [Fintype S] [DecidableEq S] [MonoidWithZero Q] [Fintype Q] [DecidableEq Q]
  [Nontrivial Q]

/-- The first-window search returns only right boundaries inside the window. -/
private theorem og_findFirst_prob_eq_zero {letter : S → Q}
    (F : QuotientSearch.BlockFamily letter) {n : ℕ} (J : QuotientSearch.Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) (a b : Fin (n + 1))
    (hb : ¬ (J.lo < b.val ∧ b.val ≤ J.hi)) :
    (QuotientSearch.findFirst F J hhi depth).prob x (some (a, b)) = 0 := by
  unfold QuotientSearch.findFirst
  split_ifs with hJ
  · rw [Preparation.bind_prob]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp
    · rw [Preparation.bind_prob]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ => ?_)
      unfold QuotientSearch.finishFirst
      split_ifs with hg
      · rw [Preparation.bind_prob]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a' _ => ?_)
        rw [Preparation.pure_prob, ite_eq_right ?_, mul_zero]
        intro h
        apply hb
        have : b' = b := (Prod.mk.inj (Option.some.inj h)).2
        subst this
        exact hg
      · rw [Preparation.pure_prob, ite_eq_right (by simp), mul_zero]
    · rw [Preparation.pure_prob, ite_eq_right (by simp), mul_zero]
  · rw [Preparation.pure_prob, ite_eq_right (by simp)]

end Labels

/-- The successor search returns only successors inside the capped window. -/
private theorem og_succSearch_support (L : Ladder k (t + 1)) {N : ℕ} (hi a m : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (f : Fin N × Fin N)
    (hf : (succSearch L hi a m).prob w (some f) ≠ 0) :
    a < f.2.val ∧ f.2.val ≤ hi ∧ f.2.val ≤ a + m := by
  have := levelFact (k := k) (t := t) (by have := L.levelOK; omega)
  by_contra hc
  apply hf
  unfold succSearch
  split_ifs with hN
  · rw [Preparation.relabel_prob]
    refine Finset.sum_eq_zero fun o _ => ?_
    rcases o with _ | p
    · simp
    · split_ifs with hp
      · rw [Option.bind_some] at hp
        unfold hullPair at hp
        split_ifs at hp with hh
        have hfe := (Option.some.inj hp).symm
        subst hfe
        refine og_findFirst_prob_eq_zero _ _ _ _ w p.1 p.2 ?_
        dsimp only
        intro hb
        apply hc
        dsimp only
        omega
      · rfl
  · rw [Preparation.pure_prob, ite_eq_right (by simp)]

/-- The cost of the successor search. -/
private theorem og_succSearch_cost (L : Ladder k (t + 1)) {N : ℕ} (hi a m : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (succSearch L hi a m).cost w ≤
      561 * L.coefficient * Real.sqrt ((min (hi + 1) (a + m + 1) - (a + 1) : ℕ) : ℝ) := by
  have := levelFact (k := k) (t := t) (by have := L.levelOK; omega)
  have hC := L.coefficient_nonneg
  unfold succSearch
  split_ifs with hN
  · refine (QuotientSearch.findFirst_cost _ _ _ _ w).trans ?_
    have hc := L.coefficient_le t (Nat.le_succ t)
    have hs := Real.sqrt_nonneg ((min (hi + 1) (a + m + 1) - (a + 1) : ℕ) : ℝ)
    simp only [searchDepth, QuotientSearch.Window.length, Nat.cast_one]
    change 33 * (L.family t (Nat.le_succ t)).coefficient * (1 + 16) * _ ≤ _
    nlinarith
  · change (0 : ℝ) ≤ _
    positivity

/-- The cost of the bridge test. -/
private theorem og_bridgeTest_cost (L : Ladder k (t + 1)) {N : ℕ} (a : ℕ) (f : Fin N × Fin N)
    (w : Fin N → Option (Fin (k + 1))) :
    (bridgeTest L a f).cost w ≤
      561 * L.coefficient * Real.sqrt ((f.2.val + 1 - a : ℕ) : ℝ) := by
  have := levelFact (k := k) (t := t + 1) L.levelOK
  have hC := L.coefficient_nonneg
  unfold bridgeTest
  refine (QuotientSearch.findFirst_cost _ _ _ _ w).trans ?_
  have hc := L.coefficient_le (t + 1) le_rfl
  have hs := Real.sqrt_nonneg ((f.2.val + 1 - a : ℕ) : ℝ)
  simp only [searchDepth, QuotientSearch.Window.length, Nat.cast_one]
  change 33 * (L.family (t + 1) le_rfl).coefficient * (1 + 16) * _ ≤ _
  nlinarith


/-- An average bounded on the support of the outcome law. -/
private theorem og_sum_prob_mul_le {N : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (P : Preparation (Fin N) (Option (Fin (k + 1))) O) (x : Fin N → Option (Fin (k + 1)))
    (c : O → ℝ) {B : ℝ} (h : ∀ o, P.prob x o ≠ 0 → c o ≤ B) : ∑ o, P.prob x o * c o ≤ B := by
  calc ∑ o, P.prob x o * c o ≤ ∑ o, P.prob x o * B := by
        refine Finset.sum_le_sum fun o _ => ?_
        by_cases ho : P.prob x o = 0
        · rw [ho, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h o ho) (P.prob_nonneg x o)
    _ = B := by rw [← Finset.sum_mul, Preparation.sum_prob, one_mul]

/-- The searches and the validity load of a label cost `O(C √(min (m + 1, ℓ)))`. -/
private theorem og_labelOf_charge (L : Ladder k (t + 1)) {N : ℕ} (lo hi m : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (e : Option (Fin N × Fin N)) :
    rawCharge (labelOf L lo hi m e) (fun o _ => svloadNE L hi o) w ≤
      10788 * L.coefficient * Real.sqrt ((min (m + 1) (hi + 1 - lo) : ℕ) : ℝ) := by
  have hC := L.coefficient_nonneg
  set X : ℝ := ((min (m + 1) (hi + 1 - lo) : ℕ) : ℝ) with hX
  have hX0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have h0 : 0 ≤ 10788 * L.coefficient * Real.sqrt X := by positivity
  have hsq : ∀ n : ℕ, n ≤ min (m + 1) (hi + 1 - lo) → Real.sqrt (n : ℝ) ≤ Real.sqrt X :=
    fun n hn => Real.sqrt_le_sqrt (by rw [hX]; exact_mod_cast hn)
  rcases e with _ | e
  · rw [labelOf, DenseSampler.rawCharge_pure]
    exact h0
  · rw [labelOf]
    by_cases hg : lo ≤ e.1.val ∧ e.1.val ≤ e.2.val ∧ e.2.val ≤ hi ∧ e.2.val - e.1.val ≤ m
    · rw [ite_eq_left hg, DenseSampler.rawCharge_bind]
      obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
      have hc := og_succSearch_cost L hi e.1.val m w
      have hc' := hsq (min (hi + 1) (e.1.val + m + 1) - (e.1.val + 1)) (by omega)
      have hcs : (succSearch L hi e.1.val m).cost w ≤ 561 * L.coefficient * Real.sqrt X :=
        hc.trans (mul_le_mul_of_nonneg_left hc' (by positivity))
      have h2 : 2 * (succSearch L hi e.1.val m).cost w ≤ 1122 * L.coefficient * Real.sqrt X := by
        linarith
      have key : 1122 * L.coefficient * Real.sqrt X + 9666 * L.coefficient * Real.sqrt X =
          10788 * L.coefficient * Real.sqrt X := by ring
      rw [← key]
      refine add_le_add h2 (og_sum_prob_mul_le _ w _ ?_)
      intro o ho
      rcases o with _ | f
      · dsimp only
        split_ifs with hm
        · rw [DenseSampler.rawCharge_pure]
          simp only [svloadNE, validConst]
          have := hsq (hi + 1 - e.1.val) (by omega)
          have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 8544 * L.coefficient)
          nlinarith
        · rw [DenseSampler.rawCharge_pure]
          simp only [svloadNE]
          positivity
      · obtain ⟨hf1, hf2, hf3⟩ := og_succSearch_support L hi e.1.val m w f ho
        dsimp only
        rw [DenseSampler.rawCharge_relabel]
        have hb := og_bridgeTest_cost L e.1.val f w
        have hsf := hsq (f.2.val + 1 - e.1.val) (by omega)
        have hbs : (bridgeTest L e.1.val f).cost w ≤ 561 * L.coefficient * Real.sqrt X :=
          hb.trans (mul_le_mul_of_nonneg_left hsf (by positivity))
        have hv := DenseSampler.sum_prob_mul_le (bridgeTest L e.1.val f) w
          (fun b => svloadNE L hi (some (Sum.inr (Sum.inl (b, e, f))) : SLabel N))
          (B := 8544 * L.coefficient * Real.sqrt X) (fun b => by
            simp only [svloadNE, validConst]
            exact mul_le_mul_of_nonneg_left hsf (by positivity))
        linarith
    · rw [ite_eq_right hg, DenseSampler.rawCharge_pure]
      exact h0

/-! ### Fresh isolation -/

/-- `√x ≤ 2 y^{1/4}` when `x² ≤ 16 y`. -/
private theorem og_sqrt_le_two_qrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ 16 * y) :
    Real.sqrt x ≤ 2 * y ^ (1 / 4 : ℝ) := by
  have h16 : (16 * y) ^ (1 / 4 : ℝ) = 2 * y ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hy]
    congr 1
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h16, Real.sqrt_eq_rpow]
  calc x ^ (1 / 2 : ℝ) = (x ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    _ ≤ (16 * y) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

private theorem og_volFactor_pos : 0 < volFactor := by
  unfold volFactor
  positivity

/-- The isolated finder cap after a stop at `2^i`: `(B B'')^{θ/2} (ℓ W')^{1/4}` with
`B'' = 128 · 2^i`, `W' = C_F (κ + W) / B''` and `ℓ ≤ 3 B κ` is at most
`(3 C_F)^{1/4} A_W (2^i)^{-α}`. -/
private theorem og_iso_cap {θ : ℝ} (hθ1 : θ < 1 / 2) {b κ W ℓ : ℝ} (hb : 1 ≤ b) (hκ : 1 ≤ κ)
    (hW : 0 ≤ W) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 3 * b * κ) (i : ℕ) :
    (b * (128 * 2 ^ i)) ^ (θ / 2) * (ℓ * (volFactor * (κ + W) / (128 * 2 ^ i))) ^ (1 / 4 : ℝ) ≤
      (3 * volFactor) ^ (1 / 4 : ℝ) * allowanceCost θ b κ W * ((2 : ℝ) ^ i) ^ (-alpha θ) := by
  have hv := og_volFactor_pos
  have hB : (0 : ℝ) < 128 * 2 ^ i := by positivity
  have hc := isolated_cap_le (θ := θ) (b := b) (B := 128 * 2 ^ i) (k := κ) (W := W)
    (L := volFactor * ℓ) (C := 3 * volFactor) (by linarith) hB (by linarith) hW (by positivity)
    (by nlinarith)
  have he : ℓ * (volFactor * (κ + W) / (128 * 2 ^ i)) = volFactor * ℓ * (κ + W) / (128 * 2 ^ i) :=
    by ring
  rw [he]
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have h2 : (0 : ℝ) < 2 ^ i := by positivity
    exact Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by linarith [alpha_pos hθ1])
  · unfold allowanceCost
    have : (0 : ℝ) ≤ b := by linarith
    positivity

/-- The constant of the isolation charge. -/
private noncomputable def og_isoConst (D : NodeDuals k t) (L : Ladder k (t + 1)) : ℝ :=
  (2 * subFinderConst D (ladderRestrict L (Nat.le_succ t)) finderErr * ellog 128 ^ D.c +
    21576 * L.coefficient) * (3 * volFactor) ^ (1 / 4 : ℝ)

private theorem og_isoConst_nonneg (D : NodeDuals k t) (L : Ladder k (t + 1)) :
    0 ≤ og_isoConst D L := by
  have := subFinderConst_nonneg D (ladderRestrict L (Nat.le_succ t)) finderErr
  have := L.coefficient_nonneg
  have := one_le_ellog (by norm_num : (0 : ℝ) ≤ 128)
  have := og_volFactor_pos
  unfold og_isoConst
  positivity

/-- Isolation after one mask: the finder cap and the label charges. -/
private theorem og_isoBranch_charge (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ) (w : Fin N → Option (Fin (k + 1)))
    (hκ : 1 ≤ baseCard hB σ lo hi) (τ : Mask (fullBase N hB σ) (isoFactor * 2 ^ i)) :
    rawCharge (isoBranch D L hB σ lo hi E W i τ) (fun o _ => svloadNE L hi o) w ≤
      og_isoConst D L * allowanceCost D.θ B (baseCard hB σ lo hi) W *
        ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ D.c := by
  set κ := baseCard hB σ lo hi with hκdef
  set W' := isoAllow κ W i with hW'def
  set L' := ladderRestrict L (Nat.le_succ t) with hL'
  have hSFC := subFinderConst_nonneg D L' finderErr
  have hC := L.coefficient_nonneg
  have hv := og_volFactor_pos
  have hK0 := og_isoConst_nonneg D L
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hA0 : 0 ≤ allowanceCost D.θ B κ W := by
    unfold allowanceCost
    positivity
  have hP0 : 0 < ((2 : ℝ) ^ i) ^ (-alpha D.θ) := by positivity
  have hE1 : 1 ≤ ellog ((B : ℝ) * 2 ^ i) ^ D.c := one_le_pow₀ (one_le_ellog (by positivity))
  have hRHS : 0 ≤ og_isoConst D L * allowanceCost D.θ B κ W * ((2 : ℝ) ^ i) ^ (-alpha D.θ) *
      ellog ((B : ℝ) * 2 ^ i) ^ D.c := by positivity
  unfold isoBranch
  split_ifs with hg
  · rw [DenseSampler.rawCharge_bind]
    obtain ⟨hg1, hg2⟩ := hg
    -- the geometry of the host
    obtain ⟨z, hz⟩ : (pieceBase hB σ lo hi).Nonempty := Finset.card_pos.mp hκ
    have hz' := (Finset.mem_filter.mp hz).2
    have hlh : lo < hi := lt_of_le_of_lt hz'.1 hz'.2
    have hhiN : hi < N := by omega
    have hmono : (pieceBase (Nat.mul_pos hB (isoBlock_pos i))
        (compMask hB σ (isoBlock_pos i) τ) lo hi).card ≤
        (pieceBase (Nat.mul_pos hB (isoBlock_pos i))
          (compMask hB σ (isoBlock_pos i) τ) lo (hi + 1)).card := by
      apply Finset.card_le_card
      intro y hy
      simp only [pieceBase, Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.1, by omega⟩
    have hW1 : 1 ≤ W' := by
      have h1 : (1 : ℝ) ≤ ((pieceBase (Nat.mul_pos hB (isoBlock_pos i))
          (compMask hB σ (isoBlock_pos i) τ) lo hi).card : ℝ) := by exact_mod_cast hg1
      have h2 : ((pieceBase (Nat.mul_pos hB (isoBlock_pos i))
          (compMask hB σ (isoBlock_pos i) τ) lo hi).card : ℝ) ≤
          ((pieceBase (Nat.mul_pos hB (isoBlock_pos i))
            (compMask hB σ (isoBlock_pos i) τ) lo (hi + 1)).card : ℝ) := by
        exact_mod_cast hmono
      linarith
    have hW0 : 0 ≤ W' := by linarith
    have hfc := subFinder_cost D L' finderErr (Nat.mul_pos hB (isoBlock_pos i))
      (compMask hB σ (isoBlock_pos i) τ) w hW1 hlh.le hhiN
      (thinHost_eligible_subset hB σ (isoBlock_pos i) τ hE) hg2
    -- the length of the host
    have hlen := length_lt_pieceBase hB σ (lo := lo) hhi
    have hℓn : hi + 1 - lo ≤ 3 * B * κ := by
      have h3 : B * (κ + 2) ≤ B * (3 * κ) := Nat.mul_le_mul_left B (by omega)
      have h4 : B * (3 * κ) = 3 * B * κ := by ring
      have h5 : hi - lo < B * (κ + 2) := hlen
      omega
    set ℓ : ℝ := ((hi + 1 - lo : ℕ) : ℝ) with hℓdef
    have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
    have hℓ : ℓ ≤ 3 * B * κ := by
      rw [hℓdef]
      exact_mod_cast hℓn
    have hW'eq : W' = volFactor * ((κ : ℝ) + W) / (128 * 2 ^ i) := by
      rw [hW'def]
      simp [isoAllow, allowance, isoFactor]
    have hcap := og_iso_cap D.θ_lt hB1 hκ1 (Nat.cast_nonneg W) hℓ0 hℓ i
    rw [← hW'eq] at hcap
    set Z := (3 * volFactor) ^ (1 / 4 : ℝ) * allowanceCost D.θ B κ W *
      ((2 : ℝ) ^ i) ^ (-alpha D.θ) with hZ
    have hZ0 : 0 ≤ Z := by positivity
    have hθ1 : 1 ≤ ((B : ℝ) * (128 * 2 ^ i)) ^ (D.θ / 2) :=
      Real.one_le_rpow (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)])
        (by linarith [D.θ_nonneg])
    have hq0 : 0 ≤ (ℓ * W') ^ (1 / 4 : ℝ) := by positivity
    have hq : (ℓ * W') ^ (1 / 4 : ℝ) ≤ Z := by
      refine le_trans ?_ hcap
      exact le_mul_of_one_le_left hq0 hθ1
    -- the finder
    have hfcap : finderCap D (B * (isoFactor * 2 ^ i)) (hi + 1 - lo) W' =
        ((B : ℝ) * (128 * 2 ^ i)) ^ (D.θ / 2) * (ℓ * W') ^ (1 / 4 : ℝ) *
          ellog ((B : ℝ) * (128 * 2 ^ i)) ^ D.c := by
      simp [finderCap, isoFactor, hℓdef]
    have hBb : (0 : ℝ) ≤ B * (128 * 2 ^ i) := by positivity
    have hlog0 : 0 ≤ ellog ((B : ℝ) * (128 * 2 ^ i)) ^ D.c :=
      pow_nonneg (by linarith [one_le_ellog hBb]) _
    have hlog : ellog ((B : ℝ) * (128 * 2 ^ i)) ^ D.c ≤
        ellog 128 ^ D.c * ellog ((B : ℝ) * 2 ^ i) ^ D.c := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith [one_le_ellog hBb]) ?_ _
      rw [show (B : ℝ) * (128 * 2 ^ i) = 128 * (B * 2 ^ i) by ring]
      exact ellog_mul_le (by norm_num) (by positivity)
    set EB := ellog ((B : ℝ) * 2 ^ i) ^ D.c with hEB
    have hfin : (subFinder D L' finderErr (Nat.mul_pos hB (isoBlock_pos i))
        (compMask hB σ (isoBlock_pos i) τ) W' lo hi
        (E ∩ selectedCarrier (fullBase N hB σ) (isoBlock_pos i) τ)).cost w ≤
        subFinderConst D L' finderErr * (Z * (ellog 128 ^ D.c * EB)) := by
      refine hfc.trans (mul_le_mul_of_nonneg_left ?_ hSFC)
      rw [hfcap]
      exact mul_le_mul hcap hlog hlog0 hZ0
    -- the labels
    have hX : Real.sqrt (((min (⌊W'⌋₊ + 1) (hi + 1 - lo) : ℕ) : ℝ)) ≤ 2 * Z := by
      have hfl : (⌊W'⌋₊ : ℝ) ≤ W' := Nat.floor_le hW0
      set X : ℝ := ((min (⌊W'⌋₊ + 1) (hi + 1 - lo) : ℕ) : ℝ) with hXdef
      have hX0 : 0 ≤ X := Nat.cast_nonneg _
      have hXm : X ≤ (⌊W'⌋₊ : ℝ) + 1 := by
        rw [hXdef]
        exact_mod_cast min_le_left _ _
      have hXl : X ≤ ℓ := by
        rw [hXdef, hℓdef]
        exact_mod_cast min_le_right _ _
      have h2 : X ^ 2 ≤ 16 * (ℓ * W') := by nlinarith
      have h3 := og_sqrt_le_two_qrt hX0 (by positivity) h2
      linarith
    have hlab := DenseSampler.sum_prob_mul_le (subFinder D L' finderErr
        (Nat.mul_pos hB (isoBlock_pos i)) (compMask hB σ (isoBlock_pos i) τ) W' lo hi
        (E ∩ selectedCarrier (fullBase N hB σ) (isoBlock_pos i) τ)) w
      (fun e => rawCharge (labelOf L lo hi ⌊W'⌋₊ e) (fun o _ => svloadNE L hi o) w)
      (fun e => og_labelOf_charge L lo hi ⌊W'⌋₊ w e)
    have hlab' := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 10788 * L.coefficient)
    have hfinal : og_isoConst D L * allowanceCost D.θ B κ W * ((2 : ℝ) ^ i) ^ (-alpha D.θ) *
        EB = 2 * subFinderConst D L' finderErr * (Z * (ellog 128 ^ D.c * EB)) +
          21576 * L.coefficient * Z * EB := by
      rw [hZ, og_isoConst]
      ring
    rw [hfinal]
    have hZE : 21576 * L.coefficient * Z ≤ 21576 * L.coefficient * Z * EB :=
      le_mul_of_one_le_right (by positivity) hE1
    linarith
  · rw [DenseSampler.rawCharge_pure]
    exact hRHS

/-- **The charge of fresh isolation** after a stop at `2^i`. -/
theorem isolation_charge (D : NodeDuals k t) (L : Ladder k (t + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ c : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B)
      (lo hi : ℕ) (E : Finset ℕ), hi ≤ N - 1 → E ⊆ pieceBase hB σ lo hi → ∀ (W i : ℕ)
      (w : Fin N → Option (Fin (k + 1))), 1 ≤ baseCard hB σ lo hi →
      rawCharge (isolation D L hB σ lo hi E W i) (fun o _ => svloadNE L hi o) w ≤
        K * allowanceCost D.θ B (baseCard hB σ lo hi) W * ((2 : ℝ) ^ i) ^ (-alpha D.θ) *
          ellog ((B : ℝ) * 2 ^ i) ^ c := by
  refine ⟨og_isoConst D L, og_isoConst_nonneg D L, D.c, ?_⟩
  intro N B hB σ lo hi E hhi hE W i w hκ
  unfold isolation
  rw [afterMask_rawCharge]
  exact (stratifiedAverage_mono fun τ =>
    og_isoBranch_charge D L hB σ lo hi E hhi hE W i w hκ τ).trans
    (stratifiedAverage_const (isoBlock_pos i) _).le

/-! ### The stopping sums -/

private theorem og_ellog_pow_pos (d : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < ellog s ^ d :=
  pow_pos (lt_of_lt_of_le one_pos (one_le_ellog hs)) d

private theorem og_decay_pos (d : ℕ) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < decay d γ s := by
  unfold decay
  have := og_ellog_pow_pos d hs
  positivity

/-- `decay` is monotone in the logarithm power and antitone in the exponent. -/
private theorem og_decay_mono {d d' : ℕ} {γ γ' s : ℝ} (hs : 0 ≤ s) (hd : d ≤ d')
    (hγ : γ' ≤ γ) : decay d γ s ≤ decay d' γ' s := by
  unfold decay
  have hE : 1 ≤ ellog s := one_le_ellog hs
  have h1 : (1 : ℝ) ≤ s + 1 := by linarith
  exact div_le_div₀ (og_ellog_pow_pos d' hs).le (pow_le_pow_right₀ hE hd) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h1 hγ)

/-- Replacing `s` by `max s 1` costs at most the factor `ellog 1 ^ d`. -/
private theorem og_decay_max_one_le (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) :
    decay d γ (max (m : ℝ) 1) ≤ ellog 1 ^ d * decay d γ m := by
  have hE1 : 1 ≤ ellog 1 ^ d := one_le_pow₀ (one_le_ellog zero_le_one)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : 1 ≤ decay d γ ((0 : ℕ) : ℝ) := by
      unfold decay
      rw [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      exact one_le_pow₀ (one_le_ellog le_rfl)
    have h1 : decay d γ (max ((0 : ℕ) : ℝ) 1) ≤ ellog 1 ^ d := by
      rw [Nat.cast_zero, max_eq_right zero_le_one]
      unfold decay
      exact div_le_self (og_ellog_pow_pos d zero_le_one).le (Real.one_le_rpow (by norm_num) hγ)
    nlinarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [max_eq_left hm1]
    have := og_decay_pos d γ (Nat.cast_nonneg m)
    nlinarith

/-- The dyadic profile factor of `scale_work_sum_le` with one logarithm. -/
private noncomputable def og_prof (δ s : ℝ) (j : ℕ) : ℝ :=
  if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ 1 * (s / 2 ^ j) ^ (-(δ / 2)) else 1

private theorem og_prof_nonneg (δ : ℝ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ og_prof δ s j := by
  unfold og_prof
  split_ifs
  · have := og_ellog_pow_pos 1 (by positivity : 0 ≤ s / 2 ^ j)
    positivity
  · exact zero_le_one

/-- A late stop is paid by the profile factor. -/
private theorem og_late_le_prof {δ s : ℝ} (hδ : 0 ≤ δ) (j : ℕ) (h : ¬ 2 * (2 : ℝ) ^ j ≤ s) :
    1 ≤ 2 ^ (δ / 2) * og_prof δ s j := by
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hc : (1 : ℝ) ≤ 2 ^ (δ / 2) := Real.one_le_rpow (by norm_num) (by linarith)
  unfold og_prof
  split_ifs with hj
  · have hμ1 : 1 ≤ s / 2 ^ j := by rw [le_div_iff₀ h2j]; linarith
    have hμ2 : s / 2 ^ j ≤ 2 := by rw [div_le_iff₀ h2j]; linarith
    have hE : 1 ≤ ellog (s / 2 ^ j) ^ 1 := one_le_pow₀ (one_le_ellog (by linarith))
    have hr : (2 : ℝ) ^ (-(δ / 2)) ≤ (s / 2 ^ j) ^ (-(δ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hμ2 (by linarith)
    have hm : (2 : ℝ) ^ (δ / 2) * 2 ^ (-(δ / 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hp : 0 ≤ (2 : ℝ) ^ (-(δ / 2)) := by positivity
    have hq : 0 ≤ (s / 2 ^ j) ^ (-(δ / 2)) := by positivity
    calc (1 : ℝ) = 2 ^ (δ / 2) * 2 ^ (-(δ / 2)) := hm.symm
      _ ≤ 2 ^ (δ / 2) * (s / 2 ^ j) ^ (-(δ / 2)) := by gcongr
      _ ≤ 2 ^ (δ / 2) * (ellog (s / 2 ^ j) ^ 1 * (s / 2 ^ j) ^ (-(δ / 2))) := by
          gcongr
          exact le_mul_of_one_le_left hq hE
  · rw [mul_one]
    exact hc

/-- The stops weighted by the isolation charges: premature stops by `premature_sum_le`, late
stops by the geometric tail of `scale_work_sum_le`. -/
private theorem og_stops_le {α δ : ℝ} (hδ : 0 ≤ δ) (c : ℕ) {Kp Kw : ℝ}
    (hKp : ∀ (b s η : ℝ) (J : ℕ), 0 ≤ b → 1 ≤ s → 0 ≤ η → η ≤ 1 →
      ∑ j ∈ Finset.range J, (if 2 * (2 : ℝ) ^ j ≤ s then
          ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
            (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * η / (s / 2 ^ j) ^ 1) else 0) ≤
        Kp * ellog b ^ c * decay c α s)
    (hKw : ∀ (b s : ℝ) (J : ℕ), 0 ≤ b → 1 ≤ s →
      ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
          (if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ 1 * (s / 2 ^ j) ^ (-(δ / 2)) else 1) ≤
        Kw * ellog b ^ c * decay (c + 1 + 1) (min α (δ / 2)) s)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 1 ≤ s) (J : ℕ) :
    ∑ j ∈ Finset.range J, stopBound s j * (((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c) ≤
      Kp * ellog b ^ c * decay c α s +
        2 ^ (δ / 2) * (Kw * ellog b ^ c * decay (c + 1 + 1) (min α (δ / 2)) s) := by
  have hs0 : 0 ≤ s := by linarith
  have h1 := hKp b s ((1 / 2 : ℝ) ^ 7) J hb hs (by positivity) (by norm_num)
  have h2 := hKw b s J hb hs
  have hc : (0 : ℝ) ≤ 2 ^ (δ / 2) := by positivity
  calc ∑ j ∈ Finset.range J, stopBound s j * (((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c)
      ≤ ∑ j ∈ Finset.range J,
          ((if 2 * (2 : ℝ) ^ j ≤ s then ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
              (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * (1 / 2 : ℝ) ^ 7 / (s / 2 ^ j) ^ 1)
            else 0) +
          2 ^ (δ / 2) * (((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c * og_prof δ s j)) := by
        apply Finset.sum_le_sum
        intro j _
        have hg : 0 ≤ ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c := by
          have := og_ellog_pow_pos c (by positivity : 0 ≤ b * 2 ^ j)
          positivity
        have hp := og_prof_nonneg δ hs0 j
        have hq : 0 ≤ ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c * og_prof δ s j :=
          mul_nonneg hg hp
        unfold stopBound
        split_ifs with h
        · rw [pow_one, pow_one]
          nlinarith
        · have hl := og_late_le_prof hδ j h
          nlinarith
    _ = ∑ j ∈ Finset.range J, (if 2 * (2 : ℝ) ^ j ≤ s then ((2 : ℝ) ^ j) ^ (-α) *
            ellog (b * 2 ^ j) ^ c *
              (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * (1 / 2 : ℝ) ^ 7 / (s / 2 ^ j) ^ 1)
            else 0) +
          2 ^ (δ / 2) * ∑ j ∈ Finset.range J,
            ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c * og_prof δ s j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        unfold og_prof
        have := mul_le_mul_of_nonneg_left h2 hc
        linarith

/-- The stop bound only sees whether `2 · 2^i ≤ s`, so `s` may be replaced by `max s 1`. -/
private theorem og_stopBound_max (s i : ℕ) :
    stopBound (s : ℝ) i = stopBound (max (s : ℝ) 1) i := by
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    unfold stopBound
    rw [Nat.cast_zero, max_eq_right zero_le_one, ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h
    rw [max_eq_left hs1]

/-! ### EMPTY -/

/-- A label search never outputs EMPTY. -/
private theorem og_labelOf_empty (L : Ladder k (t + 1)) {N : ℕ} (lo hi m : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (e : Option (Fin N × Fin N)) :
    (labelOf L lo hi m e).prob w emptyLabel = 0 := by
  rcases e with _ | e
  · rw [labelOf, Preparation.pure_prob, ite_eq_right (by simp)]
  · rw [labelOf]
    by_cases hg : lo ≤ e.1.val ∧ e.1.val ≤ e.2.val ∧ e.2.val ≤ hi ∧ e.2.val - e.1.val ≤ m
    · rw [ite_eq_left hg, Preparation.bind_prob]
      refine Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ ?_
      rcases o with _ | f
      · dsimp only
        split_ifs <;> rw [Preparation.pure_prob, ite_eq_right (by simp)]
      · dsimp only
        rw [Preparation.relabel_prob]
        exact Finset.sum_eq_zero fun b _ => ite_eq_right (by simp)
    · rw [ite_eq_right hg, Preparation.pure_prob, ite_eq_right (by simp)]

/-- Fresh isolation never outputs EMPTY. -/
private theorem og_isolation_empty (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (W i : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (isolation D L hB σ lo hi E W i).prob w emptyLabel = 0 := by
  unfold isolation
  rw [afterMask_prob]
  have h : ∀ τ, (isoBranch D L hB σ lo hi E W i τ).prob w emptyLabel = 0 := by
    intro τ
    unfold isoBranch
    split_ifs
    · rw [Preparation.bind_prob]
      exact Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ (og_labelOf_empty L lo hi _ w e)
    · rw [Preparation.pure_prob, ite_eq_right (by simp)]
  simp_rw [h]
  exact stratifiedAverage_const (isoBlock_pos i) 0

/-- **The load of the one-allowance sampler** (`js:one-guess-load`), on every input. -/
theorem oneGuess_load (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ c d : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B)
      (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
      (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1))),
      1 ≤ baseCard hB σ lo hi →
      rawCharge (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W) (fun o _ => svloadNE L hi o) w ≤
        K * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B ^ c *
          decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w) := by
  -- the exponents
  have hα := alpha_pos D.θ_lt
  have hα4 := alpha_le_quarter D.θ_nonneg
  have hδ := D.δ_pos
  have hγ0 : 0 ≤ gamma D.θ D.δ := (SamplerBudget.gamma_pos D.θ_lt hδ).le
  have hγα : gamma D.θ D.δ ≤ alpha D.θ := min_le_left _ _
  have hγe : min (alpha D.θ) (D.δ / 2) = gamma D.θ D.δ := rfl
  -- the constants
  obtain ⟨K1, hK1, c1, d1, hcost⟩ := scale_cost_le ht1 D
  obtain ⟨K2, hK2, c2, hiso⟩ := isolation_charge D L
  obtain ⟨Kp, hKp0, hKp⟩ := premature_sum_le hα c2 1 (by push_cast; linarith)
  obtain ⟨Kw, hKw0, hKw⟩ := scale_work_sum_le hα hδ c2 1
  have hE1 : 1 ≤ ellog 1 := one_le_ellog zero_le_one
  have hδc : (0 : ℝ) ≤ 2 ^ (D.δ / 2) := by positivity
  set Kc := (Kp + 2 ^ (D.δ / 2) * Kw) * ellog 1 ^ (c2 + 1 + 1) with hKc
  have hKc1 : 0 ≤ Kp + 2 ^ (D.δ / 2) * Kw := by
    have := mul_nonneg hδc hKw0.le
    linarith
  have hKc0 : 0 ≤ Kc := mul_nonneg hKc1 (pow_nonneg (by linarith) _)
  refine ⟨2 * K1 + K2 * Kc, by positivity, c1 + c2, d1 + c2 + 2, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE W w hκ
  set κ := baseCard hB σ lo hi with hκdef
  set s := sourceCount t (subHost hB σ lo hi E) w with hsdef
  set A := allowanceCost D.θ B κ W with hAdef
  set γ := gamma D.θ D.δ with hγdef
  set Δ := decay (d1 + c2 + 2) γ s with hΔ
  set P := ellog (B : ℝ) ^ (c1 + c2) with hPdef
  set M := stagesAt κ with hM
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    unfold allowanceCost
    positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hEB : 1 ≤ ellog (B : ℝ) := one_le_ellog hB0
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hEB1 : 0 ≤ ellog (B : ℝ) ^ c1 := pow_nonneg (by linarith) _
  have hEB2 : 0 ≤ ellog (B : ℝ) ^ c2 := pow_nonneg (by linarith) _
  have hP0 : 0 ≤ P := pow_nonneg (by linarith) _
  have hΔ0 : 0 ≤ Δ := (og_decay_pos _ _ hs0).le
  unfold oneGuess
  rw [DenseSampler.rawCharge_bind]
  -- count-scale estimation
  have hP1 : ellog (B : ℝ) ^ c1 ≤ P := pow_le_pow_right₀ hEB (by omega)
  have hP2 : ellog (B : ℝ) ^ c2 ≤ P := pow_le_pow_right₀ hEB (by omega)
  have hD1 : decay d1 γ s ≤ Δ := og_decay_mono hs0 (by omega) le_rfl
  have hD2 : decay (c2 + 1 + 1) γ s ≤ Δ := og_decay_mono hs0 (by omega) le_rfl
  have f1 : (scale D ht1 hB σ lo hi E hlh hhi hE W).cost w ≤ K1 * A * P * Δ := by
    refine (hcost N B hB σ lo hi E hlh hhi hE W w hκ).trans ?_
    calc K1 * A * ellog (B : ℝ) ^ c1 * decay d1 γ s
        = (K1 * A) * (ellog (B : ℝ) ^ c1 * decay d1 γ s) := by ring
      _ ≤ (K1 * A) * (P * Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP1 hD1 (og_decay_pos _ _ hs0).le hP0)
            (mul_nonneg hK1 hA0)
      _ = K1 * A * P * Δ := by ring
  -- the branches
  have hT : ∀ i : ℕ, 0 ≤ K2 * A * ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2 :=
    fun i => by
      have := og_ellog_pow_pos c2 (by positivity : (0 : ℝ) ≤ B * 2 ^ i)
      positivity
  have hbr : ∀ o : Fin (M + 1),
      rawCharge (branch D L hB σ lo hi E W o) (fun o _ => svloadNE L hi o) w ≤
        if o.val < M then
          K2 * A * ((2 : ℝ) ^ o.val) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ o.val) ^ c2
        else 0 := by
    intro o
    unfold branch
    by_cases h0 : o.val = 0
    · have hlt : o.val < M := by
        rw [h0, hM]
        unfold stagesAt
        omega
      rw [ite_eq_left h0, DenseSampler.rawCharge_pure, ite_eq_left hlt]
      change (0 : ℝ) ≤ _
      exact hT _
    · rw [ite_eq_right h0]
      by_cases hlt : o.val < M
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        exact hiso N B hB σ lo hi E hhi hE W o.val w hκ
      · rw [ite_eq_right hlt, ite_eq_right hlt, DenseSampler.rawCharge_pure]
        exact le_rfl
  have hsum : ∑ o, (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w o *
      rawCharge (branch D L hB σ lo hi E W o) (fun o _ => svloadNE L hi o) w ≤
      K2 * A * ∑ i ∈ Finset.range M,
        stopBound s i * (((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2) := by
    calc _ ≤ ∑ o : Fin (M + 1), (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w o *
          (if o.val < M then
            K2 * A * ((2 : ℝ) ^ o.val) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ o.val) ^ c2
          else 0) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hbr o)
            (Preparation.prob_nonneg _ _ _)
      _ = ∑ i : Fin M, (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w i.castSucc *
          (K2 * A * ((2 : ℝ) ^ i.val) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i.val) ^ c2) := by
          rw [Fin.sum_univ_castSucc, Fin.val_last, ite_eq_right (lt_irrefl _), mul_zero,
            add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.val_castSucc, ite_eq_left i.isLt]
      _ ≤ ∑ i : Fin M, stopBound s i.val *
          (K2 * A * ((2 : ℝ) ^ i.val) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i.val) ^ c2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (scale_stop_le ht1 D hB σ lo hi E hlh hhi hE W w i.val i.isLt) (hT _)
      _ = ∑ i ∈ Finset.range M, stopBound s i *
          (K2 * A * ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2) :=
          Fin.sum_univ_eq_sum_range (fun i => stopBound s i *
            (K2 * A * ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2)) M
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  -- the stops
  set s' : ℝ := max (s : ℝ) 1 with hs'
  have hs1 : 1 ≤ s' := le_max_right _ _
  have hst : ∑ i ∈ Finset.range M,
      stopBound s i * (((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2) =
      ∑ i ∈ Finset.range M,
        stopBound s' i * (((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [og_stopBound_max]
  have hstops := og_stops_le hδ.le c2 hKp hKw hB0 hs1 M
  rw [hγe] at hstops
  have hD3 : decay c2 (alpha D.θ) s' ≤ decay (c2 + 1 + 1) γ s' :=
    og_decay_mono (by linarith) (by omega) hγα
  have hD4 : decay (c2 + 1 + 1) γ s' ≤ ellog 1 ^ (c2 + 1 + 1) * decay (c2 + 1 + 1) γ s :=
    og_decay_max_one_le _ hγ0 _
  have f2 : ∑ i ∈ Finset.range M,
      stopBound s' i * (((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2) ≤
      Kc * P * Δ := by
    calc _ ≤ _ := hstops
      _ ≤ Kp * ellog (B : ℝ) ^ c2 * decay (c2 + 1 + 1) γ s' +
          2 ^ (D.δ / 2) * (Kw * ellog (B : ℝ) ^ c2 * decay (c2 + 1 + 1) γ s') :=
          add_le_add (mul_le_mul_of_nonneg_left hD3 (mul_nonneg hKp0.le hEB2)) le_rfl
      _ = (Kp + 2 ^ (D.δ / 2) * Kw) * ellog (B : ℝ) ^ c2 * decay (c2 + 1 + 1) γ s' := by
          ring
      _ ≤ (Kp + 2 ^ (D.δ / 2) * Kw) * ellog (B : ℝ) ^ c2 *
          (ellog 1 ^ (c2 + 1 + 1) * decay (c2 + 1 + 1) γ s) :=
          mul_le_mul_of_nonneg_left hD4 (mul_nonneg hKc1 hEB2)
      _ = Kc * ellog (B : ℝ) ^ c2 * decay (c2 + 1 + 1) γ s := by
          rw [hKc]
          ring
      _ ≤ Kc * P * Δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP2 hKc0) hD2 (og_decay_pos _ _ hs0).le
            (mul_nonneg hKc0 hP0)
  -- combining
  calc _ ≤ 2 * (K1 * A * P * Δ) + K2 * A * ∑ i ∈ Finset.range M,
        stopBound s i * (((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ c2) :=
        add_le_add (by linarith) hsum
    _ ≤ 2 * (K1 * A * P * Δ) + K2 * A * (Kc * P * Δ) := by
        rw [hst]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left f2 (mul_nonneg hK2 hA0))
    _ = (2 * K1 + K2 * Kc) * A * P * Δ := by ring

/-- **EMPTY on an input with a source** has probability at most `1 / (B (s + 1))`. -/
theorem oneGuess_empty_le (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (hs : 1 ≤ sourceCount t (subHost hB σ lo hi E) w) :
    (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W).prob w emptyLabel ≤
      1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) := by
  have h0 : (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W).prob w emptyLabel =
      (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w 0 := by
    unfold oneGuess
    rw [Preparation.bind_prob, Finset.sum_eq_single 0]
    · unfold branch
      rw [ite_eq_left (Fin.val_zero _), Preparation.pure_prob, ite_eq_left rfl, mul_one]
    · intro o _ ho
      apply mul_eq_zero_of_right
      unfold branch
      have hv : o.val ≠ 0 := fun h => ho (Fin.ext h)
      rw [ite_eq_right hv]
      split_ifs
      · exact og_isolation_empty D L hB σ lo hi E W o.val w
      · rw [Preparation.pure_prob, ite_eq_right (by simp)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h0]
  exact scale_empty_le ht1 D hB σ lo hi E hlh hhi hE W w hs


/-- **The false-EMPTY charge of one allowance** (the EMPTY part of `js:one-guess-load`): on an
input with `s ≥ 1`, the probability of EMPTY times the load of the host's level-`t` dual is at
most `C A_W (1 + log(B + 2))^c / (s + 1)^γ`: EMPTY has probability at most `1 / (B (s + 1))`,
the load is at most `C (1 + log(B + 2))^c √(B κ)`, and `B^{-1} √(B κ) ≤ A_W`. -/
theorem oneGuess_empty_charge (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1))
    {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ)
    (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (hs : 1 ≤ sourceCount t (subHost hB σ lo hi E) w) :
    (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W).prob w emptyLabel *
        (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w ≤
      D.C * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B ^ D.c *
        decay 0 (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w) := by
  set s : ℝ := (sourceCount t (subHost hB σ lo hi E) w : ℝ) with hsdef
  set κ : ℝ := (baseCard hB σ lo hi : ℝ) with hκdef
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hκ : 0 ≤ κ := Nat.cast_nonneg _
  have hs' : 1 ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hlog : 0 ≤ ellog B ^ D.c :=
    pow_nonneg (zero_le_one.trans (one_le_ellog (Nat.cast_nonneg B))) _
  have hp := oneGuess_empty_le ht1 D L hB σ lo hi E hlh hhi hE W w hs
  have hv := D.pos t ht1 le_rfl N B hB σ lo hi E hlh hhi hE w hs
  have hcost : (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w ≤
      D.C * ellog B ^ D.c * Real.sqrt (B * κ) :=
    hv.trans (div_le_self (mul_nonneg (mul_nonneg D.C_pos.le hlog) (Real.sqrt_nonneg _))
      (Real.one_le_rpow hs' D.δ_pos.le))
  have hsp : (s + 1)⁻¹ ≤ decay 0 (gamma D.θ D.δ) s := by
    unfold decay
    rw [pow_zero, ← one_div]
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
    exact Real.rpow_le_self_of_one_le (by linarith) ((min_le_left _ _).trans
      ((alpha_le_quarter D.θ_nonneg).trans (by norm_num)))
  have hqua : Real.sqrt κ ≤ (κ * (κ + (W : ℝ))) ^ (1 / 4 : ℝ) := by
    calc Real.sqrt κ = (κ ^ 2) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ, Real.sqrt_eq_rpow]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _)
          (by nlinarith [mul_nonneg hκ (Nat.cast_nonneg W)]) (by norm_num)
  have ha := empty_charge_le D.θ hb hκ
    ((alpha_le_quarter D.θ_nonneg).trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
  rw [Real.rpow_neg_one] at ha
  have hA : (B : ℝ)⁻¹ * Real.sqrt (B * κ) ≤ allowanceCost D.θ B κ W :=
    ha.trans (mul_le_mul_of_nonneg_left hqua (by positivity))
  have h0 : 0 ≤ allowanceCost D.θ B κ W := by unfold allowanceCost; positivity
  have hc : 0 ≤ D.C * ellog B ^ D.c := mul_nonneg D.C_pos.le hlog
  calc _ ≤ (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W).prob w emptyLabel *
          (D.C * ellog B ^ D.c * Real.sqrt (B * κ)) :=
        mul_le_mul_of_nonneg_left hcost
          ((oneGuess D L ht1 hB σ lo hi E hlh hhi hE W).prob_nonneg _ _)
    _ ≤ (1 / (B * (s + 1))) * (D.C * ellog B ^ D.c * Real.sqrt (B * κ)) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg hc (Real.sqrt_nonneg _))
    _ = (D.C * ellog B ^ D.c) * ((B : ℝ)⁻¹ * Real.sqrt (B * κ)) * (s + 1)⁻¹ := by
        rw [one_div, mul_inv_rev]
        ring
    _ ≤ (D.C * ellog B ^ D.c) * allowanceCost D.θ B κ W * decay 0 (gamma D.θ D.δ) s :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA hc) hsp (by positivity) (mul_nonneg hc h0)
    _ = _ := by ring

end MonoidProduct.Jones.SourceSampling
