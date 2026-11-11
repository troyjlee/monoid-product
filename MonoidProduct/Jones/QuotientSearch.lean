/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Aperiodic.EqProd
import MonoidProduct.Stock.ColoredPrefixGeometry
import MonoidProduct.Stock.ColoredPreparationTools

/-!
# Physical cached search in a finite quotient with zero

The only algorithmic hypothesis is `BlockFamily`: amplified quotient products
on the original physical input coordinates. The cache is multiplied in physical
order, including for zero divisors. Every cache state, including one reached
after an error, has a finite root-width expected preparation-cost bound. This is a retained-history
preparation and Gram construction, not a worst-case native-circuit bound.
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

set_option linter.unusedSectionVars false

variable {S Q : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q]

/-- Half-open physical window; reversed windows have length zero. -/
structure Window where
  lo : ℕ
  hi : ℕ

/-- Number of physical coordinates in a window. -/
def Window.length (J : Window) : ℕ := J.hi - J.lo

/-- Actual ordered product of a physical window, with identity padding. -/
def product (letter : S → Q) {n : ℕ} (x : Fin n → S) (J : Window) : Q :=
  winProd letter x J.lo J.hi

/-- Splitting a physical product preserves the order of factors. -/
theorem product_cut (letter : S → Q) {n : ℕ} (x : Fin n → S)
    (J : Window) (m : ℕ) (hm : J.lo ≤ m) (hm' : m ≤ J.hi) :
    product letter x J = product letter x ⟨J.lo, m⟩ * product letter x ⟨m, J.hi⟩ :=
  (rangeProd_split _ hm hm').symm

/-- Empty and reversed physical windows have identity product. -/
theorem product_empty (letter : S → Q) {n : ℕ} (x : Fin n → S)
    (J : Window) (h : J.hi ≤ J.lo) : product letter x J = 1 :=
  rangeProd_eq_one_of_le _ h

/-- Explicit lower-quotient oracle hypothesis. Its outcomes, cost and correctness
are stated on the original physical word, uniformly for every queried block. -/
structure BlockFamily (letter : S → Q) where
  coefficient : ℝ
  nonneg : 0 ≤ coefficient
  block : ∀ {n : ℕ} (J : Window), J.hi ≤ n → ℕ →
    Preparation (Fin n) S Q
  cost : ∀ {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S),
    (block J hhi depth).cost x ≤ coefficient * (depth + 1) * Real.sqrt (J.length : ℝ)
  correct : ∀ {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S),
    1 - (1/8:ℝ)^(depth + 1) ≤ (block J hhi depth).prob x (product letter x J)

variable {letter : S → Q}

/-- A verified full-product preparation family on words of each length. This
ordinary quotient oracle suffices; physical block access need not be assumed. -/
structure WordFamily (letter : S → Q) where
  coefficient : ℝ
  nonneg : 0 ≤ coefficient
  trial : (n depth : ℕ) → Preparation (Fin n) S Q
  cost : ∀ n depth x, (trial n depth).cost x ≤
    coefficient * (depth + 1) * Real.sqrt (n : ℝ)
  correct : ∀ n depth x, 1 - (1 / 8 : ℝ)^(depth + 1) ≤
    (trial n depth).prob x (wordProd letter x)

/-- Restrict the full-word oracle to an actual physical block, without any
additional cost or event-coordinate access. Reversed blocks return identity. -/
noncomputable def WordFamily.toBlocks (F : WordFamily letter) : BlockFamily letter where
  coefficient := F.coefficient
  nonneg := F.nonneg
  block {n} J hhi depth :=
    if h : J.lo ≤ J.hi then
      (F.trial J.length depth).pullback
        (winEmb J.lo J.length (by dsimp [Window.length]; omega))
    else Preparation.pure 1
  cost J hhi depth x := by
    split
    next h => exact F.cost J.length depth _
    next h =>
      change 0 ≤ _
      positivity [F.nonneg]
  correct J hhi depth x := by
    split
    next h =>
      rw [pullback_prob]
      have hc := F.correct J.length depth
        (x ∘ winEmb J.lo J.length (by dsimp [Window.length]; omega))
      have he : J.lo + J.length = J.hi := by dsimp [Window.length]; omega
      have hp := wordProd_winEmb letter x
        (show J.lo + J.length ≤ _ from by omega)
      have hp' : wordProd letter (x ∘ winEmb J.lo J.length _) = product letter x J :=
        hp.trans (congrArg (winProd letter x J.lo) he)
      rwa [hp'] at hc
    next h =>
      rw [product_empty letter x J (by omega), pure_prob]
      simp only [ite_true]
      have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (depth + 1)
      linarith

/-- The new half-block exposed in a left-to-right or right-to-left scan. -/
def halfWindow (right : Bool) (a m b : ℕ) : Window :=
  if right then ⟨m, b⟩ else ⟨a, m⟩

/-- Cache update respects the physical order of multiplication in either direction. -/
def merge (right : Bool) (cache half : Q) : Q :=
  if right then half * cache else cache * half

/-- Which side of a binary bracket contains the desired boundary. -/
def goLeft (right : Bool) (p : Q) : Bool :=
  if right then decide (p ≠ 0) else decide (p = 0)

/-- Concrete finite cached search. The redundant fuel permits structural recursion
without imposing any semantic assumption on errors or cached values. -/
noncomputable def cachedCore (F : BlockFamily letter) {n : ℕ} (right : Bool) :
    (fuel depth a b : ℕ) → a < b → b ≤ n → Q →
      Preparation (Fin n) S (Fin (n + 1))
  | 0, _, a, b, hab, hb, _ =>
    Preparation.pure ⟨if right then a else b, by cases right <;> simp <;> omega⟩
  | fuel + 1, depth, a, b, hab, hb, cache =>
    if ht : b ≤ a + 1 then
      Preparation.pure ⟨if right then a else b, by cases right <;> simp <;> omega⟩
    else
      let m := (a + b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      (F.block (halfWindow right a m b)
        (by cases right <;> simp [halfWindow] <;> omega) (depth + 2)).bind fun half =>
        let merged := merge right cache half
        if goLeft right merged then
          cachedCore F right fuel (depth + 1) a m hm.1 (hm.2.le.trans hb)
            (if right then merged else cache)
        else
          cachedCore F right fuel (depth + 1) m b hm.2 hb
            (if right then cache else merged)

/-- Cached boundary search with enough fuel for every possible physical branch. -/
noncomputable def cached (F : BlockFamily letter) {n : ℕ} (right : Bool) (depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : Q) :
    Preparation (Fin n) S (Fin (n + 1)) :=
  cachedCore F right (b - a) depth a b hab hb cache


/-- The left-to-right cached search returns the exact first zero prefix whenever
its input bracket surrounds that boundary and its initial cache is exact. -/
theorem cachedCore_prefix_correct (F : BlockFamily letter) {n : ℕ} (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : Q) (x : Fin n → S)
    (base : ℕ) (hbase : base ≤ a)
    (hc : cache = product letter x ⟨base, a⟩)
    (first : Fin (n + 1))
    (hf : ∀ t, product letter x ⟨base, t⟩ = 0 ↔ first.val ≤ t)
    (ha : a < first.val) (hfb : first.val ≤ b) (hw : b - a ≤ fuel + 1) :
    1 - 2 * (1/8:ℝ)^(depth + 3) ≤
      (cachedCore F false fuel depth a b hab hb cache).prob x first := by
  induction fuel generalizing depth a b cache with
  | zero =>
    have he : (⟨b, by omega⟩ : Fin (n + 1)) = first := Fin.ext (by change b=first.val; omega)
    simp only [cachedCore, Bool.false_eq_true, ite_false, ite_true, pure_prob, he]
    have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
    linarith
  | succ fuel ih =>
    rw [cachedCore]
    split
    next ht =>
      have he : (⟨b, by omega⟩ : Fin (n + 1)) = first := Fin.ext (by change b=first.val; omega)
      simp only [Bool.false_eq_true, ite_false, ite_true, pure_prob, he]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
      linarith
    next ht =>
      let m := (a + b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      let half := product letter x ⟨a, m⟩
      have hmerge : cache * half = product letter x ⟨base, m⟩ := by
        exact (product_cut letter _ ⟨base, m⟩ a hbase hm.1.le).symm ▸
          (congrArg (fun p => p * half) hc)
      let cont : Q → Preparation (Fin n) S (Fin (n + 1)) := fun p =>
        if cache * p = 0 then
          cachedCore F false fuel (depth + 1) a m hm.1 (hm.2.le.trans hb) cache
        else cachedCore F false fuel (depth + 1) m b hm.2 hb (cache * p)
      have hcont : 1 - 2 * (1/8:ℝ)^(depth + 4) ≤ (cont half).prob x first := by
        by_cases hz : cache * half = 0
        · have hfm : first.val ≤ m := (hf m).mp (hmerge ▸ hz)
          simpa only [cont, ite_eq_left hz, Nat.add_assoc] using
            ih (depth + 1) a m hm.1 (hm.2.le.trans hb) cache hbase hc ha hfm (by omega)
        · have hmf : m < first.val := by
            have hn : ¬ first.val ≤ m := fun h => hz (hmerge.trans ((hf m).mpr h))
            omega
          simpa only [cont, ite_eq_right hz, Nat.add_assoc] using
            ih (depth + 1) m b hm.2 hb (cache * half)
              (hbase.trans hm.1.le) hmerge hmf hfb (by omega)
      have hstep := bind_correct_of_label (F.block ⟨a, m⟩ (hm.2.le.trans hb) (depth + 2))
        cont x half first (by positivity) (F.correct _ _ _ x) hcont
      simp only [halfWindow, goLeft, merge, Bool.false_eq_true,
        ite_false, decide_eq_true_eq]
      change 1 - 2 * (1/8:ℝ)^(depth + 3) ≤
        ((F.block ⟨a, m⟩ (hm.2.le.trans hb) (depth + 2)).bind cont).prob x first
      have he : (1/8:ℝ)^(depth + 4) = (1/8:ℝ)^(depth + 3) * (1/8) := pow_succ _ _
      simp only [Nat.add_assoc] at hstep
      rw [he] at hstep
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
      linarith

/-- The right-to-left cached search returns the exact last zero suffix, preserving
multiplication order and charging only the newly exposed right half-block. -/
theorem cachedCore_suffix_correct (F : BlockFamily letter) {n : ℕ} (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : Q) (x : Fin n → S)
    (finish : ℕ) (hfinish : b ≤ finish)
    (hc : cache = product letter x ⟨b, finish⟩)
    (last : Fin (n + 1))
    (hf : ∀ t, product letter x ⟨t, finish⟩ = 0 ↔ t ≤ last.val)
    (ha : a ≤ last.val) (hfb : last.val < b) (hw : b - a ≤ fuel + 1) :
    1 - 2 * (1/8:ℝ)^(depth + 3) ≤
      (cachedCore F true fuel depth a b hab hb cache).prob x last := by
  induction fuel generalizing depth a b cache with
  | zero =>
    have he : (⟨a, by omega⟩ : Fin (n + 1)) = last := Fin.ext (by change a=last.val; omega)
    simp only [cachedCore, ite_true, pure_prob, he]
    have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
    linarith
  | succ fuel ih =>
    rw [cachedCore]
    split
    next ht =>
      have he : (⟨a, by omega⟩ : Fin (n + 1)) = last := Fin.ext (by change a=last.val; omega)
      simp only [ite_true, pure_prob, he]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
      linarith
    next ht =>
      let m := (a + b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      let half := product letter x ⟨m, b⟩
      have hmerge : half * cache = product letter x ⟨m, finish⟩ := by
        exact (congrArg (fun p => half * p) hc).trans
          (product_cut letter _ ⟨m, finish⟩ b hm.2.le hfinish).symm
      let cont : Q → Preparation (Fin n) S (Fin (n + 1)) := fun p =>
        if p * cache ≠ 0 then
          cachedCore F true fuel (depth + 1) a m hm.1 (hm.2.le.trans hb) (p * cache)
        else cachedCore F true fuel (depth + 1) m b hm.2 hb cache
      have hcont : 1 - 2 * (1/8:ℝ)^(depth + 4) ≤ (cont half).prob x last := by
        by_cases hn : half * cache ≠ 0
        · have hfm : last.val < m := by
            have hh : ¬ m ≤ last.val := fun h => hn (hmerge.trans ((hf m).mpr h))
            omega
          simpa only [cont, ite_eq_left hn, Nat.add_assoc] using
            ih (depth + 1) a m hm.1 (hm.2.le.trans hb)
            (half * cache) (hm.2.le.trans hfinish) hmerge ha hfm (by omega)
        · have hmf : m ≤ last.val := (hf m).mp (hmerge ▸ not_not.mp hn)
          simpa only [cont, ite_eq_right hn, Nat.add_assoc] using
            ih (depth + 1) m b hm.2 hb cache hfinish hc hmf hfb (by omega)
      have hstep := bind_correct_of_label (F.block ⟨m, b⟩ hb (depth + 2))
        cont x half last (by positivity) (F.correct _ _ _ x) hcont
      simp only [halfWindow, goLeft, merge, ite_true, decide_eq_true_eq]
      change 1 - 2 * (1/8:ℝ)^(depth + 3) ≤
        ((F.block ⟨m, b⟩ hb (depth + 2)).bind cont).prob x last
      have he : (1/8:ℝ)^(depth + 4) = (1/8:ℝ)^(depth + 3) * (1/8) := pow_succ _ _
      simp only [Nat.add_assoc] at hstep
      rw [he] at hstep
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
      linarith


/-- Either exposed half has at most the parent physical length. -/
theorem halfWindow_length_le (right : Bool) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    (halfWindow right a m b).length ≤ b - a := by
  cases right <;> simp [halfWindow, Window.length] <;> omega

/-- For every input and cache, including an erroneous cache, the continuation
has root-width expected preparation cost. This is not a pathwise query cap.
The depth multiplier pays for summable amplification, with no logarithmic loss. -/
theorem cachedCore_cost (F : BlockFamily letter) {n : ℕ} (right : Bool) (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : Q) (x : Fin n → S) :
    (cachedCore F right fuel depth a b hab hb cache).cost x ≤
      16 * F.coefficient * (depth + 16) * Real.sqrt ((b - a : ℕ) : ℝ) := by
  classical
  let C := F.coefficient
  have hC : 0 ≤ C := F.nonneg
  induction fuel generalizing depth a b cache with
  | zero => change 0 ≤ _; positivity
  | succ fuel ih =>
    rw [cachedCore]
    split
    next ht =>
      change 0 ≤ _; positivity
    next ht =>
      let m := (a + b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      have hcontract := prefix_midpoint_contract (a := a) (b := b) (by omega)
      have hleft : Real.sqrt ((m - a : ℕ) : ℝ) ≤ (7/8:ℝ) * Real.sqrt ((b - a : ℕ) : ℝ) :=
        sqrt_three_quarters_le hcontract.1
      have hright : Real.sqrt ((b - m : ℕ) : ℝ) ≤ (7/8:ℝ) * Real.sqrt ((b - a : ℕ) : ℝ) :=
        sqrt_three_quarters_le hcontract.2
      have hblockhi : (halfWindow right a m b).hi ≤ n := by
        cases right <;> simp [halfWindow] <;> omega
      have hstep : (F.block (halfWindow right a m b) hblockhi (depth + 2)).cost x ≤
          C * ((depth:ℝ) + 3) * Real.sqrt ((b - a:ℕ):ℝ) := by
        have hc := F.cost (halfWindow right a m b) hblockhi (depth + 2) x
        have hs := Real.sqrt_le_sqrt (show ((halfWindow right a m b).length:ℝ) ≤
            ((b - a:ℕ):ℝ) by exact_mod_cast halfWindow_length_le right hm.1.le hm.2.le)
        push_cast at hc
        have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ C * ((depth:ℝ) + 3) by positivity)
        dsimp [C] at hh
        nlinarith
      have hcont : ∀ half : Q,
          (if goLeft right (merge right cache half) then
            cachedCore F right fuel (depth + 1) a m hm.1 (hm.2.le.trans hb)
              (if right then merge right cache half else cache)
           else cachedCore F right fuel (depth + 1) m b hm.2 hb
              (if right then cache else merge right cache half)).cost x ≤
          16 * C * ((depth:ℝ) + 17) * (7/8) * Real.sqrt ((b - a:ℕ):ℝ) := by
        intro half
        split
        · have hc := ih (depth + 1) a m hm.1 (hm.2.le.trans hb)
            (if right then merge right cache half else cache)
          push_cast at hc
          have hs := mul_le_mul_of_nonneg_left hleft
            (show 0 ≤ 16 * C * ((depth:ℝ) + 17) by positivity)
          nlinarith
        · have hc := ih (depth + 1) m b hm.2 hb
            (if right then cache else merge right cache half)
          push_cast at hc
          have hs := mul_le_mul_of_nonneg_left hright
            (show 0 ≤ 16 * C * ((depth:ℝ) + 17) by positivity)
          nlinarith
      have hc := bind_cost_le _ _ x hstep hcont
      apply hc.trans
      change _ ≤ 16 * C * ((depth:ℝ) + 16) * Real.sqrt ((b - a:ℕ):ℝ)
      nlinarith [mul_nonneg hC (Real.sqrt_nonneg ((b - a:ℕ):ℝ)),
        mul_nonneg (Nat.cast_nonneg depth (α:=ℝ)) (mul_nonneg hC (Real.sqrt_nonneg ((b - a:ℕ):ℝ)))]

/-- Sufficient-fuel cached search retains the same expected-cost bound. -/
theorem cached_cost (F : BlockFamily letter) {n : ℕ} (right : Bool) (depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : Q) (x : Fin n → S) :
    (cached F right depth a b hab hb cache).cost x ≤
      16 * F.coefficient * (depth + 16) * Real.sqrt ((b - a:ℕ):ℝ) :=
  cachedCore_cost F right (b - a) depth a b hab hb cache x


/-- Every supported boundary lies in its public bracket, even if all quotient
answers are wrong. Prefix search excludes the left endpoint; suffix search
excludes the right endpoint. -/
theorem cachedCore_bounds (F : BlockFamily letter) {n : ℕ} (right : Bool)
    (fuel depth a b : ℕ) (hab : a < b) (hb : b ≤ n) (cache : Q)
    (x : Fin n → S) (z : Fin (n + 1))
    (hz : 0 < (cachedCore F right fuel depth a b hab hb cache).prob x z) :
    if right then a ≤ z.val ∧ z.val < b else a < z.val ∧ z.val ≤ b := by
  induction fuel generalizing depth a b cache with
  | zero =>
    have he := pure_support _ z x hz
    have hv := congrArg Fin.val he
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;> omega
  | succ fuel ih =>
    rw [cachedCore] at hz
    split at hz
    next ht =>
      have he := pure_support _ z x hz
      have hv := congrArg Fin.val he
      cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;> omega
    next ht =>
      obtain ⟨half, _, hcont⟩ := bind_support _ _ x z hz
      by_cases hleft : goLeft right (merge right cache half) = true
      · simp only [hleft, ite_true] at hcont
        have hh := ih (depth + 1) a ((a + b) / 2) _ _ _ hcont
        have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b :=
          prefix_midpoint_bounds (by omega)
        cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢ <;> omega
      · simp only [hleft] at hcont
        have hh := ih (depth + 1) ((a + b) / 2) b _ _ _ hcont
        have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b :=
          prefix_midpoint_bounds (by omega)
        cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢ <;> omega

end MonoidProduct.Jones.QuotientSearch
