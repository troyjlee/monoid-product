/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.MinimalIdealIntervals

/-!
# Physical minimal-interval finder from a lower quotient oracle

Two cached geometric searches return both physical endpoints. The procedure
is finite on every outcome history. Correctness and cost depend only on the
explicit `BlockFamily` contract, not on a supplied event finder. Costs are
expected preparation costs; no fixed worst-case native query circuit is claimed.
-/

namespace MonoidProduct.Jones.QuotientSearch
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {S Q : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  {letter : S → Q}

/-- Finite half-open physical interval label, including both boundaries. -/
abbrev BoundaryPair (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- Search backward only after a valid public first-zero-prefix boundary. Bad
intermediate answers outside the host return NONE with no further queries. -/
noncomputable def finishFirst (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (b : Fin (n + 1)) :
    Preparation (Fin n) S (Option (BoundaryPair n)) :=
  if h : J.lo < b.val ∧ b.val ≤ J.hi then
    (cached F true depth J.lo b.val h.1 (h.2.trans hhi) 1).bind fun a =>
      Preparation.pure (some (a, b))
  else Preparation.pure none

/-- Actual first-minimal-interval search. Absence detection and both bisections
query the original physical word using the lower quotient's block products. -/
noncomputable def findFirst (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) : Preparation (Fin n) S (Option (BoundaryPair n)) :=
  if hJ : J.lo < J.hi then
    (F.block J hhi (depth + 2)).bind fun p =>
      if p = 0 then
        (cached F false depth J.lo J.hi hJ hhi 1).bind (finishFirst F J hhi depth)
      else Preparation.pure none
  else Preparation.pure none

/-- The exact canonical first interval; NONE means that no minimal zero interval
is present. This semantic specification is not consulted by the algorithm. -/
noncomputable def firstSpec {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S) :
    Option (BoundaryPair n) := by
  classical
  exact if hz : product letter x J = 0 then
    let a := (exists_first hz).choose
    let b := (exists_first hz).choose_spec.choose
    have h := (exists_first hz).choose_spec.choose_spec
    some (⟨a, by have := h.lt; have := h.hi_le; omega⟩,
      ⟨b, by have := h.hi_le; omega⟩)
  else none

/-- Any certified first interval is exactly the finite canonical output. -/
theorem firstSpec_of_first {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S)
    (e : BoundaryPair n) (he : First letter x J e.1.val e.2.val) :
    firstSpec (letter := letter) J hhi x = some e := by
  classical
  have hz : product letter x J = 0 := zero_of_contains he.lo_le he.lt.le he.hi_le he.zero
  unfold firstSpec
  rw [dite_eq_left hz]
  dsimp only
  have h := (exists_first hz).choose_spec.choose_spec
  have hu := h.unique he
  apply congrArg some
  exact Prod.ext (Fin.ext hu.1) (Fin.ext hu.2)

/-- Every canonical non-NONE output is a genuine first minimal interval. -/
theorem firstSpec_some {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S)
    (e : BoundaryPair n) (he : firstSpec (letter := letter) J hhi x = some e) :
    First letter x J e.1.val e.2.val := by
  classical
  unfold firstSpec at he
  split_ifs at he with hz
  · have h := (exists_first hz).choose_spec.choose_spec
    have hh := Option.some.inj he
    subst e
    exact h

/-- Canonical NONE is exactly nonzero quotient product, equivalently absence of
all contained minimal zero intervals by `zero_iff_contains_minimal`. -/
theorem firstSpec_none {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S) :
    firstSpec (letter := letter) J hhi x = none ↔ product letter x J ≠ 0 := by
  classical
  unfold firstSpec
  split_ifs <;> simp_all

/-- The suffix stage returns the correct pair with only its summable search error. -/
theorem finishFirst_correct (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) (e : BoundaryPair n)
    (he : First letter x J e.1.val e.2.val) :
    1 - 2 * (1/8:ℝ)^(depth + 3) ≤
      (finishFirst F J hhi depth e.2).prob x (some e) := by
  have ho := he.lt
  have hlo := he.lo_le
  have hhi' := he.hi_le
  have hg : J.lo < e.2.val ∧ e.2.val ≤ J.hi := by omega
  rw [finishFirst, dite_eq_left hg]
  have hc : (1 : Q) = product letter x ⟨e.2.val, e.2.val⟩ :=
    (product_empty _ _ _ le_rfl).symm
  have hs := cachedCore_suffix_correct F (e.2.val - J.lo) depth J.lo e.2.val hg.1
    (hg.2.trans hhi) 1 x e.2.val le_rfl hc e.1 he.suffix_threshold hlo ho (by omega)
  have hr : 1 - (0 : ℝ) ≤
      (Preparation.pure (some (e.1, e.2)) : Preparation (Fin n) S _).prob x (some e) := by
    simp [pure_prob]
  have h := bind_correct_of_label (cached F true depth J.lo e.2.val hg.1
    (hg.2.trans hhi) 1) (fun a => Preparation.pure (some (a, e.2))) x e.1 (some e)
    (by norm_num) hs hr
  simpa only [sub_zero] using h

/-- On every input with a first minimal interval, the physical finder returns
its exact boundaries with length-independent error. -/
theorem findFirst_correct_some (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) (e : BoundaryPair n)
    (he : First letter x J e.1.val e.2.val) :
    1 - 5 * (1/8:ℝ)^(depth + 3) ≤ (findFirst F J hhi depth).prob x (some e) := by
  have ho := he.lt
  have hlo := he.lo_le
  have hhi' := he.hi_le
  have hJ : J.lo < J.hi := by omega
  have hc : (1 : Q) = product letter x ⟨J.lo, J.lo⟩ :=
    (product_empty _ _ _ le_rfl).symm
  have hp := cachedCore_prefix_correct F (J.hi - J.lo) depth J.lo J.hi hJ hhi
    1 x J.lo le_rfl hc e.2 he.prefix_threshold (by omega) hhi' (by omega)
  have hs := finishFirst_correct F J hhi depth x e he
  have hboth := bind_correct_of_label (cached F false depth J.lo J.hi hJ hhi 1)
    (finishFirst F J hhi depth) x e.2 (some e) (by positivity) hp hs
  have hz : product letter x J = 0 := zero_of_contains hlo ho.le hhi' he.zero
  let cont := fun p : Q => if p = 0 then
    (cached F false depth J.lo J.hi hJ hhi 1).bind (finishFirst F J hhi depth)
    else Preparation.pure none
  have hcont : 1 - 4 * (1/8:ℝ)^(depth + 3) ≤ (cont 0).prob x (some e) := by
    simp only [cont, ite_eq_left rfl]
    linarith
  have hraw := F.correct J hhi (depth + 2) x
  rw [hz] at hraw
  have h := bind_correct_of_label (F.block J hhi (depth + 2)) cont x 0
    (some e) (by positivity) hraw hcont
  rw [findFirst, dite_eq_left hJ]
  change 1 - 5 * (1/8:ℝ)^(depth + 3) ≤ ((F.block J hhi (depth + 2)).bind cont).prob x (some e)
  simp only [Nat.add_assoc] at h
  linarith

/-- All-input correctness, including empty and reversed windows and true absence. -/
theorem findFirst_correct (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) :
    1 - 5 * (1/8:ℝ)^(depth + 3) ≤
      (findFirst F J hhi depth).prob x (firstSpec (letter := letter) J hhi x) := by
  classical
  cases hs : firstSpec (letter := letter) J hhi x with
  | some e =>
    exact findFirst_correct_some F J hhi depth x e (firstSpec_some J hhi x e hs)
  | none =>
    have hz := (firstSpec_none J hhi x).mp hs
    rw [findFirst]
    split
    next hJ =>
      let p := product letter x J
      let cont := fun v : Q => if v = 0 then
        (cached F false depth J.lo J.hi hJ hhi 1).bind (finishFirst F J hhi depth)
        else Preparation.pure none
      have hcont : 1 - (0:ℝ) ≤ (cont p).prob x none := by
        simp [cont, p, hz, pure_prob]
      have h := bind_correct_of_label (F.block J hhi (depth + 2)) cont x p none
        (by norm_num) (F.correct J hhi (depth + 2) x) hcont
      change 1 - 5 * (1/8:ℝ)^(depth + 3) ≤
        ((F.block J hhi (depth + 2)).bind cont).prob x none
      simp only [Nat.add_assoc, sub_zero] at h
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
      linarith
    next hJ =>
      rw [pure_prob, ite_eq_left rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth + 3)
      linarith

/-- The suffix stage has the root-span expected-cost bound for every
intermediate boundary, including an erroneous one. -/
theorem finishFirst_cost (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (b : Fin (n + 1)) (x : Fin n → S) :
    (finishFirst F J hhi depth b).cost x ≤
      16 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ) := by
  have hC := F.nonneg
  rw [finishFirst]
  split
  next hg =>
    have hc := cached_cost F true depth J.lo b.val hg.1 (hg.2.trans hhi) 1 x
    have hs : Real.sqrt ((b.val - J.lo : ℕ) : ℝ) ≤ Real.sqrt (J.length : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast
        (show b.val - J.lo ≤ J.length by dsimp [Window.length]; omega))
    have hh := hc.trans (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 16 * F.coefficient * (depth + 16) by positivity))
    have h := bind_cost_le _ _ x hh (fun a =>
      (show (Preparation.pure (some (a, b)) : Preparation (Fin n) S _).cost x ≤ 0 from le_rfl))
    simpa only [add_zero] using h
  next hg => change 0 ≤ _; positivity

/-- The finder has a physical root-span expected preparation-cost bound on
every input, including contributions from erroneous cache continuations. -/
theorem findFirst_cost (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) :
    (findFirst F J hhi depth).cost x ≤
      33 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ) := by
  have hC := F.nonneg
  rw [findFirst]
  split
  next hJ =>
    have hp := cached_cost F false depth J.lo J.hi hJ hhi 1 x
    have hboth := bind_cost_le _ _ x hp (fun b => finishFirst_cost F J hhi depth b x)
    have hcont : ∀ p : Q,
        (if p = 0 then
          (cached F false depth J.lo J.hi hJ hhi 1).bind (finishFirst F J hhi depth)
         else Preparation.pure none).cost x ≤
        32 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ) := by
      intro p
      split
      · dsimp only [Window.length] at hboth ⊢
        linarith
      · change 0 ≤ _; positivity
    have hc := bind_cost_le _ _ x (F.cost J hhi (depth + 2) x) hcont
    apply hc.trans
    push_cast
    have hd : (0:ℝ) ≤ depth := Nat.cast_nonneg _
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg (J.length : ℝ)),
      mul_nonneg hd (mul_nonneg hC (Real.sqrt_nonneg (J.length : ℝ)))]
  next hJ => change 0 ≤ _; positivity

/-- The finder retains exact physical Gram factors and label kernels with the
explicit all-input load bound. No event-coordinate oracle is introduced. -/
theorem findFirst_gram_data (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) :
    let P := findFirst F J hhi depth
    P.queryKernel.PosSemidef ∧ (∀ o, (P.labelKernel o).PosSemidef) ∧
    (∀ x, ∑ o, P.labelKernel o x x = 1) ∧
    (∀ x y, gramROn id P.queryKernel x y = 1 - ∑ o, P.labelKernel o x y) ∧
    (∀ side x, gramCostOn P.queryKernel side x ≤
      66 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ)) := by
  dsimp only
  obtain ⟨hG, hC, hn, hf, hl⟩ := (findFirst F J hhi depth).gram_data
  refine ⟨hG, hC, hn, hf, ?_⟩
  intro side x
  have h := (hl side x).trans
    (mul_le_mul_of_nonneg_left (findFirst_cost F J hhi depth x) (by norm_num))
  nlinarith

end MonoidProduct.Jones.QuotientSearch
