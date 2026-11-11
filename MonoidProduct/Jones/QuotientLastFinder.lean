/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientFinder

/-!
# Last minimal intervals from the physical quotient oracle

The right-to-left search finds the last zero suffix. A forward search within
that suffix finds its first zero prefix. No commutativity or input reversal
is assumed: both cached searches multiply in the original physical order.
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

/-- A last minimal interval is the last zero suffix followed by its first
zero prefix. All bounds are half-open physical boundaries. -/
structure Last (letter : S → Q) {n : ℕ} (x : Fin n → S) (J : Window) (a b : ℕ) : Prop where
  lo_le : J.lo ≤ a
  lt : a < b
  hi_le : b ≤ J.hi
  zero : product letter x ⟨a, b⟩ = 0
  prefix_before : ∀ t, a ≤ t → t < b → product letter x ⟨a, t⟩ ≠ 0
  suffix_after : ∀ t, a < t → t ≤ J.hi → product letter x ⟨t, J.hi⟩ ≠ 0

/-- Exact threshold for the last zero suffix of the entire host. -/
theorem Last.suffix_threshold {n : ℕ} {x : Fin n → S} {J : Window} {a b : ℕ}
    (h : Last letter x J a b) (t : ℕ) :
    product letter x ⟨t, J.hi⟩ = 0 ↔ t ≤ a := by
  constructor
  · intro hz
    by_contra hn
    by_cases hb : t ≤ J.hi
    · exact h.suffix_after t (by omega) hb hz
    · exact one_ne_zero ((product_empty letter x ⟨t, J.hi⟩
        (by change J.hi ≤ t; omega)).symm.trans hz)
  · intro ht
    exact zero_of_contains ht h.lt.le h.hi_le h.zero

/-- Exact threshold for the first zero prefix after the last suffix boundary. -/
theorem Last.prefix_threshold {n : ℕ} {x : Fin n → S} {J : Window} {a b : ℕ}
    (h : Last letter x J a b) (t : ℕ) :
    product letter x ⟨a, t⟩ = 0 ↔ b ≤ t := by
  constructor
  · intro hz
    by_contra hn
    by_cases ha : a ≤ t
    · exact h.prefix_before t ha (by omega) hz
    · exact one_ne_zero ((product_empty letter x ⟨a, t⟩
        (by change t ≤ a; omega)).symm.trans hz)
  · intro ht
    exact zero_of_contains le_rfl h.lt.le ht h.zero

/-- Both endpoint deletions of a last interval are nonzero. -/
theorem Last.minimal {n : ℕ} {x : Fin n → S} {J : Window} {a b : ℕ}
    (h : Last letter x J a b) : Minimal letter x a b := by
  have hlt := h.lt
  have hhi := h.hi_le
  refine ⟨hlt, h.zero, ?_, h.prefix_before (b - 1) (by omega) (by omega)⟩
  intro hz
  exact h.suffix_after (a + 1) (by omega) (by omega)
    (zero_of_contains le_rfl (by omega) hhi hz)

/-- Every contained zero interval starts no later than the last one. -/
theorem Last.start_ge {n : ℕ} {x : Fin n → S} {J : Window} {a b c d : ℕ}
    (h : Last letter x J a b) (hcd : c ≤ d) (hd : d ≤ J.hi)
    (hz : product letter x ⟨c, d⟩ = 0) : c ≤ a :=
  (h.suffix_threshold c).mp (zero_of_contains le_rfl hcd hd hz)

/-- The last minimal interval is last in both endpoint orders, including
when different minimal intervals overlap. -/
theorem Last.finish_ge {n : ℕ} {x : Fin n → S} {J : Window} {a b c d : ℕ}
    (h : Last letter x J a b) (g : Minimal letter x c d) (hd : d ≤ J.hi) : d ≤ b := by
  have hca := h.start_ge g.lt.le hd g.zero
  by_contra hn
  exact g.proper_nonzero hca h.lt.le (by omega) (Or.inr (by omega)) h.zero

/-- The last minimal interval has a unique pair of physical boundaries. -/
theorem Last.unique {n : ℕ} {x : Fin n → S} {J : Window} {a b c d : ℕ}
    (h : Last letter x J a b) (g : Last letter x J c d) : a = c ∧ b = d := by
  have ha : a = c := Nat.le_antisymm (g.start_ge h.lt.le h.hi_le h.zero)
    (h.start_ge g.lt.le g.hi_le g.zero)
  subst c
  exact ⟨rfl, Nat.le_antisymm ((h.prefix_threshold d).mp g.zero)
    ((g.prefix_threshold b).mp h.zero)⟩

/-- Every zero window has a last minimal interval, constructed by finite
suffix maximization and prefix minimization. -/
theorem exists_last {n : ℕ} {x : Fin n → S} {J : Window}
    (hz : product letter x J = 0) : ∃ a b, Last letter x J a b := by
  classical
  have hlohi : J.lo < J.hi := by
    by_contra hn
    exact one_ne_zero ((product_empty letter x J (by omega)).symm.trans hz)
  let A := (Finset.range (J.hi + 1)).filter
    (fun a => product letter x ⟨a, J.hi⟩ = 0)
  have hloA : J.lo ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
  have hA : A.Nonempty := ⟨J.lo, hloA⟩
  let a := A.max' hA
  obtain ⟨har, haz⟩ := Finset.mem_filter.mp (Finset.max'_mem A hA)
  have ha : J.lo ≤ a := Finset.le_max' A J.lo hloA
  let hex : ∃ b, product letter x ⟨a, b⟩ = 0 := ⟨J.hi, haz⟩
  let b := Nat.find hex
  have hbz : product letter x ⟨a, b⟩ = 0 := Nat.find_spec hex
  have hbhi : b ≤ J.hi := Nat.find_min' hex haz
  have hab : a < b := by
    by_contra hn
    exact one_ne_zero ((product_empty letter x ⟨a, b⟩
      (by change b ≤ a; omega)).symm.trans hbz)
  refine ⟨a, b, ⟨ha, hab, hbhi, hbz, ?_, ?_⟩⟩
  · intro t _ ht
    exact Nat.find_min hex ht
  · intro t hat htb htz
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htz⟩
    have := Finset.le_max' A t htA
    omega

/-- Search forward from a valid last-zero-suffix boundary. Bad intermediate
answers outside the host return NONE without further queries. -/
noncomputable def finishLast (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (a : Fin (n + 1)) :
    Preparation (Fin n) S (Option (BoundaryPair n)) :=
  if h : J.lo ≤ a.val ∧ a.val < J.hi then
    (cached F false depth a.val J.hi h.2 hhi 1).bind fun b =>
      Preparation.pure (some (a, b))
  else Preparation.pure none

/-- Actual last-minimal-interval search. Absence detection and both bisections
query the original physical word using the lower quotient's block products. -/
noncomputable def findLast (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) : Preparation (Fin n) S (Option (BoundaryPair n)) :=
  if hJ : J.lo < J.hi then
    (F.block J hhi (depth + 2)).bind fun p =>
      if p = 0 then
        (cached F true depth J.lo J.hi hJ hhi 1).bind (finishLast F J hhi depth)
      else Preparation.pure none
  else Preparation.pure none

/-- The exact canonical last interval; NONE means that no minimal zero interval
is present. This semantic specification is not consulted by the algorithm. -/
noncomputable def lastSpec {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S) :
    Option (BoundaryPair n) := by
  classical
  exact if hz : product letter x J = 0 then
    let a := (exists_last hz).choose
    let b := (exists_last hz).choose_spec.choose
    have h := (exists_last hz).choose_spec.choose_spec
    some (⟨a, by have := h.lt; have := h.hi_le; omega⟩,
      ⟨b, by have := h.hi_le; omega⟩)
  else none

/-- Any certified last interval is exactly the finite canonical output. -/
theorem lastSpec_of_last {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S)
    (e : BoundaryPair n) (he : Last letter x J e.1.val e.2.val) :
    lastSpec (letter := letter) J hhi x = some e := by
  classical
  have hz : product letter x J = 0 := zero_of_contains he.lo_le he.lt.le he.hi_le he.zero
  unfold lastSpec
  rw [dite_eq_left hz]
  dsimp only
  have h := (exists_last hz).choose_spec.choose_spec
  have hu := h.unique he
  apply congrArg some
  exact Prod.ext (Fin.ext hu.1) (Fin.ext hu.2)

/-- Every canonical non-NONE output is a genuine last minimal interval. -/
theorem lastSpec_some {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S)
    (e : BoundaryPair n) (he : lastSpec (letter := letter) J hhi x = some e) :
    Last letter x J e.1.val e.2.val := by
  classical
  unfold lastSpec at he
  split_ifs at he with hz
  · have h := (exists_last hz).choose_spec.choose_spec
    have hh := Option.some.inj he
    subst e
    exact h

/-- Canonical NONE is exactly nonzero quotient product, equivalently absence of
all contained minimal zero intervals by `zero_iff_contains_minimal`. -/
theorem lastSpec_none {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S) :
    lastSpec (letter := letter) J hhi x = none ↔ product letter x J ≠ 0 := by
  classical
  unfold lastSpec
  split_ifs <;> simp_all

/-- The forward stage returns the exact last pair with summable search error. -/
theorem finishLast_correct (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) (e : BoundaryPair n)
    (he : Last letter x J e.1.val e.2.val) :
    1 - 2 * (1/8:ℝ)^(depth + 3) ≤
      (finishLast F J hhi depth e.1).prob x (some e) := by
  have ho := he.lt
  have hlo := he.lo_le
  have hhi' := he.hi_le
  have hg : J.lo ≤ e.1.val ∧ e.1.val < J.hi := by omega
  rw [finishLast, dite_eq_left hg]
  have hc : (1 : Q) = product letter x ⟨e.1.val, e.1.val⟩ :=
    (product_empty _ _ _ le_rfl).symm
  have hs := cachedCore_prefix_correct F (J.hi - e.1.val) depth e.1.val J.hi hg.2
    hhi 1 x e.1.val le_rfl hc e.2 he.prefix_threshold ho hhi' (by omega)
  have hr : 1 - (0 : ℝ) ≤
      (Preparation.pure (some (e.1, e.2)) : Preparation (Fin n) S _).prob x (some e) := by
    simp [pure_prob]
  have h := bind_correct_of_label (cached F false depth e.1.val J.hi hg.2 hhi 1)
    (fun b => Preparation.pure (some (e.1, b))) x e.2 (some e) (by norm_num) hs hr
  simpa only [sub_zero] using h

/-- On every input with a last minimal interval, the physical finder returns
its exact boundaries with length-independent error. -/
theorem findLast_correct_some (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) (e : BoundaryPair n)
    (he : Last letter x J e.1.val e.2.val) :
    1 - 5 * (1/8:ℝ)^(depth + 3) ≤ (findLast F J hhi depth).prob x (some e) := by
  have ho := he.lt
  have hlo := he.lo_le
  have hhi' := he.hi_le
  have hJ : J.lo < J.hi := by omega
  have hc : (1 : Q) = product letter x ⟨J.hi, J.hi⟩ :=
    (product_empty _ _ _ le_rfl).symm
  have hp := cachedCore_suffix_correct F (J.hi - J.lo) depth J.lo J.hi hJ hhi
    1 x J.hi le_rfl hc e.1 he.suffix_threshold hlo (by omega) (by omega)
  have hs := finishLast_correct F J hhi depth x e he
  have hboth := bind_correct_of_label (cached F true depth J.lo J.hi hJ hhi 1)
    (finishLast F J hhi depth) x e.1 (some e) (by positivity) hp hs
  have hz : product letter x J = 0 := zero_of_contains hlo ho.le hhi' he.zero
  let cont := fun p : Q => if p = 0 then
    (cached F true depth J.lo J.hi hJ hhi 1).bind (finishLast F J hhi depth)
    else Preparation.pure none
  have hcont : 1 - 4 * (1/8:ℝ)^(depth + 3) ≤ (cont 0).prob x (some e) := by
    simp only [cont, ite_eq_left rfl]
    linarith
  have hraw := F.correct J hhi (depth + 2) x
  rw [hz] at hraw
  have h := bind_correct_of_label (F.block J hhi (depth + 2)) cont x 0
    (some e) (by positivity) hraw hcont
  rw [findLast, dite_eq_left hJ]
  change 1 - 5 * (1/8:ℝ)^(depth + 3) ≤ ((F.block J hhi (depth + 2)).bind cont).prob x (some e)
  simp only [Nat.add_assoc] at h
  linarith

/-- All-input correctness, including empty and reversed windows and true absence. -/
theorem findLast_correct (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) :
    1 - 5 * (1/8:ℝ)^(depth + 3) ≤
      (findLast F J hhi depth).prob x (lastSpec (letter := letter) J hhi x) := by
  classical
  cases hs : lastSpec (letter := letter) J hhi x with
  | some e =>
    exact findLast_correct_some F J hhi depth x e (lastSpec_some J hhi x e hs)
  | none =>
    have hz := (lastSpec_none J hhi x).mp hs
    rw [findLast]
    split
    next hJ =>
      let p := product letter x J
      let cont := fun v : Q => if v = 0 then
        (cached F true depth J.lo J.hi hJ hhi 1).bind (finishLast F J hhi depth)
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

/-- The forward stage has a root-span expected-cost bound on every boundary. -/
theorem finishLast_cost (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (a : Fin (n + 1)) (x : Fin n → S) :
    (finishLast F J hhi depth a).cost x ≤
      16 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ) := by
  have hC := F.nonneg
  rw [finishLast]
  split
  next hg =>
    have hc := cached_cost F false depth a.val J.hi hg.2 hhi 1 x
    have hs : Real.sqrt ((J.hi - a.val : ℕ) : ℝ) ≤ Real.sqrt (J.length : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast
        (show J.hi - a.val ≤ J.length by dsimp [Window.length]; omega))
    have hh := hc.trans (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 16 * F.coefficient * (depth + 16) by positivity))
    have h := bind_cost_le _ _ x hh (fun b =>
      (show (Preparation.pure (some (a, b)) : Preparation (Fin n) S _).cost x ≤ 0 from le_rfl))
    simpa only [add_zero] using h
  next hg => change 0 ≤ _; positivity

/-- The finder has a physical root-span expected preparation-cost bound on
every input, including contributions from erroneous cache continuations. -/
theorem findLast_cost (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) :
    (findLast F J hhi depth).cost x ≤
      33 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ) := by
  have hC := F.nonneg
  rw [findLast]
  split
  next hJ =>
    have hp := cached_cost F true depth J.lo J.hi hJ hhi 1 x
    have hboth := bind_cost_le _ _ x hp (fun b => finishLast_cost F J hhi depth b x)
    have hcont : ∀ p : Q,
        (if p = 0 then
          (cached F true depth J.lo J.hi hJ hhi 1).bind (finishLast F J hhi depth)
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
theorem findLast_gram_data (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (depth : ℕ) :
    let P := findLast F J hhi depth
    P.queryKernel.PosSemidef ∧ (∀ o, (P.labelKernel o).PosSemidef) ∧
    (∀ x, ∑ o, P.labelKernel o x x = 1) ∧
    (∀ x y, gramROn id P.queryKernel x y = 1 - ∑ o, P.labelKernel o x y) ∧
    (∀ side x, gramCostOn P.queryKernel side x ≤
      66 * F.coefficient * (depth + 16) * Real.sqrt (J.length : ℝ)) := by
  dsimp only
  obtain ⟨hG, hC, hn, hf, hl⟩ := (findLast F J hhi depth).gram_data
  refine ⟨hG, hC, hn, hf, ?_⟩
  intro side x
  have h := (hl side x).trans
    (mul_le_mul_of_nonneg_left (findLast_cost F J hhi depth x) (by norm_num))
  nlinarith


end MonoidProduct.Jones.QuotientSearch
