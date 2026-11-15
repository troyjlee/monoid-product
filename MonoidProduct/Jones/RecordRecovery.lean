/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.InitialQuotient
import QuantumQueryComplexity.Quantum.ReadAll

/-!
# Derivative-record recovery

Source: `jones.tex`, `lem:records`.  Fix `J_{k+2}` and a level `q` whose threshold
`p_q = k - 2q` is a possible rank.  A `Ladder k q` holds full-product preparation families for
the rank quotients `R_t = J_{k+2} / I_{k-2t}`, `t ≤ q`, on the hook–identity alphabet: the
same conditional interface as `RankFinder.RankProductFamily`.  `Ladder.ofUpper` builds a ladder
from supplied families for the levels `1, …, q` and the constructed level-zero family
`initialFamily`.

* `recoverRecord`: the record of a proposed closed hull `[a, b]` at level `t`.  At level zero it
  reads the letter at `a = b` (one physical query).  At level `t + 1` it finds the first and the
  last rank-minimal windows of `[a, b + 1)` for the threshold of level `t` (`findFirst`,
  `findLast` with `R_t`), recursively recovers their records, and applies `recordBridge`.  Every
  recursive range is guarded to lie inside `[a, b]`; malformed answers return `none`.
* `recoverRecord_correct`: on a genuine level-`t` event, the output is its record
  (`jonesRecord`) with error at most `(2^{t+1} - 2) (1/8)^{depth+2}`.
* `recoverRecord_cost`: on every input and every proposed hull, the expected cost is at most
  `(2^{t+1} - 1) (66 C (depth + 16) + 1) √(b + 1 - a)`, where `C` bounds the ladder's coefficients.
  The recursion makes at most `2^{t+1} - 1` record calls.
* `checkRecordLabel`: the total verifier of the label "`[a, b]` is a level-`q` event with actual
  product `v` and derivative record `ρ`": the actual-product label check of `R_q`
  (`checkProductLabel`), then record recovery and comparison.
* `checkRecordLabel_correct`, `checkRecordLabel_cost`: correct on every input and every label,
  with root-span cost.
* `recordLabelValid_hasDual`: **`lem:records`, total validity**: the label validity has an exact
  dual of cost `O_q(C √(b + 1 - a))`.

The product label and the record label are checked separately: the actual hull product alone need
not determine the record (`RecordsChecks`).  As in `RankQuotientFinder`, the ladder is an explicit
hypothesis for `t ≥ 1`; no inhabitant is constructed here.
-/

namespace MonoidProduct.Jones.RecordRecovery

open QuotientSearch RankFinder EventHierarchy
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {k q : ℕ}

/-- **Rank-quotient product families for the levels `0, …, q`** of `J_{k+2}` on the
hook–identity alphabet, with a common bound `coefficient` on their coefficients. -/
structure Ladder (k q : ℕ) where
  /-- The level-`q` threshold `k - 2q` is a possible rank. -/
  levelOK : 2 * q + k % 2 ≤ k
  /-- A common bound on the coefficients. -/
  coefficient : ℝ
  /-- The product family of `R_t = J_{k+2} / I_{k-2t}`. -/
  family : ∀ t (ht : t ≤ q), haveI := levelFact (k := k) (t := t) (by omega)
    RankProductFamily (w := k + 2) (p := k - 2 * t) (Diagram.hookLetter (k + 2))
  /-- Every coefficient is at most `coefficient`. -/
  coefficient_le : ∀ t (ht : t ≤ q), haveI := levelFact (k := k) (t := t) (by omega)
    (family t ht).coefficient ≤ coefficient

/-- The ladder's coefficient bound is nonnegative. -/
theorem Ladder.coefficient_nonneg (L : Ladder k q) : 0 ≤ L.coefficient := by
  have := levelFact (k := k) (t := 0) (by have := L.levelOK; omega)
  exact (L.family 0 (Nat.zero_le _)).nonneg.trans (L.coefficient_le 0 (Nat.zero_le _))

/-- **A ladder from the upper levels**: supplied families for the levels `1, …, q` and the
constructed level-zero family `initialFamily`. -/
noncomputable def Ladder.ofUpper (hq : 2 * q + k % 2 ≤ k) (C : ℝ)
    (family : ∀ t, 1 ≤ t → (ht : t ≤ q) → haveI := levelFact (k := k) (t := t) (by omega)
      RankProductFamily (w := k + 2) (p := k - 2 * t) (Diagram.hookLetter (k + 2)))
    (hC : ∀ t h1 (ht : t ≤ q), haveI := levelFact (k := k) (t := t) (by omega)
      (family t h1 ht).coefficient ≤ C) (hC0 : 4718593 ≤ C) : Ladder k q where
  levelOK := hq
  coefficient := C
  family t ht := match t, ht with
    | 0, _ => initialFamily k
    | t + 1, ht => family (t + 1) (by omega) ht
  coefficient_le t ht := by
    match t, ht with
    | 0, _ => exact hC0
    | t + 1, ht => exact hC (t + 1) (by omega) ht

/-- The quotient blocks of level `t`. -/
noncomputable def Ladder.blocks (L : Ladder k q) (t : ℕ) (ht : t ≤ q) :
    haveI := levelFact (k := k) (t := t) (by have := L.levelOK; omega)
    BlockFamily (Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2)) :=
  haveI := levelFact (k := k) (t := t) (by have := L.levelOK; omega)
  (L.family t ht).toBlocks

/-- One exact physical read of the letter at `i`, returned as its level-zero record. -/
noncomputable def readRecord {N : ℕ} (i : Fin N) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin (k + 1) × Fin (k + 1))) :=
  (Preparation.ofQAlg (readAllAlg (ι := Fin 1) (σ := Option (Fin (k + 1)))
    (fun r => ((r 0).bind id).map fun a => (a, a))) 1).pullback (fun _ => i)

/-- The read is exact on every input. -/
theorem readRecord_correct {N : ℕ} (i : Fin N) (w : Fin N → Option (Fin (k + 1))) :
    (readRecord i).prob w ((w i).map fun a => (a, a)) = 1 := by
  rw [readRecord, pullback_prob, ofQAlg_prob]
  have h := readAllAlg_prob (ι := Fin 1) (σ := Option (Fin (k + 1)))
    (fun r => ((r 0).bind id).map fun a => (a, a)) (fun _ => w i)
  simpa only [Fintype.card_fin, Option.bind_some, id, Function.comp_def] using h

/-- The read costs one query. -/
theorem readRecord_cost {N : ℕ} (i : Fin N) (w : Fin N → Option (Fin (k + 1))) :
    (readRecord (k := k) i).cost w = 1 := by
  simp [readRecord, Preparation.pullback, Preparation.ofQAlg]

/-- **Record recovery** for a proposed closed hull `[a, b]` at level `t`. -/
noncomputable def recoverRecord (L : Ladder k q) (depth : ℕ) {N : ℕ} :
    (t : ℕ) → t ≤ q → (a b : ℕ) → b < N →
      Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin (k + 1) × Fin (k + 1)))
  | 0, _, a, b, hb => if a = b then readRecord ⟨b, hb⟩ else Preparation.pure none
  | t + 1, ht, a, b, hb =>
    haveI := levelFact (k := k) (t := t) (by have := L.levelOK; omega)
    (findFirst (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth).bind fun o₁ =>
      (findLast (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth).bind fun o₂ =>
        match o₁, o₂ with
        | some e, some f =>
          if hg : a ≤ e.1.val ∧ e.1.val < e.2.val ∧ e.2.val ≤ b + 1 ∧
              a ≤ f.1.val ∧ f.1.val < f.2.val ∧ f.2.val ≤ b + 1 then
            (recoverRecord L depth t (by omega) e.1.val (e.2.val - 1) (by omega)).bind fun r₁ =>
              (recoverRecord L depth t (by omega) f.1.val (f.2.val - 1) (by omega)).bind fun r₂ =>
                Preparation.pure (match r₁, r₂ with
                  | some ρ, some σ => recordBridge ρ σ
                  | _, _ => none)
          else Preparation.pure none
        | _, _ => Preparation.pure none

/-- **`lem:records`, recovery**: on a genuine level-`t` event the recovered record is its
derivative record. -/
theorem recoverRecord_correct (L : Ladder k q) (depth : ℕ) {N : ℕ}
    (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (ht : t ≤ q) (a b : ℕ) (hb : b < N)
    (hh : (⟨a, b⟩ : Hull) ∈ jonesEvents w t) :
    1 - (2 ^ (t + 1) - 2) * (1 / 8 : ℝ) ^ (depth + 2) ≤
      (recoverRecord L depth t ht a b hb).prob w (jonesRecord w t ⟨a, b⟩) := by
  induction t generalizing a b with
  | zero =>
    have hab : a = b := by
      rw [jonesEvents_eq_level] at hh
      simp only [EventHierarchy.level, points, Finset.mem_image, pointHull] at hh
      obtain ⟨i, -, hi⟩ := hh
      have h1 := congrArg Hull.start hi
      have h2 := congrArg Hull.finish hi
      dsimp only at h1 h2
      omega
    subst hab
    have hz := jonesRecord_zero w ⟨a, hb⟩
    dsimp only at hz
    rw [recoverRecord, ite_eq_left rfl, hz, readRecord_correct]
    norm_num
  | succ t ih =>
    have hlev : 2 * t + k % 2 ≤ k := by have := L.levelOK; omega
    have := levelFact hlev
    obtain ⟨e, f, hcons, hes, hff, hfirst, hlast, ρ, σ, hρ, hσ, hrec⟩ :=
      firstSpec_lastSpec_of_mem_jonesEvents_succ w hlev hh hb
    obtain ⟨E, hE, hEv⟩ := Option.map_eq_some_iff.mp hfirst
    obtain ⟨F, hF, hFv⟩ := Option.map_eq_some_iff.mp hlast
    simp only [Prod.mk.injEq] at hEv hFv
    have hEs := RankFinder.firstSpec_sound (Diagram.hookLetter (k + 2)) ⟨a, b + 1⟩ hb w E hE
    have hFs := RankFinder.lastSpec_sound (Diagram.hookLetter (k + 2)) ⟨a, b + 1⟩ hb w F hF
    have hδ0 : 0 ≤ ((2 : ℝ) ^ (t + 1) - 2) * (1 / 8) ^ (depth + 2) := by
      have h2 : (2 : ℝ) ≤ 2 ^ (t + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_nonneg (sub_nonneg.mpr h2) (by positivity)
    have hF1 : 1 - 5 * (1 / 8 : ℝ) ^ (depth + 3) ≤
        (findFirst (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth).prob w (some E) := by
      have h := QuotientSearch.findFirst_correct (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth w
      rwa [hE] at h
    have hL1 : 1 - 5 * (1 / 8 : ℝ) ^ (depth + 3) ≤
        (findLast (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth).prob w (some F) := by
      have h := QuotientSearch.findLast_correct (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth w
      rwa [hF] at h
    have hg : a ≤ E.1.val ∧ E.1.val < E.2.val ∧ E.2.val ≤ b + 1 ∧
        a ≤ F.1.val ∧ F.1.val < F.2.val ∧ F.2.val ≤ b + 1 :=
      ⟨hEs.2.1, hEs.1.1, hEs.2.2.1, hFs.2.1, hFs.1.1, hFs.2.2.1⟩
    have heE : (⟨E.1.val, E.2.val - 1⟩ : Hull) = e := by
      ext <;> dsimp only <;> omega
    have hfF : (⟨F.1.val, F.2.val - 1⟩ : Hull) = f := by
      ext <;> dsimp only <;> omega
    have hR1 := ih (by omega) E.1.val (E.2.val - 1) (by omega) (by rw [heE]; exact hcons.1)
    have hR2 := ih (by omega) F.1.val (F.2.val - 1) (by omega) (by rw [hfF]; exact hcons.2.1)
    rw [heE, hρ] at hR1
    rw [hfF, hσ] at hR2
    rw [recoverRecord]
    refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w (some E) _
      (δ := 5 * (1 / 8 : ℝ) ^ (depth + 3) + 2 * ((2 ^ (t + 1) - 2) * (1 / 8) ^ (depth + 2)))
      (by positivity) hF1 ?_)
    · have hy : (0 : ℝ) ≤ (1 / 8) ^ (depth + 2) := by positivity
      have h3 : (1 / 8 : ℝ) ^ (depth + 3) = (1 / 8) ^ (depth + 2) / 8 := by
        rw [pow_succ]; ring
      have h4 : (2 : ℝ) ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by rw [pow_succ]; ring
      rw [h3, h4]
      linarith
    refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w (some F) _
      (δ := 2 * ((2 ^ (t + 1) - 2) * (1 / 8) ^ (depth + 2))) (by positivity) hL1 ?_)
    · linarith
    dsimp only
    rw [dite_eq_left hg]
    refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w (some ρ) _
      (δ := (2 ^ (t + 1) - 2) * (1 / 8) ^ (depth + 2)) hδ0 hR1 ?_)
    · linarith
    refine le_trans ?_
      (ColoredInversion.bind_correct_of_label _ _ w (some σ) _ (δ := 0) le_rfl hR2 ?_)
    · linarith
    rw [pure_prob, hrec]
    simp

/-- **`lem:records`, recovery cost**: on every input and every proposed hull, the expected cost
is at most `(2^{t+1} - 1) (66 C (depth + 16) + 1) √(b + 1 - a)`. -/
theorem recoverRecord_cost (L : Ladder k q) (depth : ℕ) {N : ℕ} (t : ℕ) (ht : t ≤ q)
    (a b : ℕ) (hb : b < N) (w : Fin N → Option (Fin (k + 1))) :
    (recoverRecord L depth t ht a b hb).cost w ≤
      (2 ^ (t + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
        Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
  have hC := L.coefficient_nonneg
  have hX0 : 0 ≤ 66 * L.coefficient * (depth + 16) + 1 := by positivity
  induction t generalizing a b with
  | zero =>
    rw [recoverRecord]
    split
    next hab =>
      subst hab
      rw [readRecord_cost, Nat.add_sub_cancel_left]
      norm_num
      positivity
    next =>
      change 0 ≤ _
      norm_num
      positivity
  | succ t ih =>
    have hlev : 2 * t + k % 2 ≤ k := by have := L.levelOK; omega
    have := levelFact hlev
    have hs0 : 0 ≤ Real.sqrt ((b + 1 - a : ℕ) : ℝ) := Real.sqrt_nonneg _
    have hP : (1 : ℝ) ≤ 2 ^ (t + 1) := one_le_pow₀ (by norm_num)
    have hcoef := L.coefficient_le t (by omega)
    have hfirst : (findFirst (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth).cost w ≤
        33 * L.coefficient * (depth + 16) * Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
      refine (QuotientSearch.findFirst_cost (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth w).trans ?_
      change 33 * (L.family t _).coefficient * (depth + 16) * _ ≤ _
      gcongr
      exact le_rfl
    have hlast : (findLast (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth).cost w ≤
        33 * L.coefficient * (depth + 16) * Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
      refine (QuotientSearch.findLast_cost (L.blocks t (by omega)) ⟨a, b + 1⟩ hb depth w).trans ?_
      change 33 * (L.family t _).coefficient * (depth + 16) * _ ≤ _
      gcongr
      exact le_rfl
    have hD : 0 ≤ 2 * ((2 ^ (t + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
        Real.sqrt ((b + 1 - a : ℕ) : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) hX0) hs0)
    rw [recoverRecord]
    refine (ColoredInversion.bind_cost_le _ _ w hfirst (fun o₁ => ?_)
      (D := 33 * L.coefficient * (depth + 16) * Real.sqrt ((b + 1 - a : ℕ) : ℝ) +
        2 * ((2 ^ (t + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
          Real.sqrt ((b + 1 - a : ℕ) : ℝ)))).trans ?_
    · refine (ColoredInversion.bind_cost_le _ _ w hlast (fun o₂ => ?_)).trans le_rfl
      rcases o₁ with _ | E <;> rcases o₂ with _ | F
      · exact hD
      · exact hD
      · exact hD
      dsimp only
      split
      next hg =>
        have hB : 0 ≤ (2 ^ (t + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) :=
          mul_nonneg (by linarith) hX0
        have hrec1 : (recoverRecord L depth t (by omega) E.1.val (E.2.val - 1)
            (by omega)).cost w ≤ (2 ^ (t + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
              Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
          refine (ih _ _ _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hB)
          exact_mod_cast (show E.2.val - 1 + 1 - E.1.val ≤ b + 1 - a by omega)
        have hrec2 : (recoverRecord L depth t (by omega) F.1.val (F.2.val - 1)
            (by omega)).cost w ≤ (2 ^ (t + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
              Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
          refine (ih _ _ _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hB)
          exact_mod_cast (show F.2.val - 1 + 1 - F.1.val ≤ b + 1 - a by omega)
        refine (ColoredInversion.bind_cost_le _ _ w hrec1 (fun r₁ => ?_)).trans (two_mul _).ge
        exact (ColoredInversion.bind_cost_le _ _ w hrec2 (fun r₂ => le_rfl) (D := 0)).trans
          (add_zero _).le
      next => exact hD
    · rw [show (2 : ℝ) ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) from pow_succ' _ _]
      linarith

/-- The label "`[a, b]` is a level-`q` event with actual product `v` and derivative record
`ρ`". -/
noncomputable def recordLabelValid (q : ℕ) (a b : ℕ) (v : Diagram (k + 2))
    (ρ : Fin (k + 1) × Fin (k + 1)) {N : ℕ} (w : Fin N → Option (Fin (k + 1))) : Bool :=
  decide ((⟨a, b⟩ : Hull) ∈ jonesEvents w q ∧ hookProd w a b = v ∧
    jonesRecord w q ⟨a, b⟩ = some ρ)

/-- **The total record-label verifier**: the actual-product label check of `R_q`, then record
recovery and comparison.  A reversed proposed hull (`b < a`) is rejected without queries. -/
noncomputable def checkRecordLabel (L : Ladder k q) (depth : ℕ) {N : ℕ} (a b : ℕ) (hb : b < N)
    (v : Diagram (k + 2)) (ρ : Fin (k + 1) × Fin (k + 1)) :
    Preparation (Fin N) (Option (Fin (k + 1))) Bool :=
  if hab : a ≤ b then
    haveI := levelFact (k := k) (t := q) L.levelOK
    (checkProductLabel (Diagram.rankProjection (k - 2 * q)) rankLift
        (Diagram.hookLetter (k + 2)) (L.blocks q le_rfl) ⟨a, by omega⟩ ⟨b + 1, by omega⟩ v
        depth).bind fun ok =>
      if ok then
        (recoverRecord L depth q le_rfl a b hb).bind fun r =>
          Preparation.pure (decide (r = some ρ))
      else Preparation.pure false
  else Preparation.pure false

/-- The verifier is correct on every input and every proposed label. -/
theorem checkRecordLabel_correct (L : Ladder k q) (depth : ℕ) {N : ℕ} (a b : ℕ) (hb : b < N)
    (v : Diagram (k + 2)) (ρ : Fin (k + 1) × Fin (k + 1)) (w : Fin N → Option (Fin (k + 1))) :
    1 - 4 * (1 / 8 : ℝ) ^ (depth + 1) - (2 ^ (q + 1) - 2) * (1 / 8 : ℝ) ^ (depth + 2) ≤
      (checkRecordLabel L depth a b hb v ρ).prob w (recordLabelValid q a b v ρ w) := by
  have hx0 : (0 : ℝ) ≤ 4 * (1 / 8) ^ (depth + 1) := by positivity
  have hδ0 : 0 ≤ ((2 : ℝ) ^ (q + 1) - 2) * (1 / 8) ^ (depth + 2) := by
    have h2 : (2 : ℝ) ≤ 2 ^ (q + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_nonneg (sub_nonneg.mpr h2) (by positivity)
  by_cases hab : a ≤ b
  · have := levelFact (k := k) (t := q) L.levelOK
    have hpv : productLabelValid (Diagram.rankProjection (k - 2 * q))
        (Diagram.hookLetter (k + 2)) (⟨a, by omega⟩ : Fin (N + 1)) ⟨b + 1, by omega⟩ v w =
        decide ((⟨a, b⟩ : Hull) ∈ jonesEvents w q ∧ hookProd w a b = v) := by
      rw [RankFinder.productLabelValid_eq]
      apply Bool.decide_congr
      rw [mem_jonesEvents_iff_rankMinimal w L.levelOK, hookProd_eq_winProd]
    have hcp := QuotientSearch.checkProductLabel_correct (Diagram.rankProjection (k - 2 * q))
      rankLift (Diagram.hookLetter (k + 2)) (L.blocks q le_rfl) ⟨a, by omega⟩ ⟨b + 1, by omega⟩
      v depth w
    rw [hpv] at hcp
    rw [checkRecordLabel, dite_eq_left hab]
    by_cases hP : (⟨a, b⟩ : Hull) ∈ jonesEvents w q ∧ hookProd w a b = v
    · rw [decide_eq_true hP] at hcp
      refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w true _
        (δ := (2 ^ (q + 1) - 2) * (1 / 8) ^ (depth + 2)) hδ0 hcp ?_)
      · exact le_rfl
      have hr := recoverRecord_correct L depth w q le_rfl a b hb hP.1
      refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w _ _ (δ := 0) le_rfl hr ?_)
      · linarith
      rw [pure_prob]
      simp [recordLabelValid, hP]
    · rw [decide_eq_false hP] at hcp
      refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w false _ (δ := 0) le_rfl
        hcp ?_)
      · linarith
      have hout : recordLabelValid q a b v ρ w = false := by
        simp only [recordLabelValid, decide_eq_false_iff_not]
        exact fun h => hP ⟨h.1, h.2.1⟩
      rw [hout]
      simp [pure_prob]
  · have hout : recordLabelValid q a b v ρ w = false := by
      simp only [recordLabelValid, decide_eq_false_iff_not]
      rintro ⟨hh, -⟩
      exact hab (eventLevel_valid (itemsOrdered_hookItems w) q _ hh)
    rw [checkRecordLabel, dite_eq_right hab, hout, pure_prob, ite_eq_left rfl]
    linarith

/-- The verifier's expected cost on every input and every proposed label. -/
theorem checkRecordLabel_cost (L : Ladder k q) (depth : ℕ) {N : ℕ} (a b : ℕ) (hb : b < N)
    (v : Diagram (k + 2)) (ρ : Fin (k + 1) × Fin (k + 1)) (w : Fin N → Option (Fin (k + 1))) :
    (checkRecordLabel L depth a b hb v ρ).cost w ≤
      ((4 * L.coefficient * (depth + 1) + 1) +
        (2 ^ (q + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1)) *
        Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
  have hC := L.coefficient_nonneg
  have hX0 : 0 ≤ 66 * L.coefficient * (depth + 16) + 1 := by positivity
  have hP : (1 : ℝ) ≤ 2 ^ (q + 1) := one_le_pow₀ (by norm_num)
  have hs0 : 0 ≤ Real.sqrt ((b + 1 - a : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hR : 0 ≤ (2 ^ (q + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
      Real.sqrt ((b + 1 - a : ℕ) : ℝ) := mul_nonneg (mul_nonneg (by linarith) hX0) hs0
  by_cases hab : a ≤ b
  · have := levelFact (k := k) (t := q) L.levelOK
    have hcp : (checkProductLabel (Diagram.rankProjection (k - 2 * q)) rankLift
        (Diagram.hookLetter (k + 2)) (L.blocks q le_rfl) ⟨a, by omega⟩ ⟨b + 1, by omega⟩ v
        depth).cost w ≤
        (4 * L.coefficient * (depth + 1) + 1) * Real.sqrt ((b + 1 - a : ℕ) : ℝ) := by
      refine (QuotientSearch.checkProductLabel_cost_root _ _ _ _ _ _ v depth w).trans ?_
      change (4 * (L.family q le_rfl).coefficient * (depth + 1) + 1) * _ ≤ _
      gcongr
      exact L.coefficient_le q le_rfl
    have hr := recoverRecord_cost L depth q le_rfl a b hb w
    rw [checkRecordLabel, dite_eq_left hab]
    refine (ColoredInversion.bind_cost_le _ _ w hcp (fun ok => ?_)
      (D := (2 ^ (q + 1) - 1) * (66 * L.coefficient * (depth + 16) + 1) *
        Real.sqrt ((b + 1 - a : ℕ) : ℝ))).trans (add_mul _ _ _).ge
    cases ok
    · exact hR
    · exact (ColoredInversion.bind_cost_le _ _ w hr (fun r => le_rfl) (D := 0)).trans
        (add_zero _).le
  · rw [checkRecordLabel, dite_eq_right hab]
    change 0 ≤ _
    exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by linarith) hX0)) hs0

/-- **`lem:records`, total validity**: the record-label validity of every proposed hull, product
and record has an exact dual of cost `O_q(C √(b + 1 - a))` (the verifier at depth `q + 2`). -/
theorem recordLabelValid_hasDual (L : Ladder k q) {N : ℕ} (a b : ℕ) (hb : b < N)
    (v : Diagram (k + 2)) (ρ : Fin (k + 1) × Fin (k + 1)) :
    HasDual (fun w : Fin N → Option (Fin (k + 1)) => recordLabelValid q a b v ρ w)
      (8 * ((4 * L.coefficient * (q + 3) + 1) +
        (2 ^ (q + 1) - 1) * (66 * L.coefficient * (q + 18) + 1)) *
        Real.sqrt ((b + 1 - a : ℕ) : ℝ)) := by
  have h := MonoidProduct.M2.hasDual_of_booleanPreparation (checkRecordLabel L (q + 2) a b hb v ρ)
    (fun w => recordLabelValid q a b v ρ w)
    (fun w => by
      refine le_trans ?_ (checkRecordLabel_correct L (q + 2) a b hb v ρ w)
      have h1 : (1 / 8 : ℝ) ^ (q + 2 + 1) ≤ (1 / 8) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ q * (1 / 8) ^ q ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (q + 1) * (1 / 8) ^ (q + 2 + 2) =
          2 * (1 / 8) ^ 4 * (2 ^ q * (1 / 8) ^ q) := by ring
      have h4 : (0 : ℝ) ≤ (1 / 8) ^ (q + 2 + 2) := by positivity
      nlinarith)
    (fun w => checkRecordLabel_cost L (q + 2) a b hb v ρ w)
  convert h using 1
  push_cast
  ring

end MonoidProduct.Jones.RecordRecovery
