import MonoidProduct.Dyck.M2.EligibleListGeometry
import MonoidProduct.Infix.SeparatorValidity
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact inputwise validity factors for the concrete eligible separator

Endpoint labels are verified on their physical interval, including its idle
gap. ZERO uses one total low-count algorithm with a volume-sensitive load.
Invalid labels on erroneous branches retain the same verification charges.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix
attribute [local instance] Classical.propDecidable

/-- A specified signed gap keeps both physical endpoint symbols. -/
def SignedGap {n : ℕ} (x : Fin n → LazyLetter) (i j : Fin n) (a b : Bool) : Prop :=
  i < j ∧ x i = some a ∧ x j = some b ∧ ∀ t : Fin n, i < t → t < j → x t = none

/-- Universal local-symbol tests work for the full lazy alphabet. -/
theorem hasDual_allLazyPred {n : ℕ} (p : Fin n → LazyLetter → Bool) :
    HasDual (fun x : Fin n → LazyLetter => decide (∀ i, p i (x i) = true))
      (16 * Real.sqrt (n : ℝ)) := by
  have h := HasDual.postcomp (by positivity : 0 ≤ 8 * Real.sqrt (n : ℝ))
    (SuccessorSearch.hasDual_firstMarked (fun i a => !(p i a))) Option.isNone
  have he (x : Fin n → LazyLetter) :
      (SuccessorSearch.firstMarked (fun i a => !(p i a)) x).isNone =
        decide (∀ i, p i (x i) = true) := by
    apply Bool.eq_iff_iff.mpr
    simp [Option.isNone_iff_eq_none, SuccessorSearch.firstMarked_none]
  simpa only [he, show (2 : ℝ) * (8 * Real.sqrt (n : ℝ)) =
    16 * Real.sqrt (n : ℝ) by ring] using h

/-- The closed-gap all-symbol predicate, with independently specified endpoint signs. -/
def signedGapPred {n : ℕ} (i j : Fin n) (a b : Bool)
    (q : Fin (pairWidth i j)) (v : LazyLetter) : Bool :=
  if q.val = 0 then decide (v = some a)
  else if q.val + 1 = pairWidth i j then decide (v = some b) else decide (v = none)

/-- The interval test exactly matches signed physical gap validity. -/
theorem signedGapPred_iff {n : ℕ} (i j : Fin n) (hij : i < j) (a b : Bool)
    (x : Fin n → LazyLetter) :
    (∀ q, signedGapPred i j a b q (x (pairEmb i j hij q)) = true) ↔ SignedGap x i j a b := by
  have hlt : i.val < j.val := hij
  have hw : 0 < pairWidth i j := by dsimp [pairWidth]; omega
  constructor
  · intro h
    have hl := h ⟨0, hw⟩
    have hr := h ⟨j.val - i.val, by dsimp [pairWidth]; omega⟩
    have her : i.val + (j.val - i.val) = j.val := by omega
    have hd : j.val - i.val ≠ 0 := by omega
    refine ⟨hij, ?_, ?_, ?_⟩
    · simpa [signedGapPred, pairEmb] using hl
    · simpa [signedGapPred, pairEmb, pairWidth, her, hd] using hr
    · intro t hit htj
      have hti : i.val < t.val := hit
      have htj' : t.val < j.val := htj
      have het : i.val + (t.val - i.val) = t.val := by omega
      have hqt : t.val - i.val < pairWidth i j := by dsimp [pairWidth]; omega
      have hq := h ⟨t.val - i.val, hqt⟩
      have hnot0 : t.val - i.val ≠ 0 := by omega
      have hnotj : t.val - i.val + 1 ≠ pairWidth i j := by dsimp [pairWidth]; omega
      simpa [signedGapPred, pairEmb, hnot0, hnotj, het] using hq
  · rintro ⟨_, hi, hj, hg⟩ q
    by_cases hq0 : q.val = 0
    · simpa [signedGapPred, pairEmb, hq0] using hi
    · by_cases hqj : q.val + 1 = pairWidth i j
      · have he : i.val + q.val = j.val := by dsimp [pairWidth] at hqj; omega
        simpa [signedGapPred, pairEmb, hq0, hqj, he] using hj
      · have hq := q.isLt
        have hleft : i < pairEmb i j hij q := by change i.val < i.val + q.val; omega
        have hright : pairEmb i j hij q < j := by
          change i.val + q.val < j.val
          dsimp [pairWidth] at hq hqj
          omega
        simpa [signedGapPred, hq0, hqj] using hg _ hleft hright

/-- A signed gap has a total square-root-width dual on the original source word. -/
theorem hasDual_signedGap {n : ℕ} (i j : Fin n) (hij : i < j) (a b : Bool) :
    HasDual (fun x : Fin n → LazyLetter => decide (SignedGap x i j a b))
      (16 * Real.sqrt (pairWidth i j : ℝ)) := by
  have h := (hasDual_allLazyPred (signedGapPred i j a b)).pullback (pairEmb_injective i j hij)
  apply h.ofEq
  intro x
  simp only [pullbackFun, signedGapPred_iff]

/-- Finite and natural-coordinate formulations of a physical idle gap agree. -/
theorem signedGap_iff_consecutive {n : ℕ} (x : Fin n → LazyLetter) (i j : Fin n) (a b : Bool) :
    SignedGap x i j a b ↔
      ConsecutiveActive (extendWord x) i.val j.val ∧ x i = some a ∧ x j = some b := by
  constructor
  · rintro ⟨hij, hi, hj, hg⟩
    refine ⟨⟨hij, by simpa [hi], by simpa [hj], ?_⟩, hi, hj⟩
    intro t hit htj
    have htn : t < n := htj.trans j.isLt
    simpa [extendWord, htn] using hg ⟨t, htn⟩ hit htj
  · rintro ⟨hp, hi, hj⟩
    refine ⟨hp.1, hi, hj, ?_⟩
    intro t hit htj
    simpa using hp.2.2.2 t.val hit htj

/-- Opposite active signs are precisely the two possible signed-gap channels. -/
theorem oppositeGap_iff {n : ℕ} (x : Fin n → LazyLetter) (i j : Fin n) :
    ConsecutiveActive (extendWord x) i.val j.val ∧ x i ≠ x j ↔
      SignedGap x i j false true ∨ SignedGap x i j true false := by
  simp only [signedGap_iff_consecutive]
  constructor
  · rintro ⟨hp, hne⟩
    have hi : x i ≠ none := by simpa using hp.2.1
    have hj : x j ≠ none := by simpa using hp.2.2.1
    cases hxi : x i with
    | none => exact (hi hxi).elim
    | some a =>
      cases hxj : x j with
      | none => exact (hj hxj).elim
      | some b => cases a <;> cases b <;> simp_all
  · rintro (⟨hp, hi, hj⟩ | ⟨hp, hi, hj⟩) <;> exact ⟨hp, by simp [hi, hj]⟩

/-- Every signed pair label has the width-sensitive total validity dual. -/
theorem hasDual_eligiblePairValid {n : ℕ} (S : Finset ℕ) (M : ℕ)
    (i j : Fin n) (b : Bool) :
    HasDual (fun x : Fin n → LazyLetter => decide ((EligibleLabel.pair i j b).Valid S M x))
      (16 * Real.sqrt (pairWidth i j : ℝ)) := by
  classical
  by_cases h : i.val ∈ S ∧ i < j
  · exact (hasDual_signedGap i j h.2 b b).ofEq (fun x => by
      apply Bool.decide_congr
      simp only [EligibleLabel.Valid, h.1, true_and, SignedGap])
  · have hz (x : Fin n → LazyLetter) : (EligibleLabel.pair i j b).Valid S M x ↔ False := by
      simp only [EligibleLabel.Valid]
      tauto
    exact (hasDual_const (fun x y => by simp only [hz, decide_false])).mono (by positivity)

/-- An opposite-sign split checks its complete physical idle gap. -/
theorem hasDual_eligibleSplitValid {n : ℕ} (S : Finset ℕ) (M : ℕ) (i j : Fin n) :
    HasDual (fun x : Fin n → LazyLetter => decide ((EligibleLabel.split i j).Valid S M x))
      (64 * Real.sqrt (pairWidth i j : ℝ)) := by
  classical
  by_cases h : i.val ∈ S ∧ i < j
  · have hd := HasDual.combine₂ (fun a b : Bool => a || b)
      (by positivity) (by positivity) (hasDual_signedGap i j h.2 false true)
      (hasDual_signedGap i j h.2 true false)
    have he := hd.ofEq (g := fun x => decide ((EligibleLabel.split i j).Valid S M x)) (by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, EligibleLabel.Valid, h.1, true_and,
        oppositeGap_iff])
    convert he using 1 <;> ring
  · have hz (x : Fin n → LazyLetter) : (EligibleLabel.split i j).Valid S M x ↔ False := by
      simp only [EligibleLabel.Valid, ConsecutiveActive]
      tauto
    exact (hasDual_const (fun x y => by simp only [hz, decide_false])).mono (by positivity)

/-- Exact validity load, with ZERO retaining its inputwise physical volume. -/
noncomputable def eligibleValidityCost {n k : ℕ} (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) : EligibleLabel n → ℝ
  | .pair i j _ => 64 * Real.sqrt (pairWidth i j : ℝ)
  | .split i j => 64 * Real.sqrt (pairWidth i j : ℝ)
  | .zero => 57990461440 * Real.sqrt ((k : ℝ) + activeListVolume e x)
  | .fail => 0

/-- The whole eligible-label family has exact Gram factors with the stated
inputwise loads; no verifier is assumed as a separate oracle. -/
theorem exists_eligibleValidityGram {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : Function.Injective e) (p : EligibleLabel n) :
    ∃ G : Matrix (GramIdxOn (Fin n → LazyLetter) (Fin n))
        (GramIdxOn (Fin n → LazyLetter) (Fin n)) ℝ,
      G.PosSemidef ∧
      (∀ x y, gramROn id G x y =
        if decide (p.Valid (listMask e) 128 x) = decide (p.Valid (listMask e) 128 y) then 0 else 1) ∧
      ∀ b x, gramCostOn G b x ≤ eligibleValidityCost e x p := by
  classical
  cases p with
  | pair i j a =>
    obtain ⟨G, hG, hR, hC⟩ := MonoidProduct.Stock.PreparationOutput.exists_validityGram _
      (hasDual_eligiblePairValid (listMask e) 128 i j a)
    refine ⟨G, hG, hR, fun b x => (hC b x).trans ?_⟩
    dsimp [eligibleValidityCost]
    have := Real.sqrt_nonneg (pairWidth i j : ℝ)
    linarith
  | split i j =>
    exact MonoidProduct.Stock.PreparationOutput.exists_validityGram _
      (hasDual_eligibleSplitValid (listMask e) 128 i j)
  | zero =>
    obtain ⟨G, hG, hR, hC⟩ := exists_lowListZero_gram hk e
    refine ⟨G, hG, ?_, hC⟩
    intro x y
    have hxy := congrFun₂ hR x y
    have hsame (z : Fin n → LazyLetter) : lowListZero 128 e z =
        decide (EligibleLabel.zero.Valid (listMask e) 128 z) := by
      rw [lowListZero_eq_geometry 128 e he]
      apply Bool.decide_congr
      rfl
    simpa only [dualTargetOn_apply, hsame] using hxy
  | fail =>
    exact MonoidProduct.Stock.PreparationOutput.exists_validityGram _
      (hasDual_const (f := fun x : Fin n → LazyLetter =>
        decide ((EligibleLabel.fail (n := n)).Valid (listMask e) 128 x)) (fun _ _ => rfl))

end MonoidProduct.M2
