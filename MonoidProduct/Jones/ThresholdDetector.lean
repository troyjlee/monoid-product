/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.ScaleEstimation
import MonoidProduct.Jones.SamplerBudget
import MonoidProduct.Dyck.M2.EligiblePromiseDetectorAccuracy

/-!
# Threshold detectors from a lower exact dual

The source sampler of the Jones manuscript (`lem:sampler`, "One volume allowance") and the
capped eligible finder (`lem:cappedfinder`) build fixed-cap promise detectors from the lower
exact dual of the existence of an eligible source:

> Restrict the unweighted total lower dual to negative inputs with `U_t(J,E') ≤ C_F(k+W)/B_0`
> and to all positive inputs with at least `R` selected sources. No positive volume condition
> is used. The opposite load bounds and global scaling give a fixed-cap promise detector.

Here the lower exact dual is a supplied finite oriented family `SourceDual r` for the predicate
`0 < r x`, on the original physical query coordinates. Its loads are hypotheses in the form of
`eq:invariant`: positives `A₁ / r ^ δ`, negatives `A₀ sqrt (k + U)`. It is not constructed here.

* `promise_hasDualOn`: restricted to the promise `R ≤ r ∨ (r = 0 ∧ U ≤ W)`, with positive loads
  at most `P` and negative loads at most `N`, the family balances to a promise dual of cost
  `sqrt (P N)`. For the thinned instance this is `eq:threshold` (`detector_scale_le`).
* `exists_promiseTrial`: adversary tightness and majority amplification turn it into a native
  capped quantum algorithm (`OTrial`, YES = `some ()`) with budget `16384 t (1 + sqrt (P N))`
  and error `(1/4) ^ t` on both sides of the promise.
* `exists_thresholdTrial`: with the `eq:invariant` loads and `t` the accuracy rounds, the error
  is `(1/2) ^ e / (R + 1) ^ a`, i.e. `η / (R + 1) ^ a` with `η = (1/2) ^ e`.
* `DyadicDetectors`: native detectors at every threshold `2 ^ h` with these budgets and errors.
  Their budgets are geometric, `K (h + 1) q ^ h` with `q = 2 ^ (-δ/2)`, once each threshold's
  balanced cost is at least one, so the native cascade has the deterministic cap
  `K / (1 - q) ^ 2` (`DyadicDetectors.native_cap`; `native_cap_add` holds unconditionally with an
  additive `16384 (e + a) N ^ 2`). They meet the cascade's false-NO, false-YES and expected-work
  hypotheses (`false_no`, `false_yes`, `cost_geometric`).
-/

namespace MonoidProduct.Jones.ThresholdDetector

open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped MonoidProduct.M2
open MonoidProduct.Jones.ThresholdCascade MonoidProduct.Jones.SamplerBudget
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- The existence of a source: the predicate decided by the detectors. -/
def hasSource (r : (I → S) → ℕ) (x : I → S) : Bool := decide (0 < r x)

/-- A finite oriented exact dual for the existence of a source `0 < r x`, on the original
physical query coordinates: the manuscript's unweighted total lower dual at the source level. -/
structure SourceDual (r : (I → S) → ℕ) where
  /-- The workspace of the vectors. -/
  dim : Type
  /-- The workspace is finite. -/
  [fintypeDim : Fintype dim]
  /-- The vector at each input and physical query coordinate. -/
  vec : (I → S) → I → dim → ℝ
  /-- Exact feasibility between every positive and every negative input. -/
  feasible : ∀ x y, 0 < r x → r y = 0 → filteredSum vec vec x y = 1

attribute [instance] SourceDual.fintypeDim

/-- The input load of a source dual on its physical query coordinates. -/
def SourceDual.load {r : (I → S) → ℕ} (F : SourceDual r) (x : I → S) : ℝ :=
  ∑ i, ∑ d, F.vec x i d * F.vec x i d

omit [DecidableEq I] [Fintype S] in
theorem SourceDual.load_nonneg {r : (I → S) → ℕ} (F : SourceDual r) (x : I → S) :
    0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The detector promise at threshold `R` and volume allowance `W`: at least `R` sources, with
no volume condition, or no source and volume at most `W`. -/
def Promise (r : (I → S) → ℕ) (U : (I → S) → ℝ) (R : ℕ) (W : ℝ) (x : I → S) : Prop :=
  R ≤ r x ∨ (r x = 0 ∧ U x ≤ W)

/-- Restriction to the promise and global reciprocal balancing: positive-promise loads at most
`P` and negative-promise loads at most `N` give a promise dual of cost `sqrt (P N)`. -/
theorem promise_hasDualOn {r : (I → S) → ℕ} (F : SourceDual r) (U : (I → S) → ℝ) {R : ℕ}
    (hR : 0 < R) {W P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hpos : ∀ x, R ≤ r x → F.load x ≤ P) (hneg : ∀ x, r x = 0 → U x ≤ W → F.load x ≤ N) :
    HasDualOn (fun x : {x : I → S // Promise r U R W x} => x.val)
      (fun x => hasSource r x.val) (Real.sqrt (P * N)) := by
  apply hasDualOn_of_oriented_pos
    (u := fun x i d => F.vec x.val i d) (v := fun x i d => F.vec x.val i d)
  · intro x y hx hy
    have hx' : 0 < r x.val := by simpa [hasSource] using hx
    have hy' : r y.val = 0 := by simpa [hasSource] using hy
    exact F.feasible x.val y.val hx' hy'
  · exact hP
  · exact hN
  · intro x hx
    have hx' : 0 < r x.val := by simpa [hasSource] using hx
    have hxR : R ≤ r x.val := by
      rcases x.property with h | h
      · exact h
      · omega
    exact hpos x.val hxR
  · intro x hx
    have hx' : r x.val = 0 := by simpa [hasSource] using hx
    have hxW : U x.val ≤ W := by
      rcases x.property with h | h
      · omega
      · exact h.2
    exact hneg x.val hx' hxW

/-- A native promise detector: an actual capped quantum algorithm whose budget is at most
`16384 t (1 + sqrt (P N))` on every input, with false NO on inputs with at least `R ≥ 1` sources
and false YES on inputs with no source and volume at most `W` both at most `(1/4) ^ t`. -/
theorem exists_promiseTrial {r : (I → S) → ℕ} (F : SourceDual r) (U : (I → S) → ℝ) {R : ℕ}
    (hR : 0 < R) {W P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hpos : ∀ x, R ≤ r x → F.load x ≤ P) (hneg : ∀ x, r x = 0 → U x ≤ W → F.load x ≤ N)
    (t : ℕ) :
    ∃ T : OTrial I S Unit, (T.q : ℝ) ≤ 16384 * t * (1 + Real.sqrt (P * N)) ∧
      (∀ x, R ≤ r x → T.pr x none ≤ (1 / 4 : ℝ) ^ t) ∧
      (∀ x, r x = 0 → U x ≤ W → T.pr x (some ()) ≤ (1 / 4 : ℝ) ^ t) := by
  obtain ⟨L, hL, P₀, hP₀⟩ := promise_hasDualOn F U hR hP hN hpos hneg
  obtain ⟨q₀, hq₀, hcost⟩ := exists_algorithm_of_dualPairOn_uniform P₀ hP₀
    (Real.sqrt_nonneg _)
  obtain ⟨Z, hZ, hdZ, A, hA⟩ := amplify (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) ≤ 1) hq₀ (2 * t)
  rw [eligible_amplification_error] at hA
  let T : OTrial I S Unit :=
    @OTrial.mk I S Unit _ _ _ _ _ Z hZ hdZ
      (QAlg.mapOut (fun b => if b then some () else none) A) (2 * t * q₀)
  have hpr : ∀ x b, T.pr x (if b then some () else none) = A.prob x (2 * t * q₀) b := by
    intro x b
    change (QAlg.mapOut _ A).prob x (2 * t * q₀) _ = _
    rw [QAlg.mapOut_prob, Fintype.sum_bool]
    cases b <;> simp
  have hsum : ∀ x, A.prob x (2 * t * q₀) true + A.prob x (2 * t * q₀) false = 1 := by
    intro x
    have h := A.sum_prob x (2 * t * q₀)
    rwa [Fintype.sum_bool] at h
  refine ⟨T, ?_, ?_, ?_⟩
  · change ((2 * t * q₀ : ℕ) : ℝ) ≤ _
    push_cast
    have h := mul_le_mul_of_nonneg_left hcost (show (0 : ℝ) ≤ 2 * t by positivity)
    dsimp [uniformExtractionConstant] at h
    nlinarith
  · intro x hx
    have hxs : hasSource r x = true := by
      simpa [hasSource] using lt_of_lt_of_le hR hx
    have h := hA ⟨x, Or.inl hx⟩
    change 1 - (1 / 4 : ℝ) ^ t ≤ A.prob x (2 * t * q₀) (hasSource r x) at h
    rw [hxs] at h
    have := hpr x false
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this]
    linarith [hsum x]
  · intro x hx hU
    have hxs : hasSource r x = false := by simpa [hasSource] using hx
    have h := hA ⟨x, Or.inr ⟨hx, hU⟩⟩
    change 1 - (1 / 4 : ℝ) ^ t ≤ A.prob x (2 * t * q₀) (hasSource r x) at h
    rw [hxs] at h
    have := hpr x true
    simp only [ite_true] at this
    rw [this]
    linarith [hsum x]

/-- The detector at threshold `R ≥ 1` from loads of the `eq:invariant` form, positives
`A₁ / r ^ δ` and negatives `A₀ sqrt (k + U)`: budget
`16384 · rounds · (1 + sqrt ((A₁ / R ^ δ) (A₀ sqrt (k + W))))` and error
`(1/2) ^ e / (R + 1) ^ a` on both sides of the promise. -/
theorem exists_thresholdTrial {r : (I → S) → ℕ} (F : SourceDual r) (U : (I → S) → ℝ)
    {A₀ A₁ k δ W : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hk : 0 < k) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hneg : ∀ x, r x = 0 → F.load x ≤ A₀ * Real.sqrt (k + U x))
    (hpos : ∀ x, 0 < r x → F.load x ≤ A₁ / (r x : ℝ) ^ δ) {R : ℕ} (hR : 0 < R) (e a : ℕ) :
    ∃ T : OTrial I S Unit,
      (T.q : ℝ) ≤ 16384 * eligibleAccuracyRounds e a R *
        (1 + Real.sqrt (A₁ / (R : ℝ) ^ δ * (A₀ * Real.sqrt (k + W)))) ∧
      (∀ x, R ≤ r x → T.pr x none ≤ eligibleTargetError e a R) ∧
      (∀ x, r x = 0 → U x ≤ W → T.pr x (some ()) ≤ eligibleTargetError e a R) := by
  have hRpos : (0 : ℝ) < (R : ℝ) ^ δ := Real.rpow_pos_of_pos (by exact_mod_cast hR) δ
  have hpos' : ∀ x, R ≤ r x → F.load x ≤ A₁ / (R : ℝ) ^ δ := by
    intro x hx
    refine (hpos x (lt_of_lt_of_le hR hx)).trans ?_
    apply div_le_div_of_nonneg_left hA₁.le hRpos
    exact Real.rpow_le_rpow (Nat.cast_nonneg R) (by exact_mod_cast hx) hδ
  have hneg' : ∀ x, r x = 0 → U x ≤ W → F.load x ≤ A₀ * Real.sqrt (k + W) := by
    intro x hx hU
    refine (hneg x hx).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hA₀.le
  have hP : 0 < A₁ / (R : ℝ) ^ δ := div_pos hA₁ hRpos
  have hN : 0 < A₀ * Real.sqrt (k + W) :=
    mul_pos hA₀ (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨T, hq, hT1, hT2⟩ :=
    exists_promiseTrial F U hR hP hN hpos' hneg' (eligibleAccuracyRounds e a R)
  have he := eligibleAccuracyRounds_error e a R
  exact ⟨T, hq, fun x hx => (hT1 x hx).trans he, fun x hx hU => (hT2 x hx hU).trans he⟩

/-- Native detectors at every dyadic threshold `2 ^ h`, with the budgets and errors of
`exists_thresholdTrial`. -/
structure DyadicDetectors (r : (I → S) → ℕ) (U : (I → S) → ℝ) (A₀ A₁ k δ W : ℝ) (e a : ℕ) where
  /-- The native detector at threshold `2 ^ h`. -/
  trial : ℕ → OTrial I S Unit
  /-- Its fixed query budget. -/
  budget : ∀ h, ((trial h).q : ℝ) ≤ 16384 * eligibleAccuracyRounds e a (2 ^ h) *
    (1 + Real.sqrt (A₁ / ((2 : ℝ) ^ h) ^ δ * (A₀ * Real.sqrt (k + W))))
  /-- False NO on inputs with at least `2 ^ h` sources, whatever their volume. -/
  positive : ∀ h x, 2 ^ h ≤ r x → (trial h).pr x none ≤ eligibleTargetError e a (2 ^ h)
  /-- False YES on inputs with no source and volume at most `W`. -/
  negative : ∀ h x, r x = 0 → U x ≤ W →
    (trial h).pr x (some ()) ≤ eligibleTargetError e a (2 ^ h)

/-- Every supplied lower dual with `eq:invariant` loads yields native dyadic detectors. -/
theorem exists_dyadicDetectors {r : (I → S) → ℕ} (F : SourceDual r) (U : (I → S) → ℝ)
    {A₀ A₁ k δ W : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hk : 0 < k) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hneg : ∀ x, r x = 0 → F.load x ≤ A₀ * Real.sqrt (k + U x))
    (hpos : ∀ x, 0 < r x → F.load x ≤ A₁ / (r x : ℝ) ^ δ) (e a : ℕ) :
    Nonempty (DyadicDetectors r U A₀ A₁ k δ W e a) := by
  have hT := fun h : ℕ => exists_thresholdTrial F U hA₀ hA₁ hk hW hδ hneg hpos
    (R := 2 ^ h) (by positivity) e a
  choose T hT1 hT2 hT3 using hT
  refine ⟨{ trial := T, budget := fun h => ?_, positive := hT2, negative := hT3 }⟩
  have h := hT1 h
  push_cast at h
  exact h

/-- The detector scale `K = 32768 (e + a) sqrt (A₁ A₀ sqrt (k + W))`. -/
noncomputable def detectorScale (A₀ A₁ k W : ℝ) (e a : ℕ) : ℝ :=
  32768 * (e + a : ℕ) * Real.sqrt (A₁ * (A₀ * Real.sqrt (k + W)))

/-- The balanced cost at the dyadic threshold `2 ^ h` factors through `q ^ h` with
`q = 2 ^ (-δ/2)`. -/
private theorem sqrt_dyadic (A B δ : ℝ) (h : ℕ) :
    Real.sqrt (A / ((2 : ℝ) ^ h) ^ δ * B) =
      Real.sqrt (A * B) * ((2 : ℝ) ^ (-(δ / 2))) ^ h := by
  set s : ℝ := ((2 : ℝ) ^ (-(δ / 2))) ^ h with hs
  have hs0 : 0 ≤ s := by positivity
  have hss : s * s = (((2 : ℝ) ^ h) ^ δ)⁻¹ := by
    rw [hs, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  rw [show A / ((2 : ℝ) ^ h) ^ δ * B = s * s * (A * B) by rw [hss]; ring,
    Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs0, mul_comm]

/-- The accuracy rounds at a dyadic threshold, as a real number. -/
private theorem rounds_dyadic_le (e a h : ℕ) :
    (eligibleAccuracyRounds e a (2 ^ h) : ℝ) ≤ ((e + a : ℕ) : ℝ) * ((h : ℝ) + 1) := by
  have hr := eligibleAccuracyRounds_dyadic e a h
  have hn : eligibleAccuracyRounds e a (2 ^ h) ≤ (e + a) * (h + 1) := by nlinarith
  exact_mod_cast hn

/-- `q = 2 ^ (-δ/2)` lies in `[0, 1)` for `δ > 0`. -/
private theorem ratio_lt_one {δ : ℝ} (hδ : 0 < δ) : (2 : ℝ) ^ (-(δ / 2)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

namespace DyadicDetectors

variable {r : (I → S) → ℕ} {U : (I → S) → ℝ} {A₀ A₁ k δ W : ℝ} {e a : ℕ}

/-- Each budget splits into the extraction constant and the geometric balanced cost. -/
private theorem budget_split (D : DyadicDetectors r U A₀ A₁ k δ W e a) (h : ℕ) :
    ((D.trial h).q : ℝ) ≤ 16384 * ((e + a : ℕ) : ℝ) * ((h : ℝ) + 1) +
      16384 * ((e + a : ℕ) : ℝ) * Real.sqrt (A₁ * (A₀ * Real.sqrt (k + W))) *
        (((h : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ h) := by
  have hb := D.budget h
  rw [sqrt_dyadic] at hb
  have hr := rounds_dyadic_le e a h
  have hZ : 0 ≤ 1 + Real.sqrt (A₁ * (A₀ * Real.sqrt (k + W))) * ((2 : ℝ) ^ (-(δ / 2))) ^ h := by
    positivity
  have hm := mul_le_mul_of_nonneg_right hr hZ
  linarith

/-- Geometric budgets: when the balanced cost at threshold `2 ^ h` is at least one, the
budget is at most `K (h + 1) q ^ h` with `q = 2 ^ (-δ/2)`. -/
theorem budget_geometric (D : DyadicDetectors r U A₀ A₁ k δ W e a) (h : ℕ)
    (hone : 1 ≤ A₁ / ((2 : ℝ) ^ h) ^ δ * (A₀ * Real.sqrt (k + W))) :
    ((D.trial h).q : ℝ) ≤
      detectorScale A₀ A₁ k W e a * ((h : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ h := by
  have hX : 1 ≤ Real.sqrt (A₁ * (A₀ * Real.sqrt (k + W))) * ((2 : ℝ) ^ (-(δ / 2))) ^ h := by
    rw [← sqrt_dyadic]
    exact Real.one_le_sqrt.mpr hone
  have hb := D.budget_split h
  have hn : (0 : ℝ) ≤ ((e + a : ℕ) : ℝ) * ((h : ℝ) + 1) := by positivity
  have hm := mul_le_mul_of_nonneg_left hX hn
  unfold detectorScale
  linarith

/-- Deterministic cap of the native cascade of the detectors: every execution on every input
makes at most `K / (1 - q) ^ 2` queries. -/
theorem native_cap (D : DyadicDetectors r U A₀ A₁ k δ W e a) (hδ : 0 < δ) (N : ℕ)
    (hone : ∀ h < N, 1 ≤ A₁ / ((2 : ℝ) ^ h) ^ δ * (A₀ * Real.sqrt (k + W))) :
    ((nativeCascade N D.trial).q : ℝ) ≤
      detectorScale A₀ A₁ k W e a / (1 - (2 : ℝ) ^ (-(δ / 2))) ^ 2 := by
  apply nativeCascade_cap N D.trial (by unfold detectorScale; positivity) (by positivity)
    (ratio_lt_one hδ)
  intro h hh
  exact D.budget_geometric h (hone h hh)

/-- Deterministic cap without any lower bound on the balanced costs: the extraction constant
adds `16384 (e + a) N ^ 2`. -/
theorem native_cap_add (D : DyadicDetectors r U A₀ A₁ k δ W e a) (hδ : 0 < δ) (N : ℕ) :
    ((nativeCascade N D.trial).q : ℝ) ≤
      detectorScale A₀ A₁ k W e a / (1 - (2 : ℝ) ^ (-(δ / 2))) ^ 2 +
        16384 * (e + a : ℕ) * (N : ℝ) ^ 2 := by
  have hsplit := fun h => D.budget_split h
  have hq1 := ratio_lt_one hδ
  unfold detectorScale
  set q : ℝ := (2 : ℝ) ^ (-(δ / 2)) with hq
  set c : ℝ := Real.sqrt (A₁ * (A₀ * Real.sqrt (k + W))) with hc
  set E : ℝ := ((e + a : ℕ) : ℝ) with hE
  have hq0 : 0 ≤ q := by positivity
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hgeo := threshold_arithmetic_geometric_sum_le q hq0 hq1 N
  have hlin : ∑ h ∈ Finset.range N, ((h : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by
    calc ∑ h ∈ Finset.range N, ((h : ℝ) + 1) ≤ ∑ _h ∈ Finset.range N, (N : ℝ) := by
          apply Finset.sum_le_sum
          intro h hh
          have : h + 1 ≤ N := Finset.mem_range.mp hh
          exact_mod_cast this
      _ = (N : ℝ) ^ 2 := by simp [sq]
  have ht : 0 ≤ 1 / (1 - q) ^ 2 := by positivity
  rw [nativeCascade_queries]
  push_cast
  calc ∑ h ∈ Finset.range N, ((D.trial h).q : ℝ)
      ≤ ∑ h ∈ Finset.range N,
          (16384 * E * ((h : ℝ) + 1) + 16384 * E * c * (((h : ℝ) + 1) * q ^ h)) :=
        Finset.sum_le_sum fun h _ => hsplit h
    _ = 16384 * E * ∑ h ∈ Finset.range N, ((h : ℝ) + 1) +
          16384 * E * c * ∑ h ∈ Finset.range N, ((h : ℝ) + 1) * q ^ h := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 16384 * E * (N : ℝ) ^ 2 + 16384 * E * c * (1 / (1 - q) ^ 2) := by gcongr
    _ ≤ _ := by
        rw [div_eq_mul_one_div (32768 * E * c)]
        nlinarith [mul_nonneg (mul_nonneg hE0 hc0) ht]

/-- False NO of the cascade on an input with `1 ≤ r < 2 ^ N` sources:
`2 ^ a (1/2) ^ e / (r + 1) ^ a`. -/
theorem false_no (D : DyadicDetectors r U A₀ A₁ k δ W e a) (N : ℕ) (x : I → S)
    (hx : 1 ≤ r x) (hxN : r x < 2 ^ N) :
    (cascade N (fun h => Preparation.ofTrial (D.trial h))).prob x none ≤
      2 ^ a * (1 / 2 : ℝ) ^ e / ((r x : ℝ) + 1) ^ a := by
  apply cascade_false_no N _ x hx hxN (by positivity) a
  intro h _ hh
  rw [Preparation.ofTrial_prob]
  have hp := D.positive h x hh
  unfold eligibleTargetError at hp
  push_cast at hp
  exact hp

/-- False YES of the cascade on an input with no source and volume at most `W`: `2 (1/2) ^ e`,
for `a ≥ 1`. -/
theorem false_yes (D : DyadicDetectors r U A₀ A₁ k δ W e a) (ha : 1 ≤ a) (N : ℕ) (x : I → S)
    (hx : r x = 0) (hU : U x ≤ W) :
    (cascade N (fun h => Preparation.ofTrial (D.trial h))).prob x (some ()) ≤
      2 * (1 / 2 : ℝ) ^ e := by
  apply cascade_false_yes N _ x (by positivity) ha
  intro h _
  rw [Preparation.ofTrial_prob]
  have hp := D.negative h x hx hU
  unfold eligibleTargetError at hp
  push_cast at hp
  exact hp

/-- Expected work of the cascade on an input with at least `2 ^ j` sources. -/
theorem cost_geometric (D : DyadicDetectors r U A₀ A₁ k δ W e a) (hδ : 0 < δ) (N : ℕ)
    (hone : ∀ h < N, 1 ≤ A₁ / ((2 : ℝ) ^ h) ^ δ * (A₀ * Real.sqrt (k + W)))
    (x : I → S) {j : ℕ} (hj : j < N) (hjx : 2 ^ j ≤ r x) :
    (cascade N (fun h => Preparation.ofTrial (D.trial h))).cost x ≤
      detectorScale A₀ A₁ k W e a * (((j : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ j +
        eligibleTargetError e a (2 ^ j)) / (1 - (2 : ℝ) ^ (-(δ / 2))) ^ 2 := by
  apply cascade_cost_geometric N _ x (by unfold detectorScale; positivity) (by positivity)
    (ratio_lt_one hδ) _ hj
  · rw [Preparation.ofTrial_prob]
    exact D.positive j x hjx
  · intro h hh
    exact D.budget_geometric h (hone h hh)

end DyadicDetectors

/-- `eq:threshold` for a thinned instance. If `b' ≤ c b B`, `k' ≤ c k / B` and
`k' + W' ≤ c (k + W) / B` with `c ≥ 1` and `0 ≤ θ ≤ 1/2`, the balanced cost of positive loads
`A sqrt (b' k') / R ^ δ` and negative loads `A b' ^ θ sqrt (k' + W')` is at most
`c A A_W B ^ (-α) R ^ (-δ/2)`. -/
theorem detector_scale_le {θ δ A c b B k W b' k' W' R : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hc : 1 ≤ c) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 < B) (hk : 0 < k) (hW : 0 ≤ W) (hR : 0 < R)
    (hb'0 : 0 ≤ b') (hk'0 : 0 ≤ k') (hb' : b' ≤ c * (b * B)) (hk' : k' ≤ c * (k / B))
    (hkW : k' + W' ≤ c * ((k + W) / B)) :
    Real.sqrt (A * Real.sqrt (b' * k') / R ^ δ * (A * b' ^ θ * Real.sqrt (k' + W'))) ≤
      c * A * allowanceCost θ b k W * B ^ (-alpha θ) * R ^ (-(δ / 2)) := by
  have hc0 : 0 < c := by linarith
  -- the three factor bounds
  have h1 : Real.sqrt (b' * k') ≤ c * Real.sqrt (b * k) := by
    have hbk : b' * k' ≤ c ^ 2 * (b * k) := by
      calc b' * k' ≤ (c * (b * B)) * (c * (k / B)) :=
            mul_le_mul hb' hk' hk'0 (by positivity)
        _ = c ^ 2 * (b * k) := by field_simp
    calc Real.sqrt (b' * k') ≤ Real.sqrt (c ^ 2 * (b * k)) := Real.sqrt_le_sqrt hbk
      _ = c * Real.sqrt (b * k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc0.le]
  have h2 : b' ^ θ ≤ c ^ θ * (b * B) ^ θ := by
    rw [← Real.mul_rpow hc0.le (by positivity)]
    exact Real.rpow_le_rpow hb'0 hb' hθ0
  have h3 : Real.sqrt (k' + W') ≤ Real.sqrt c * Real.sqrt ((k + W) / B) := by
    rw [← Real.sqrt_mul hc0.le]
    exact Real.sqrt_le_sqrt hkW
  have h4 : c ^ θ * Real.sqrt c ≤ c := by
    have hcs : c ^ θ ≤ Real.sqrt c := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hc hθ
    calc c ^ θ * Real.sqrt c ≤ Real.sqrt c * Real.sqrt c :=
          mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _)
      _ = c := Real.mul_self_sqrt hc0.le
  -- the product of the three factors
  have hP : Real.sqrt (b' * k') * b' ^ θ * Real.sqrt (k' + W') ≤
      c ^ 2 * ((b * B) ^ θ * Real.sqrt ((k + W) / B) * Real.sqrt (b * k)) := by
    calc Real.sqrt (b' * k') * b' ^ θ * Real.sqrt (k' + W')
        ≤ (c * Real.sqrt (b * k)) * (c ^ θ * (b * B) ^ θ) *
            (Real.sqrt c * Real.sqrt ((k + W) / B)) := by gcongr
      _ = c * (c ^ θ * Real.sqrt c) *
            ((b * B) ^ θ * Real.sqrt ((k + W) / B) * Real.sqrt (b * k)) := by ring
      _ ≤ c * c * ((b * B) ^ θ * Real.sqrt ((k + W) / B) * Real.sqrt (b * k)) := by gcongr
      _ = c ^ 2 * ((b * B) ^ θ * Real.sqrt ((k + W) / B) * Real.sqrt (b * k)) := by ring
  have hrad : A * Real.sqrt (b' * k') / R ^ δ * (A * b' ^ θ * Real.sqrt (k' + W')) ≤
      (c * A) ^ 2 *
        ((b * B) ^ θ * Real.sqrt ((k + W) / B) * (Real.sqrt (b * k) / R ^ δ)) := by
    calc A * Real.sqrt (b' * k') / R ^ δ * (A * b' ^ θ * Real.sqrt (k' + W'))
        = A ^ 2 / R ^ δ * (Real.sqrt (b' * k') * b' ^ θ * Real.sqrt (k' + W')) := by ring
      _ ≤ A ^ 2 / R ^ δ *
            (c ^ 2 * ((b * B) ^ θ * Real.sqrt ((k + W) / B) * Real.sqrt (b * k))) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (c * A) ^ 2 *
            ((b * B) ^ θ * Real.sqrt ((k + W) / B) * (Real.sqrt (b * k) / R ^ δ)) := by ring
  calc Real.sqrt (A * Real.sqrt (b' * k') / R ^ δ * (A * b' ^ θ * Real.sqrt (k' + W')))
      ≤ Real.sqrt ((c * A) ^ 2 *
          ((b * B) ^ θ * Real.sqrt ((k + W) / B) * (Real.sqrt (b * k) / R ^ δ))) :=
        Real.sqrt_le_sqrt hrad
    _ = c * A *
          Real.sqrt ((b * B) ^ θ * Real.sqrt ((k + W) / B) * (Real.sqrt (b * k) / R ^ δ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ = c * A * allowanceCost θ b k W * B ^ (-alpha θ) * R ^ (-(δ / 2)) := by
        rw [threshold_cost_eq hb hB hk hW hR]; ring

end MonoidProduct.Jones.ThresholdDetector
