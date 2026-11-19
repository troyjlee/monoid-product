/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.DenseHost
import MonoidProduct.Jones.QuotientExactValidity

/-!
# The transfer sampler on the dense host

`square-root-products-and-optimization.tex`, proof of `jt:sampler-transfer`: the one-allowance
construction of `js:one-guess` on the dense base of the host `[0, N - 1]` (scale `1`, `k = L`,
allowance `W = C_t L`), with the empty-source branch of `jt:sampler-transfer`.

Fix `J_{k+2}`, a level `t ≥ 1` with `p_{t+1} = k - 2(t+1)` a possible rank, the product families
of `R_0, …, R_t` (`Ladder k t`), the level-`t` eligible-event dual (`DenseHost.LevelDual`) and the
capped eligible finder (`DenseHost.EligibleFinder`).  On a word of `N ≥ 1` letters:

* **Count-scale estimation.**  Stage `i < M` (`M = ⌊log₂ N⌋ + 14`) draws a fresh public mask at
  block size `2^i`, answers NO without queries on an empty selected base, and otherwise runs the
  descending cascade of the native threshold detectors (`ThresholdDetector.DyadicDetectors`) built
  from the level-`t` dual of the thinned host, with negative allowance
  `W_i = C_F (k + W) / 2^i` (`js:count-detector`).  The first NO stops (`scaleEstimator`).
* **EMPTY** (a NO at block size `1`): compute the complete product of `R_t`; a nonzero value
  lifts uniquely and is returned as a complete-product terminal, zero returns FAIL.
* **Fresh isolation** after a stop at scale `2^i`, `0 < i < M`: a fresh mask at block size
  `B = 128 · 2^i` and allowance `W' = C_F (k + W) / B`; if the selected base is empty or larger
  than `W'`, FAIL.  Otherwise run the finder (error `1/4`); a returned hull `[a, b]` with
  `a < b` and `b - a ≤ W'` (the public span guard) has its actual product recovered from
  `R_t` (`recoverProduct`) and is returned as the pivot `[a, b + 1)` with that product.  Anything
  else is FAIL.  The successor of the source is not appended: the transfer label needs only the
  pivot and its product.

Labels (`Label k N`): `pivot a b p`, `terminal g`, or FAIL (`none`).  Their total validity
(`valid`): a pivot is valid when `[a, b)` is a minimal `I_{p_t}` interval with actual product `p`
(`productLabelValid`, `jf:quotient-bisection`); a terminal when its claimed quotient value is
nonzero and equals the complete quotient product (equivalent to having no ideal event and the
claimed complete product); FAIL is never valid.  The validity duals come from the `R_t` family:
cost `(64 C + 8) √(b - a)` for a pivot and `16 C √N` for a terminal (`vcost`).  `densePrep` is
the resulting `Transfer.TransferPrep`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.DenseSampler

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget QuotientSearch Transfer
open ScaleEstimation SourceIsolation RecordRecovery DenseHost RankFinder SamplerPurification
open scoped BigOperators

/-! ### Charges and masses of composed preparations -/

section Basics

variable {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

/-- The raw charge of a bind: the first cost plus the averaged charges of the continuations. -/
theorem rawCharge_bind (P : Preparation I S O) (Q : O → Preparation I S R)
    (c : R → (I → S) → ℝ) (x : I → S) :
    rawCharge (P.bind Q) c x = 2 * P.cost x + ∑ o, P.prob x o * rawCharge (Q o) c x := by
  unfold rawCharge
  rw [Preparation.bind_cost]
  simp_rw [Preparation.bind_prob, Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r o => P.prob x o * (Q o).prob x r * c r x)]
  simp_rw [mul_assoc]
  ring_nf

/-- The mass of an event under a bind. -/
theorem eventMass_bind (P : Preparation I S O) (Q : O → Preparation I S R)
    (ev : R → (I → S) → Bool) (x : I → S) :
    eventMass (P.bind Q) ev x = ∑ o, P.prob x o * eventMass (Q o) ev x := by
  unfold eventMass
  simp_rw [Preparation.bind_prob, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- The raw charge of a relabelled preparation. -/
theorem rawCharge_relabel (P : Preparation I S O) (f : O → R) (c : R → (I → S) → ℝ)
    (x : I → S) :
    rawCharge (P.relabel f) c x = 2 * P.cost x + ∑ o, P.prob x o * c (f o) x := by
  unfold rawCharge
  simp_rw [Preparation.relabel_prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_eq_single (f o)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- The mass of an event under a relabelled preparation. -/
theorem eventMass_relabel (P : Preparation I S O) (f : O → R) (ev : R → (I → S) → Bool)
    (x : I → S) :
    eventMass (P.relabel f) ev x = ∑ o, if ev (f o) x = true then P.prob x o else 0 := by
  unfold eventMass
  simp_rw [Preparation.relabel_prob]
  have h (r : R) : (if ev r x = true then ∑ o, if f o = r then P.prob x o else 0 else 0) =
      ∑ o, if f o = r then (if ev (f o) x = true then P.prob x o else 0) else 0 := by
    split_ifs with hr
    · exact Finset.sum_congr rfl fun o _ => by split_ifs with ho <;> simp_all
    · exact (Finset.sum_eq_zero fun o _ => by split_ifs with ho <;> simp_all).symm
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_eq_single (f o)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- The raw charge of a deterministic label is its verification charge. -/
theorem rawCharge_pure (o : O) (c : O → (I → S) → ℝ) (x : I → S) :
    rawCharge (Preparation.pure o : Preparation I S O) c x = c o x := by
  unfold rawCharge
  simp_rw [Preparation.pure_prob]
  simp [Preparation.pure]

/-- The mass of an event under a deterministic label. -/
theorem eventMass_pure (o : O) (ev : O → (I → S) → Bool) (x : I → S) :
    eventMass (Preparation.pure o : Preparation I S O) ev x = if ev o x = true then 1 else 0 := by
  unfold eventMass
  simp_rw [Preparation.pure_prob]
  rw [Finset.sum_eq_single o]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- A probability average of values at most `B` is at most `B`. -/
theorem sum_prob_mul_le (P : Preparation I S O) (x : I → S) (c : O → ℝ) {B : ℝ}
    (h : ∀ o, c o ≤ B) : ∑ o, P.prob x o * c o ≤ B := by
  calc ∑ o, P.prob x o * c o ≤ ∑ o, P.prob x o * B :=
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (P.prob_nonneg x o)
    _ = B := by rw [← Finset.sum_mul, Preparation.sum_prob, one_mul]

/-- The mass of an event is at least the probability of any label in it. -/
theorem prob_le_eventMass (P : Preparation I S O) (ev : O → (I → S) → Bool) (x : I → S)
    (o : O) (ho : ev o x = true) : P.prob x o ≤ eventMass P ev x := by
  unfold eventMass
  have h := Finset.single_le_sum (s := Finset.univ) (a := o)
    (f := fun r => if ev r x = true then P.prob x r else 0)
    (fun r _ => by split_ifs <;> first | exact P.prob_nonneg x r | exact le_rfl)
    (Finset.mem_univ o)
  simpa [ho] using h

/-- Event masses are monotone in the event. -/
theorem eventMass_mono (P : Preparation I S O) {ev ev' : O → (I → S) → Bool} (x : I → S)
    (h : ∀ o, ev o x = true → ev' o x = true) : eventMass P ev x ≤ eventMass P ev' x := by
  unfold eventMass
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases ho : ev o x = true
  · simp [ho, h o ho]
  · simp only [ho, Bool.false_eq_true, ite_false]
    split_ifs <;> first | exact P.prob_nonneg x o | exact le_rfl

end Basics

/-! ### Constants -/

/-- The detector error exponent: errors `(1/2)^6 / (R + 1)` at threshold `R`. -/
def errExp : ℕ := 6

/-- The isolation block factor: isolation after a stop at `2^i` thins at `128 · 2^i`. -/
def isoFactor : ℕ := 128

/-- The volume factor `C_F`. -/
noncomputable def volFactor : ℝ := 2 ^ 22

/-- The volume constant `C_t = t (t + 1) / 2` of `jg:outgoing`. -/
noncomputable def volConst (t : ℕ) : ℝ := (t * (t + 1) : ℕ) / 2

/-- `C_F (k + W)` for the dense host: `k = L`, `W = C_t L`, `L = N - 1`. -/
noncomputable def allowance (t N : ℕ) : ℝ := volFactor * (1 + volConst t) * ((N - 1 : ℕ) : ℝ)

/-- The negative allowance `W_i = C_F (k + W) / 2^i` of the detectors at stage `i`. -/
noncomputable def stageAllow (t N i : ℕ) : ℝ := allowance t N / 2 ^ i

/-- The isolation allowance `W' = C_F (k + W) / (128 · 2^i)` after a stop at `2^i`. -/
noncomputable def isoAllow (t N i : ℕ) : ℝ := allowance t N / (isoFactor * 2 ^ i)

/-- The number of scale stages. -/
def stages (N : ℕ) : ℕ := Nat.log 2 N + 14

/-- The number of detector thresholds `2^h`, `h < ⌊log₂ N⌋ + 1`. -/
def thresholds (N : ℕ) : ℕ := Nat.log 2 N + 1

/-- The isolation block size `128 · 2^i` is positive. -/
theorem isoBlock_pos (i : ℕ) : 0 < isoFactor * 2 ^ i := by
  unfold isoFactor
  positivity

/-! ### Labels -/

/-- Sampler labels: `none` is FAIL, `some (inl (a, b, p))` the pivot `[a, b)` with claimed
product `p`, `some (inr g)` the complete-product terminal `g`. -/
abbrev Label (k N : ℕ) := Option ((Fin (N + 1) × Fin (N + 1) × Diagram (k + 2)) ⊕ Diagram (k + 2))

variable {k t : ℕ}

section Sampler

variable [Fact ((k + 2) % 2 ≤ k - 2 * t)] [Fact (k - 2 * t < k + 2)]

/-- The rank quotient map of level `t`. -/
noncomputable abbrev ψ (k t : ℕ) : Diagram (k + 2) →* Diagram.RankQuotient (k + 2) (k - 2 * t) :=
  Diagram.rankProjection (k - 2 * t)

/-- The hook–identity letters. -/
noncomputable abbrev letter (k : ℕ) : Option (Fin (k + 1)) → Diagram (k + 2) :=
  Diagram.hookLetter (k + 2)

/-- The meaning of a label. -/
noncomputable def kind {N : ℕ} : Label k N → TransferLabel (Diagram (k + 2)) N
  | none => .terminal 1
  | some (Sum.inl (a, b, p)) => .pivot (a, b) p
  | some (Sum.inr g) => .terminal g

/-- The total validity of a label. -/
noncomputable def valid {N : ℕ} : Label k N → (Fin N → Option (Fin (k + 1))) → Bool
  | none => fun _ => false
  | some (Sum.inl (a, b, p)) => productLabelValid (ψ k t) (letter k) a b p
  | some (Sum.inr g) => fun x =>
      decide (ψ k t g ≠ 0 ∧ MonoidProduct.wordProd (ψ k t ∘ letter k) x = ψ k t g)

/-- The validity cost of a label: `C_R` is the coefficient of the `R_t` family. -/
noncomputable def vcost (CR : ℝ) {N : ℕ} : Label k N → ℝ
  | none => 0
  | some (Sum.inl (a, b, _)) => (64 * CR + 8) * Real.sqrt ((b.val - a.val : ℕ) : ℝ)
  | some (Sum.inr _) => 16 * CR * Real.sqrt N

/-- Valid labels are sound. -/
theorem valid_sound {N : ℕ} (o : Label k N) (x : Fin N → Option (Fin (k + 1)))
    (h : valid (t := t) o x = true) : (kind o).Sound (letter k) (ψ k t) x := by
  rcases o with _ | (⟨a, b, p⟩ | g)
  · simp [valid] at h
  · simpa [valid, kind, TransferLabel.Sound, productLabelValid] using h
  · simp only [valid, decide_eq_true_eq] at h
    obtain ⟨hg, hx⟩ := h
    change MonoidProduct.wordProd (letter k) x = g
    have hw : ψ k t (MonoidProduct.wordProd (letter k) x) = ψ k t g := by
      rw [map_wordProd]
      exact hx
    have h1 := rankLift.correct (MonoidProduct.wordProd (letter k) x) (by rw [hw]; exact hg)
    have h2 := rankLift.correct g hg
    rw [← h1, hw, h2]

/-- The validity of every label has an exact dual of load at most its validity load. -/
theorem valid_hasDual (L : Ladder k t) (htt : t ≤ t) {N : ℕ} (o : Label k N) :
    HasDual (valid (t := t) o) (vcost (L.family t htt).coefficient o) := by
  have hC := (L.family t htt).nonneg
  rcases o with _ | (⟨a, b, p⟩ | g)
  · exact hasDual_const fun _ _ => rfl
  · exact productLabelValid_hasDual (letter k) (L.family t htt) a b p
  · by_cases hg : ψ k t g = 0
    · refine (hasDual_const (f := valid (t := t) (some (Sum.inr g))) fun x y => ?_).mono
        (by simp only [vcost]; positivity)
      simp [valid, hg]
    · have h := outputValid_hasDual ((L.family t htt).trial N 1)
        (fun x => MonoidProduct.wordProd (ψ k t ∘ letter k) x)
        (fun x => by
          have := (L.family t htt).correct N 1 x
          norm_num at this ⊢
          linarith)
        (fun x => (L.family t htt).cost N 1 x) (ψ k t g)
      refine (h.ofEq fun x => ?_).mono (le_of_eq ?_)
      · simp [valid, outputValid, hg]
      · simp only [vcost]
        push_cast
        ring

/-! ### The count-scale detectors -/

variable (I : LevelDual k t)

/-- The thinned base size, at least one. -/
noncomputable def kappa {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) : ℝ :=
  max ((denseThin N hB σ).base.card : ℝ) 1

/-- The negative load factor `A₀ = C' B^θ (1 + log (B + 2))^c`, `C' = max C 1`. -/
noncomputable def negFactor (B : ℕ) : ℝ := max I.C 1 * (B : ℝ) ^ I.θ * ellog B ^ I.c

/-- The positive load factor `A₁ = C' (1 + log (B + 2))^c √(B κ)`, `C' = max C 1`. -/
noncomputable def posFactor {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) : ℝ :=
  max I.C 1 * ellog B ^ I.c * Real.sqrt (B * kappa hB σ)

/-- The count saving used by the detectors, `min (δ, 1/2)`. -/
noncomputable def saving : ℝ := min I.δ (1 / 2)

/-- The level-`t` dual of a thinned dense host has the `eq:invariant` loads with the factors
`negFactor`, `posFactor`, `kappa` and the saving `min (δ, 1/2)`. -/
theorem dyadic_exists {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ) (hW : 0 ≤ W) :
    Nonempty (DyadicDetectors (sourceCount (k := k) (N := N) t (denseThin N hB σ))
      (fun w => sourceVolume t (denseThin N hB σ) w) (negFactor I B) (posFactor I hB σ)
      (kappa hB σ) (saving I) W errExp 1) := by
  have hC1 : I.C ≤ max I.C 1 := le_max_left _ _
  have hC0 : 0 < max I.C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hκ1 : (1 : ℝ) ≤ kappa hB σ := le_max_right _ _
  have hκ : ((denseThin N hB σ).base.card : ℝ) ≤ kappa hB σ := le_max_left _ _
  have hell : 0 < ellog (B : ℝ) ^ I.c := pow_pos (lt_of_lt_of_le one_pos
    (one_le_ellog (Nat.cast_nonneg B))) _
  refine exists_dyadicDetectors (I.dual N B hB σ) _ ?_ ?_ (by linarith) hW
    (le_min I.δ_pos.le (by norm_num)) ?_ ?_ errExp 1
  · unfold negFactor
    have := Real.rpow_pos_of_pos hB0 I.θ
    positivity
  · unfold posFactor
    have : 0 < (B : ℝ) * kappa hB σ := by positivity
    have := Real.sqrt_pos.mpr this
    positivity
  · intro x hx
    refine (I.neg N B hB σ x hx).trans ?_
    unfold negFactor
    have hU : (0 : ℝ) ≤ sourceVolume t (denseThin N hB σ) x := by
      unfold sourceVolume
      positivity
    have hθ := Real.rpow_pos_of_pos hB0 I.θ
    gcongr
  · intro x hx
    refine (I.pos N B hB σ x hx).trans ?_
    unfold posFactor
    have hr : (1 : ℝ) ≤ sourceCount t (denseThin N hB σ) x := by exact_mod_cast hx
    have hpow : (sourceCount t (denseThin N hB σ) x : ℝ) ^ min I.δ (1 / 2) ≤
        (sourceCount t (denseThin N hB σ) x : ℝ) ^ I.δ :=
      Real.rpow_le_rpow_of_exponent_le hr (min_le_left _ _)
    have hp0 : 0 < (sourceCount t (denseThin N hB σ) x : ℝ) ^ min I.δ (1 / 2) :=
      Real.rpow_pos_of_pos (by linarith) _
    calc I.C * ellog (B : ℝ) ^ I.c * Real.sqrt (B * (denseThin N hB σ).base.card) /
          (sourceCount t (denseThin N hB σ) x : ℝ) ^ I.δ
        ≤ max I.C 1 * ellog (B : ℝ) ^ I.c * Real.sqrt (B * kappa hB σ) /
          (sourceCount t (denseThin N hB σ) x : ℝ) ^ I.δ := by
          gcongr
      _ ≤ max I.C 1 * ellog (B : ℝ) ^ I.c * Real.sqrt (B * kappa hB σ) /
          (sourceCount t (denseThin N hB σ) x : ℝ) ^ min I.δ (1 / 2) := by
          gcongr

/-- The native threshold detectors of stage `i` after mask `σ`. -/
noncomputable def detectors (N i : ℕ) (σ : Mask (denseBase N) (2 ^ i)) :
    DyadicDetectors (sourceCount (k := k) (N := N) t (denseThin N (Nat.two_pow_pos i) σ))
      (fun w => sourceVolume t (denseThin N (Nat.two_pow_pos i) σ) w) (negFactor I (2 ^ i))
      (posFactor I (Nat.two_pow_pos i) σ) (kappa (Nat.two_pow_pos i) σ) (saving I)
      (stageAllow t N i) errExp 1 :=
  Classical.choice (dyadic_exists I (Nat.two_pow_pos i) σ (stageAllow t N i) (by
    unfold stageAllow allowance volFactor volConst
    positivity))

/-- The thinned source count is the number of selected sources of the dense host. -/
theorem sourceCount_denseThin {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (x : Fin N → Option (Fin (k + 1))) :
    sourceCount t (denseThin N hB σ) x =
      (selectedSources ((denseNode N).sources x t) hB σ).card := by
  unfold sourceCount
  exact congrArg Finset.card (thin_sources x t (denseNode N) hB σ)

/-- False NO of the stage detectors: on a mask with at least `2^h` selected sources, the
detector at threshold `2^h` says NO with probability at most `(1/2)^6 / (2^h + 1)`. -/
theorem detectors_false_no (N i : ℕ) (σ : Mask (denseBase N) (2 ^ i))
    (x : Fin N → Option (Fin (k + 1))) (h : ℕ)
    (hh : 2 ^ h ≤ (selectedSources ((denseNode N).sources x t) (Nat.two_pow_pos i) σ).card) :
    (Preparation.ofTrial ((detectors I N i σ).trial h)).prob x none ≤
      (1 / 2 : ℝ) ^ errExp / ((2 : ℝ) ^ h + 1) ^ 1 := by
  rw [Preparation.ofTrial_prob]
  have := (detectors I N i σ).positive h x (by rw [sourceCount_denseThin]; exact hh)
  simpa [eligibleTargetError] using this

/-- False YES of the stage detectors: on a mask with no selected source and thinned volume at
most `W_i`, every detector says YES with probability at most `(1/2)^6 / (2^h + 1)`. -/
theorem detectors_false_yes (N i : ℕ) (σ : Mask (denseBase N) (2 ^ i))
    (x : Fin N → Option (Fin (k + 1))) (h : ℕ)
    (h0 : (selectedSources ((denseNode N).sources x t) (Nat.two_pow_pos i) σ).card = 0)
    (hU : sourceVolume t (denseThin N (Nat.two_pow_pos i) σ) x ≤ stageAllow t N i) :
    (Preparation.ofTrial ((detectors I N i σ).trial h)).prob x (some ()) ≤
      (1 / 2 : ℝ) ^ errExp / ((2 : ℝ) ^ h + 1) ^ 1 := by
  rw [Preparation.ofTrial_prob]
  have := (detectors I N i σ).negative h x (by rw [sourceCount_denseThin]; exact h0) hU
  simpa [eligibleTargetError] using this

/-- Count-scale estimation (`js:early-stop`): stages at block sizes `2^i`, `i < stages N`. -/
noncomputable def scale (N : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Fin (stages N + 1)) :=
  scaleEstimator (denseBase N) (stages N) (thresholds N)
    (fun i σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h))

/-- The profile exponent `ζ_t = min (1/4 - θ_t/2, δ_t/2)`. -/
noncomputable def zeta : ℝ := min (alpha I.θ) (I.δ / 2)

/-- `ζ_t > 0`. -/
theorem zeta_pos : 0 < zeta I :=
  lt_min (alpha_pos I.θ_lt) (by linarith [I.δ_pos])

/-! ### The branches -/

variable (L : Ladder k t)

/-- The `R_t` product family. -/
noncomputable abbrev family : RankProductFamily (w := k + 2) (p := k - 2 * t) (letter k) :=
  L.family t le_rfl

/-- EMPTY: the complete `R_t` product; a nonzero value lifts to a complete-product terminal. -/
noncomputable def emptyBranch (N : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Label k N) :=
  ((family L).trial N 1).relabel fun v =>
    if v = 0 then none else some (Sum.inr (rankLift.lift v))

/-- The span guard of an emitted hull `[a, b]`: `a < b` and `b - a ≤ W`. -/
def Guard {N : ℕ} (W : ℝ) (e : Fin N × Fin N) : Prop :=
  e.1.val < e.2.val ∧ ((e.2.val - e.1.val : ℕ) : ℝ) ≤ W

noncomputable instance {N : ℕ} (W : ℝ) (e : Fin N × Fin N) : Decidable (Guard W e) := by
  unfold Guard
  infer_instance

/-- The pivot `[a, b + 1)` of a hull `[a, b]` of the word, as boundaries. -/
def pivotPair {N : ℕ} (e : Fin N × Fin N) : BoundaryPair N :=
  (e.1.castSucc, e.2.succ)

/-- After the finder: a guarded hull `[a, b]` becomes the pivot `[a, b + 1)` with its recovered
actual product. -/
noncomputable def pivotOf (N : ℕ) (W : ℝ) :
    Option (Fin N × Fin N) → Preparation (Fin N) (Option (Fin (k + 1))) (Label k N)
  | none => Preparation.pure none
  | some e =>
    if Guard W e then
      (recoverProduct (ψ k t) rankLift (letter k) (family L).toBlocks (pivotPair e).1
        (pivotPair e).2 1).relabel fun p => some (Sum.inl ((pivotPair e).1, (pivotPair e).2, p))
    else Preparation.pure none

variable (F : EligibleFinder k t I.θ)

/-- Isolation after mask `σ` at block size `128 · 2^i`. -/
noncomputable def isoBranch (N i : ℕ) (σ : Mask (denseBase N) (isoFactor * 2 ^ i)) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Label k N) :=
  if 1 ≤ (denseThin N (isoBlock_pos i) σ).base.card ∧
      ((denseThin N (isoBlock_pos i) σ).base.card : ℝ) ≤ isoAllow t N i then
    (F.finder (1 / 4) N (isoFactor * 2 ^ i) (isoBlock_pos i) σ (isoAllow t N i)).bind
      (pivotOf L N (isoAllow t N i))
  else Preparation.pure none

/-- Fresh isolation after a stop at scale `2^i`. -/
noncomputable def isolation (N i : ℕ) : Preparation (Fin N) (Option (Fin (k + 1))) (Label k N) :=
  afterMask (denseBase N) (isoBlock_pos i) (isoBranch I L F N i)

/-- The branch after the scale label: EMPTY, isolation, or FAIL. -/
noncomputable def branch (N : ℕ) (i : Fin (stages N + 1)) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Label k N) :=
  if i.val = 0 then emptyBranch L N
  else if i.val < stages N then isolation I L F N i.val
  else Preparation.pure none

/-- **The transfer sampler on the dense host of length `N`.** -/
noncomputable def sampler (N : ℕ) : Preparation (Fin N) (Option (Fin (k + 1))) (Label k N) :=
  (scale I N).bind (branch I L F N)

/-- The validity duals, chosen. -/
noncomputable def validDual {N : ℕ} (o : Label k N) : BoolDual (valid (t := t) o) :=
  (BoolDual.ofHasDual (valid_hasDual L le_rfl o)).choose

/-- **The transfer preparation** of host length `N`. -/
noncomputable def densePrep (N : ℕ) :
    TransferPrep (letter k) (ψ k t) N where
  O := Label k N
  P := sampler I L F N
  valid := valid (t := t)
  kind := kind
  vload o _ := vcost (family L).coefficient o
  validDual := validDual L
  validDual_load o x := by
    exact (BoolDual.ofHasDual (valid_hasDual L le_rfl o)).choose_spec x
  sound := valid_sound

end Sampler

end MonoidProduct.Jones.DenseSampler
