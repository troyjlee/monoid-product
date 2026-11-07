import MonoidProduct.Dyck.M2.IsolatedResetPreparation
import MonoidProduct.Dyck.M2.ResetTerminalPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # The complete concrete stratified reset preparation

The first scale's NO uses a total bounded-reset terminal solver. Every later
finite stopping scale invokes a fresh isolation finder. Exhaustion returns
failure. All branches use only the original physical source oracle.
-/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped

/-- Report the total terminal preparation's purported product in the final output alphabet. -/
noncomputable def terminalResetPreparation (M : ℕ) {n : ℕ} :
    Preparation (Fin n) LazyLetter (ResetOutput n) :=
  (terminalPreparation M).relabel (Option.map Sum.inr)

/-- Every truly bounded-reset input has a high-probability valid terminal progress output. -/
theorem terminalResetPreparation_good (M : ℕ) {n : ℕ} (x : M2Word n)
    (hm : resetCount x < M) :
    (15 / 16 : ℝ) ≤ prepEventMass (terminalResetPreparation M) x
      (fun p => resetOutputValid M x p ∧ ResetProgress M x p) := by
  rw [terminalResetPreparation, prepEventMass_relabel]
  have h := prepEventMass_ge_label (terminalPreparation M) x
    (fun p => resetOutputValid M x (Option.map Sum.inr p) ∧
      ResetProgress M x (Option.map Sum.inr p)) (some (lazyProduct n x))
    (by exact ⟨⟨hm, rfl⟩, trivial⟩)
  have hs := terminalPreparation_small_success M x hm
  norm_num at hs
  exact hs.trans h

/-- The actual continuation for each finite scale-estimation label. -/
noncomputable def rootResetBranch (F : StratifiedDetectorFamily) {n : ℕ} (hn : 0 < n)
    (i : Fin (scaleScheduleLength n + 1)) : Preparation (Fin n) LazyLetter (ResetOutput n) :=
  if i.val = 0 then terminalResetPreparation 512
  else if i.val < scaleScheduleLength n then isolatedResetPreparation hn (Nat.two_pow_pos i.val)
  else Preparation.pure none

/-- The complete finite physical-query preparation before exact validity purification. -/
noncomputable def rootResetPreparation (F : StratifiedDetectorFamily) {n : ℕ} (hn : 0 < n) :
    Preparation (Fin n) LazyLetter (ResetOutput n) :=
  (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).bind (rootResetBranch F hn)

/-- Every good scale, including a correct small-count initial terminal branch,
gives a fixed conditional valid-progress probability. -/
theorem rootResetBranch_good (F : StratifiedDetectorFamily) {n : ℕ} (hn : 0 < n)
    (x : M2Word n) (i : Fin (scaleScheduleLength n + 1)) (hi : GoodScale (resetCount x) i) :
    (1 / 4000000 : ℝ) ≤ prepEventMass (rootResetBranch F hn i) x
      (fun p => resetOutputValid 512 x p ∧ ResetProgress 512 x p) := by
  by_cases hz : i.val = 0
  · rw [rootResetBranch, ite_eq_left hz]
    have hm : resetCount x < 512 := by
      have h := hi.2.1
      rw [hz] at h
      norm_num at h
      have hh : (resetCount x : ℝ) < 256 := by linarith
      have : resetCount x < 256 := by exact_mod_cast hh
      omega
    have h := terminalResetPreparation_good 512 x hm
    linarith
  · rw [rootResetBranch, ite_eq_right hz, ite_eq_left hi.1]
    exact isolatedResetPreparation_good hn (Nat.two_pow_pos i.val) 512 x hi.2.1 hi.2.2

/-- On positive-reset inputs, the complete actual preparation has a constant
valid, balanced output probability with no advice about the reset count. -/
theorem rootResetPreparation_good_positive (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (x : M2Word n) (hm : 0 < resetCount x) :
    (1 / 8000000 : ℝ) ≤ prepEventMass (rootResetPreparation F hn) x
      (fun p => resetOutputValid 512 x p ∧ ResetProgress 512 x p) := by
  have hs := stratifiedScalePreparation_good F hn x hm
  have hb := prepEventMass_bind_lower_on
    (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)) (rootResetBranch F hn) x
    (GoodScale (resetCount x))
    (fun p => resetOutputValid 512 x p ∧ ResetProgress 512 x p)
    (by norm_num : (0 : ℝ) ≤ 1 / 4000000) (fun i hi => rootResetBranch_good F hn x i hi)
  change _ ≤ prepEventMass (rootResetPreparation F hn) x _ at hb
  linarith

/-- With no reset, the actual first detector stage stops with high probability. -/
theorem stratifiedScalePreparation_zero_first (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (x : M2Word n) (hm : resetCount x = 0) :
    (125 / 128 : ℝ) ≤
      (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob x 0 := by
  let P := stratifiedDetectorStage F hn (show 0 < 1 by decide) 64 8 4
  have hy := stratifiedDetectorStage_yes F hn (show 0 < 1 by decide)
    (by norm_num : 0 < 64) (by norm_num : 0 < 4) x (e := 8)
  rw [hm] at hy
  norm_num at hy
  have hs := P.sum_prob x
  rw [Fintype.sum_option] at hs
  simp only [Fintype.sum_unique] at hs
  have hno : (125 / 128 : ℝ) ≤ P.prob x none := by linarith
  unfold stratifiedScalePreparation scaleScheduleLength
  rw [show Nat.log 2 n + 12 = (Nat.log 2 n + 11) + 1 by omega, firstNoPreparation_prob_zero]
  exact hno

/-- The zero-reset case uses the genuinely total bounded-reset terminal solver. -/
theorem rootResetPreparation_good_zero (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (x : M2Word n) (hm : resetCount x = 0) :
    (1 / 8000000 : ℝ) ≤ prepEventMass (rootResetPreparation F hn) x
      (fun p => resetOutputValid 512 x p ∧ ResetProgress 512 x p) := by
  have hs := stratifiedScalePreparation_zero_first F hn x hm
  have hb := prepEventMass_bind_lower_on
    (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)) (rootResetBranch F hn) x
    (fun i => i = 0)
    (fun p => resetOutputValid 512 x p ∧ ResetProgress 512 x p)
    (by norm_num : (0 : ℝ) ≤ 15 / 16) (fun i hi => by
      subst i
      rw [rootResetBranch, ite_eq_left (show (0 : Fin (scaleScheduleLength n + 1)).val = 0 from rfl)]
      exact terminalResetPreparation_good 512 x (by rw [hm]; norm_num))
  have hge := prepEventMass_ge_label
    (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)) x (fun i => i = 0) 0 rfl
  change _ ≤ prepEventMass (rootResetPreparation F hn) x _ at hb
  linarith

/-- The complete actual preparation has uniformly positive valid balanced-output probability. -/
theorem rootResetPreparation_good (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (x : M2Word n) :
    (1 / 8000000 : ℝ) ≤ prepEventMass (rootResetPreparation F hn) x
      (fun p => resetOutputValid 512 x p ∧ ResetProgress 512 x p) := by
  by_cases hm : resetCount x = 0
  · exact rootResetPreparation_good_zero F hn x hm
  · exact rootResetPreparation_good_positive F hn x (Nat.pos_of_ne_zero hm)

/-- Exact validity alone has at least the same uniform success probability. -/
theorem rootResetPreparation_valid (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (x : M2Word n) :
    (1 / 8000000 : ℝ) ≤ prepEventMass (rootResetPreparation F hn) x
      (resetOutputValid 512 x) :=
  (rootResetPreparation_good F hn x).trans (prepEventMass_mono _ _ (fun _ h => h.1))

end MonoidProduct.M2
