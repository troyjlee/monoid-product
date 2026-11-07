import MonoidProduct.Dyck.M2.StratifiedScaleProbability

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Constant-probability correct reset scale for the actual estimator -/
namespace MonoidProduct.M2

/-- The fixed public stage count includes enough fresh late tests at every physical input length. -/
def scaleScheduleLength (n : ℕ) : ℕ := Nat.log 2 n + 12

/-- All stages of the public schedule have only constant-factor identity padding. -/
theorem scaleSchedule_block_cap {n : ℕ} (hn : 0 < n) (i : Fin (scaleScheduleLength n)) :
    2 ^ i.val ≤ 2048 * n := by
  have hi : i.val ≤ Nat.log 2 n + 11 := by have := i.isLt; unfold scaleScheduleLength at this; omega
  have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hi
  rw [pow_add] at hp
  norm_num at hp
  have hlog := Nat.pow_log_le_self 2 hn.ne'
  nlinarith

/-- Deterministic analysis cutoffs surround the actual unknown reset scale.
They are used only in the proof, never as input advice to the algorithm. -/
theorem exists_scale_cutoffs {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ r s : ℕ, r ≤ s + 4 ∧ s + 4 ≤ scaleScheduleLength n ∧
      (r = 0 ∨ ((2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) / 128) ∧
      (m : ℝ) / 256 < ((2 ^ r : ℕ) : ℝ) ∧
      16 * m ≤ 2 ^ s ∧ 2 ^ (s + 3) ≤ 256 * m := by
  let s := Nat.log 2 m + 5
  have hsN : s + 4 ≤ scaleScheduleLength n := by
    have hlog := Nat.log_mono_right (b := 2) hmn
    dsimp [s, scaleScheduleLength]
    omega
  have hlate : 16 * m ≤ 2 ^ s := by
    have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    change m < 2 ^ (Nat.log 2 m + 1) at hh
    rw [pow_add] at hh
    dsimp [s]
    rw [pow_add]
    norm_num at hh ⊢
    omega
  have hupper : 2 ^ (s + 3) ≤ 256 * m := by
    have hh := Nat.pow_log_le_self 2 hm.ne'
    dsimp [s]
    rw [show Nat.log 2 m + 5 + 3 = Nat.log 2 m + 8 by omega, pow_add]
    norm_num
    nlinarith
  by_cases hsmall : m < 128
  · refine ⟨0, s, by omega, hsN, Or.inl rfl, ?_, hlate, hupper⟩
    norm_num
    have hh : (m : ℝ) < 128 := by exact_mod_cast hsmall
    linarith
  · have hm128 : (128 : ℝ) ≤ m := by exact_mod_cast (show 128 ≤ m by omega)
    obtain ⟨r, hr, hr'⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ (m : ℝ) / 128 by linarith)
      (show (1 : ℝ) < 2 by norm_num)
    have hrm : 2 ^ r ≤ m := by
      have hh : ((2 ^ r : ℕ) : ℝ) ≤ m := by push_cast; linarith
      exact_mod_cast hh
    have hrlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hrm
    refine ⟨r, s, by dsimp [s]; omega, hsN, Or.inr (by simpa using hr), ?_, hlate, hupper⟩
    rw [pow_succ] at hr'
    push_cast
    linarith

/-- A returned stage index is within fixed factors of the true physical reset count. -/
def GoodScale (m : ℕ) {N : ℕ} (i : Fin (N + 1)) : Prop :=
  i.val < N ∧ (m : ℝ) / 256 < ((2 ^ i.val : ℕ) : ℝ) ∧ 2 ^ i.val ≤ 256 * m

/-- The actual finite physical estimator returns a useful scale with probability at least `9/10`.
There is no rank, count, or volume oracle in its construction. -/
theorem stratifiedScalePreparation_good (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (x : M2Word n) (hm : 0 < resetCount x) :
    (9 / 10 : ℝ) ≤ prepEventMass
      (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)) x
      (GoodScale (resetCount x)) := by
  classical
  obtain ⟨r, s, hrs, hsN, hearly, hlower, hlate, hupper⟩ :=
    exists_scale_cutoffs hm (resetCount_le_length x)
  let N := scaleScheduleLength n
  let P := fun i : Fin N => stratifiedDetectorStage F hn (Nat.two_pow_pos i.val) 64 8 4
  have he : prepEventMass (firstNoPreparation N P) x (fun i => i.val < r) ≤ (1 / 16 : ℝ) := by
    rcases hearly with hr0 | hr
    · subst r
      simp [prepEventMass]
    · have hm0 : (0 : ℝ) < resetCount x := by exact_mod_cast hm
      have h := stratifiedScale_early_probability F hn 64 8 (by norm_num : 0 < 4)
        r N (hrs.trans hsN) x hm (by linarith)
      have hh : 8 * (2 : ℝ) ^ r / resetCount x ≤ 1 / 16 := by
        apply (div_le_iff₀ hm0).mpr
        push_cast at hr
        linarith
      exact h.trans hh
  have hl : prepEventMass (firstNoPreparation N P) x (fun i => s + 4 ≤ i.val) ≤
      (1 / 256 : ℝ) := stratifiedScale_late_probability F hn s N hsN x hlate
  have hpart : prepEventMass (firstNoPreparation N P) x (fun i => i.val < r) +
      prepEventMass (firstNoPreparation N P) x (fun i => r ≤ i.val ∧ i.val < s + 4) +
      prepEventMass (firstNoPreparation N P) x (fun i => s + 4 ≤ i.val) = 1 := by
    rw [← (firstNoPreparation N P).sum_prob x]
    unfold prepEventMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hir : i.val < r
    · have hit : ¬ s + 4 ≤ i.val := by omega
      simp [hir, hit, Nat.not_le_of_lt hir]
    · by_cases hit : i.val < s + 4
      · simp [hir, hit, le_of_not_gt hir, Nat.not_le_of_lt hit]
      · simp [hir, hit, le_of_not_gt hit]
  have hsub : prepEventMass (firstNoPreparation N P) x (fun i => r ≤ i.val ∧ i.val < s + 4) ≤
      prepEventMass (firstNoPreparation N P) x (GoodScale (resetCount x)) := by
    unfold prepEventMass
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : r ≤ i.val ∧ i.val < s + 4
    · have hg : GoodScale (resetCount x) i := by
        refine ⟨lt_of_lt_of_le hi.2 hsN, ?_, ?_⟩
        · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hi.1
          exact hlower.trans_le (by exact_mod_cast hh)
        · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ))
            (show i.val ≤ s + 3 by omega)
          exact hh.trans hupper
      simp only [ite_eq_left hi, ite_eq_left hg, le_refl]
    · rw [ite_eq_right hi]
      split_ifs
      · exact (firstNoPreparation N P).prob_nonneg x i
      · exact le_rfl
  change (9 / 10 : ℝ) ≤ prepEventMass (firstNoPreparation N P) x (GoodScale (resetCount x))
  linarith

end MonoidProduct.M2
