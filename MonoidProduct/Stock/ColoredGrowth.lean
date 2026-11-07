import MonoidProduct.Stock.ColoredGrowthTest
import MonoidProduct.Infix.SuccessorWindows

/-! Actual one-sided dyadic right-prefix growth. -/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.Infix.SuccessorWindowBounds
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-- Physical length of the capped dyadic prefix. -/
def growthWidth (n p j : ℕ) : ℕ := min (2^j) (n-p)
/-- The checked bad-window length, encoded in the ambient finite coordinate type. -/
def growthLength (n p j : ℕ) : Fin (n+1) :=
  ⟨growthWidth n p j, by have := min_le_right (2^j) (n-p); dsimp [growthWidth]; omega⟩
/-- One amplified physical-set test, returning its window exactly when certified bad. -/
noncomputable def rightGrowthWindow (p j : ℕ) :
    Preparation (Fin n) (CRecord V) (Option (Fin (n+1))) :=
  (setIncompatibilityTest (interval n p (p + growthWidth n p j))).relabel
    (fun b => if b then some (growthLength n p j) else none)
/-- Explicit law of a bad-window output. -/
theorem rightGrowthWindow_some (p j : ℕ) (x : CWord n V) (w : Fin (n+1)) :
    (rightGrowthWindow p j).prob x (some w) =
      if growthLength n p j = w then
        (setIncompatibilityTest (interval n p (p + growthWidth n p j))).prob x true else 0 := by
  classical
  simp [rightGrowthWindow, relabel_prob, Fintype.sum_bool]
/-- Window failure is precisely the underlying test's negative answer. -/
theorem rightGrowthWindow_none (p j : ℕ) (x : CWord n V) :
    (rightGrowthWindow p j).prob x none =
      (setIncompatibilityTest (interval n p (p + growthWidth n p j))).prob x false := by
  classical
  simp [rightGrowthWindow, relabel_prob, Fintype.sum_bool]
/-- Every positive-probability output lies strictly beyond the compatible radius. -/
theorem rightGrowthWindow_sound (p j : ℕ) (x : CWord n V) (w : Fin (n+1))
    (h : 0 < (rightGrowthWindow p j).prob x (some w)) :
    radiusAt x n p < w.val ∧ w.val ≤ n-p := by
  rw [rightGrowthWindow_some] at h
  split_ifs at h with he
  · have hc := setIncompatibilityTest_sound _ x h
    have hw : growthWidth n p j ≤ n-p := min_le_right _ _
    have hn := (compatible_prefix_iff x hw).not.mp hc
    have hv := congrArg Fin.val he
    change growthWidth n p j = w.val at hv
    omega
  · exact False.elim (lt_irrefl _ h)
/-- Each window has a square-root dyadic-scale query cap. -/
theorem rightGrowthWindow_cost (p j : ℕ) (hp : p ≤ n) (x : CWord n V) :
    (rightGrowthWindow p j).cost x ≤
      (96 * (49 * uniformExtractionConstant+1)) * scale j := by
  have hw : growthWidth n p j ≤ n-p := min_le_right _ _
  have hc := setIncompatibilityTest_cost (interval n p (p+growthWidth n p j)) x
  rw [card_interval (by omega), Nat.add_sub_cancel_left] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left
  · apply Real.sqrt_le_sqrt
    exact_mod_cast (min_le_left (2^j) (n-p))
  · unfold uniformExtractionConstant; positivity
/-- Past the radius every test misses with probability at most 1/6561. -/
theorem rightGrowthWindow_miss (p j : ℕ) (x : CWord n V)
    (h : radiusAt x n p < growthWidth n p j) :
    (rightGrowthWindow p j).prob x none ≤ 1/6561 := by
  rw [rightGrowthWindow_none]
  have hc : ¬Compatible x (interval n p (p+growthWidth n p j)) := by
    intro hc
    have := le_radiusAt x (r := n) (p := p) (d := growthWidth n p j) (min_le_right _ _) hc
    omega
  exact (setIncompatibilityTest_miss _ x hc).trans (by norm_num)
/-- Consecutive tests, stopped at the first genuine incompatibility certificate. -/
noncomputable def rightGrowthFrom (p j : ℕ) : ℕ →
    Preparation (Fin n) (CRecord V) (Option (Fin (n+1)))
  | 0 => Preparation.never
  | d+1 => (rightGrowthWindow p j).orElse (rightGrowthFrom p (j+1) d)
/-- The finite dyadic schedule includes the entire suffix. -/
noncomputable def rightGrowth (p : ℕ) :
    Preparation (Fin n) (CRecord V) (Option (Fin (n+1))) :=
  rightGrowthFrom p 0 (Nat.clog 2 (n-p)+1)
/-- Exact stopped expected-query recurrence. -/
theorem rightGrowthFrom_cost (p j d : ℕ) (x : CWord n V) :
    (rightGrowthFrom p j d).cost x =
      stopped (fun t => (rightGrowthWindow p t).cost x)
        (fun t => (rightGrowthWindow p t).prob x none) j d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => change _ + _ * (rightGrowthFrom p (j+1) d).cost x = _; rw [ih]; rfl
/-- Stopped growth can never report a window before the first incompatible prefix. -/
theorem rightGrowthFrom_sound (p j d : ℕ) (x : CWord n V) (w : Fin (n+1))
    (h : 0 < (rightGrowthFrom p j d).prob x (some w)) :
    radiusAt x n p < w.val ∧ w.val ≤ n-p := by
  induction d generalizing j with
  | zero => simp [rightGrowthFrom, never_prob] at h
  | succ d ih =>
    rw [rightGrowthFrom, orElse_prob] at h
    simp only [Option.some_ne_none, ite_false] at h
    by_cases hw : 0 < (rightGrowthWindow p j).prob x (some w)
    · exact rightGrowthWindow_sound p j x w hw
    · have hn := (rightGrowthWindow (V := V) p j).prob_nonneg x none
      apply ih (j+1)
      by_contra hh
      have : (rightGrowthWindow p j).prob x none * (rightGrowthFrom p (j+1) d).prob x (some w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt hh)
      linarith
/-- Every reported bad window is sound and physically capped. -/
theorem rightGrowth_sound (p : ℕ) (x : CWord n V) (w : Fin (n+1))
    (h : 0 < (rightGrowth p).prob x (some w)) :
    radiusAt x n p < w.val ∧ w.val ≤ n-p :=
  rightGrowthFrom_sound p 0 _ x w h


/-- The first useful dyadic scale is at most four times root radius. -/
theorem growth_useful_scale (x : CWord n V) (p : ℕ) (hp : p < n) :
    scale (Nat.clog 2 (radiusAt x n p + 1)) ≤ 4 * Real.sqrt (radiusAt x n p) := by
  have hr := radiusAt_pos x hp
  have hs := MonoidProduct.Infix.SuccessorWindows.scale_clog_le
    (show 0 < radiusAt x n p + 1 by omega)
  have hm : Real.sqrt ((radiusAt x n p + 1 : ℕ) : ℝ) ≤
      2 * Real.sqrt (radiusAt x n p) := by
    have ha := Real.sq_sqrt (show (0 : ℝ) ≤ (radiusAt x n p : ℝ) by positivity)
    have hb := Real.sq_sqrt (show (0 : ℝ) ≤ ((radiusAt x n p + 1 : ℕ) : ℝ) by positivity)
    have hc : (1 : ℝ) ≤ radiusAt x n p := by exact_mod_cast hr
    norm_num only [Nat.cast_add, Nat.cast_one] at *
    nlinarith [Real.sqrt_nonneg (radiusAt x n p),
      Real.sqrt_nonneg ((radiusAt x n p : ℝ) + 1)]
  linarith

/-- Any nonnegative per-window charge bounded by a dyadic root scale has an
expected stopped sum bounded by twenty times its constant times root radius. -/
theorem rightGrowth_stopped_bound (p : ℕ) (hp : p < n) (x : CWord n V)
    (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ j, 0 ≤ a j)
    (hac : ∀ j, a j ≤ C * scale j) :
    stopped a (fun t => (rightGrowthWindow p t).prob x none) 0
      (Nat.clog 2 (n-p)+1) ≤ 20 * C * Real.sqrt (radiusAt x n p) := by
  have hle := radiusAt_le x n p
  by_cases he : radiusAt x n p = n-p
  · have hc := stopped_prefix a (fun t => (rightGrowthWindow p t).prob x none) C hC ha hac
      (fun t => (rightGrowthWindow p t).prob_nonneg x none)
      (fun t => (rightGrowthWindow p t).prob_le_one x none) 0 (Nat.clog 2 (n-p)+1)
    have hs := MonoidProduct.Infix.SuccessorWindows.scale_clog_le (show 0 < n-p by omega)
    have hd := scale_doubling (Nat.clog 2 (n-p))
    have hm := mul_le_mul_of_nonneg_left hs hC
    have hm' := mul_le_mul_of_nonneg_left hd hC
    have hz : 0 ≤ C * scale 0 := mul_nonneg hC (le_of_lt (scale_pos 0))
    have hr : 0 ≤ C * Real.sqrt (n-p : ℕ) := mul_nonneg hC (Real.sqrt_nonneg _)
    simp only [zero_add] at hc
    rw [he]
    nlinarith
  · let j := Nat.clog 2 (radiusAt x n p + 1)
    have hj : j ≤ Nat.clog 2 (n-p)+1 := by
      have hm := Nat.clog_mono_right 2 (show radiusAt x n p + 1 ≤ n-p by omega)
      dsimp [j]; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    rw [hd]
    have hsmall (t : ℕ) (ht : j ≤ t) : (rightGrowthWindow p t).prob x none ≤ 1/6561 := by
      apply rightGrowthWindow_miss
      have hpow : radiusAt x n p + 1 ≤ 2^t := (Nat.clog_le_iff_le_pow (by omega)).mp ht
      dsimp [growthWidth]
      omega
    have hc := stopped_at_useful_scale a (fun t => (rightGrowthWindow p t).prob x none)
      C hC ha hac (fun t => (rightGrowthWindow p t).prob_nonneg x none)
      (fun t => (rightGrowthWindow p t).prob_le_one x none) j d hsmall
    have hs := mul_le_mul_of_nonneg_left (growth_useful_scale x p hp) hC
    change C * scale j ≤ _ at hs
    nlinarith

/-- The concrete growth preparation has expected O(root radius) query charge. -/
theorem rightGrowth_cost (p : ℕ) (hp : p < n) (x : CWord n V) :
    (rightGrowth p).cost x ≤
      1920 * (49 * uniformExtractionConstant+1) * Real.sqrt (radiusAt x n p) := by
  rw [rightGrowth, rightGrowthFrom_cost]
  have hc := rightGrowth_stopped_bound p hp x
    (fun t => (rightGrowthWindow p t).cost x) (96 * (49 * uniformExtractionConstant+1))
    (by unfold uniformExtractionConstant; positivity)
    (fun t => (rightGrowthWindow p t).cost_nonneg x)
    (fun t => rightGrowthWindow_cost p t (Nat.le_of_lt hp) x)
  convert hc using 1 <;> ring


/-- Missing every test is no more likely than missing the final test. -/
theorem rightGrowthFrom_none_le_last (p j d : ℕ) (x : CWord n V) :
    (rightGrowthFrom p j (d+1)).prob x none ≤ (rightGrowthWindow p (j+d)).prob x none := by
  induction d generalizing j with
  | zero => simp [rightGrowthFrom, orElse_prob, never_prob]
  | succ d ih =>
    rw [rightGrowthFrom, orElse_prob]
    simp only [ite_true, zero_add]
    have hm := mul_le_mul_of_nonneg_left (ih (j+1)) ((rightGrowthWindow p j).prob_nonneg x none)
    have hb := mul_le_mul_of_nonneg_right ((rightGrowthWindow p j).prob_le_one x none)
      ((rightGrowthWindow p (j+1+d)).prob_nonneg x none)
    have he : j+(d+1) = j+1+d := by omega
    rw [he]
    exact hm.trans (by simpa using hb)

/-- If the suffix is incompatible, missing every growth test has probability at
most 1/40000, because the finite schedule ends with a full-suffix test. -/
theorem rightGrowth_failure (p : ℕ) (x : CWord n V)
    (h : radiusAt x n p < n-p) : (rightGrowth p).prob x none ≤ 1/40000 := by
  have hw : growthWidth n p (0+Nat.clog 2 (n-p)) = n-p := by
    simp only [growthWidth, zero_add]
    exact min_eq_right (Nat.le_pow_clog (b := 2) (by omega) _)
  apply (rightGrowthFrom_none_le_last p 0 (Nat.clog 2 (n-p)) x).trans
  rw [rightGrowthWindow_none, hw]
  apply setIncompatibilityTest_miss
  intro hc
  have hh := le_radiusAt x (r := n) (p := p) (d := n-p) le_rfl hc
  omega

/-- An entirely compatible suffix makes growth return no bad window with certainty. -/
theorem rightGrowth_none_of_compatible (p : ℕ) (x : CWord n V)
    (h : radiusAt x n p = n-p) : (rightGrowth p).prob x none = 1 := by
  have hz (w : Fin (n+1)) : (rightGrowth p).prob x (some w) = 0 := by
    apply le_antisymm _ ((rightGrowth p).prob_nonneg x (some w))
    apply le_of_not_gt
    intro hp
    obtain ⟨ha,hb⟩ := rightGrowth_sound p x w hp
    omega
  have hs := (rightGrowth p).sum_prob x
  simpa [Fintype.sum_option, hz] using hs


/-- Even the unweighted sum of all window charges has a physical square-root cap.
Thus the geometric schedule introduces no logarithmic overhead. -/
theorem rightGrowth_schedule_cap (p : ℕ) (hp : p < n) (x : CWord n V) :
    stopped (fun t => (rightGrowthWindow p t).cost x) (fun _ => 1) 0
      (Nat.clog 2 (n-p)+1) ≤
      1152 * (49 * uniformExtractionConstant+1) * Real.sqrt (n-p : ℕ) := by
  let C : ℝ := 96 * (49 * uniformExtractionConstant+1)
  have hC : 0 ≤ C := by dsimp [C]; unfold uniformExtractionConstant; positivity
  have hc := stopped_prefix (fun t => (rightGrowthWindow p t).cost x) (fun _ => 1)
    C hC (fun t => (rightGrowthWindow p t).cost_nonneg x)
    (fun t => rightGrowthWindow_cost p t (Nat.le_of_lt hp) x)
    (fun _ => by norm_num) (fun _ => le_rfl) 0 (Nat.clog 2 (n-p)+1)
  have hs := MonoidProduct.Infix.SuccessorWindows.scale_clog_le (show 0 < n-p by omega)
  have hd := scale_doubling (Nat.clog 2 (n-p))
  have hm := mul_le_mul_of_nonneg_left hs hC
  have hm' := mul_le_mul_of_nonneg_left hd hC
  have hz : 0 ≤ C * scale 0 := mul_nonneg hC (le_of_lt (scale_pos 0))
  simp only [zero_add] at hc
  have hh : stopped (fun t => (rightGrowthWindow p t).cost x) (fun _ => 1) 0
      (Nat.clog 2 (n-p)+1) ≤ 12 * C * Real.sqrt (n-p : ℕ) := by nlinarith
  convert hh using 1 <;> dsimp [C] <;> ring
end MonoidProduct.ColoredInversion
