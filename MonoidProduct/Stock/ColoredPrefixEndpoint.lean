import MonoidProduct.Stock.ColoredGrowthMoment
import MonoidProduct.Stock.ColoredCachedPrefixCorrectness
import MonoidProduct.Stock.ColoredCachedPrefixCost

/-! Concrete growth and cached-search preparation of a one-sided radius estimate. -/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- Remove the incompatible final record from a returned prefix. -/
def prefixEndpointPred (h : Fin (n + 1)) : Fin (n + 1) := ⟨h.val - 1, by omega⟩

/-- Search a discovered bad width; no discovery returns the entire word. -/
noncomputable def prefixEndpointBranch : Option (Fin (n + 1)) →
    Preparation (Fin n) (CRecord V) (Fin (n + 1))
  | none => Preparation.pure ⟨n, by omega⟩
  | some w => if hw : 0 < w.val then
      (cachedPrefix 0 0 w.val hw (by omega) psEmpty).relabel prefixEndpointPred
    else Preparation.pure ⟨n, by omega⟩

/-- Grow dyadic windows and refine the first reported bad width by cached search. -/
noncomputable def prefixEndpoint (_hn : 0 < n) :
    Preparation (Fin n) (CRecord V) (Fin (n + 1)) :=
  (rightGrowth 0).bind prefixEndpointBranch

/-- A supported growth width brackets the true first incompatible prefix. -/
theorem prefixEndpoint_bracket (x : CWord n V) (w : Fin (n + 1))
    (hw : 0 < (rightGrowth 0).prob x (some w)) :
    0 < w.val ∧ ¬ PrefixCompatible x ∅ w.val ∧
      FirstBadPrefix x ∅ (radiusAt x n 0 + 1) := by
  have hs := rightGrowth_sound 0 x w hw
  have hbad : ¬ Compatible x (interval n 0 w.val) := by
    intro hc
    have hh := le_radiusAt x (r := n) (p := 0) (d := w.val) (by omega) (by simpa using hc)
    omega
  have he : radiusAt x w.val 0 = radiusAt x n 0 := by
    rw [radiusAt_eq_min x (show w.val ≤ n by omega)]
    simp only [Nat.sub_zero, min_eq_left hs.1.le]
  refine ⟨by omega, by simpa [PrefixCompatible] using hbad, ?_⟩
  simpa only [he] using firstBadPrefix_radius x (show w.val ≤ n by omega) hbad

/-- Refinement never undershoots the radius or exceeds its discovered width. -/
theorem prefixEndpointBranch_support (x : CWord n V) (w r : Fin (n + 1))
    (hw : 0 < (rightGrowth 0).prob x (some w))
    (hr : 0 < (prefixEndpointBranch (some w)).prob x r) :
    radiusAt x n 0 ≤ r.val ∧ r.val ≤ w.val := by
  obtain ⟨hp,hbad,hfirst⟩ := prefixEndpoint_bracket x w hw
  simp only [prefixEndpointBranch, dite_eq_left hp] at hr
  obtain ⟨h,hh,he⟩ := relabel_support _ _ x r hr
  have hc : PSHonest x (∅ ∪ interval n 0 0) psEmpty := by
    simpa using (psEmpty_exact x).1
  have hb := cachedPrefix_no_undershoot 0 0 w.val hp (by omega) psEmpty x ∅ hc hbad hfirst h hh
  have hv : r.val = h.val - 1 := by rw [← he]; rfl
  omega

/-- Every supported endpoint is positive and lies between the true radius and n. -/
theorem prefixEndpoint_support (hn : 0 < n) (x : CWord n V) (r : Fin (n + 1))
    (hr : 0 < (prefixEndpoint hn).prob x r) :
    1 ≤ r.val ∧ radiusAt x n 0 ≤ r.val ∧ r.val ≤ n := by
  obtain ⟨o,ho,hh⟩ := bind_support _ _ x r hr
  have hpos := radiusAt_pos x hn
  have hle := radiusAt_le x n 0
  cases o with
  | none =>
    have he := pure_support (⟨n, by omega⟩ : Fin (n + 1)) r x hh
    have : r.val = n := by rw [← he]
    omega
  | some w =>
    have hb := prefixEndpointBranch_support x w r ho hh
    omega

/-- A continuation costs at most the root of its discovered width, with zero fallback cost. -/
theorem prefixEndpointBranch_cost (x : CWord n V) (w : Fin (n + 1)) :
    (prefixEndpointBranch (some w)).cost x ≤
      4096 * (49 * uniformExtractionConstant + 1) * Real.sqrt (w.val : ℝ) := by
  simp only [prefixEndpointBranch]
  split_ifs with hw
  · have hh := cachedPrefix_cost 0 0 w.val hw (show w.val ≤ n by omega) psEmpty x
    change (cachedPrefix 0 0 w.val hw _ psEmpty).cost x ≤ _
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at hh
    nlinarith
  · change 0 ≤ _
    unfold uniformExtractionConstant
    positivity

/-- The expected refinement charge is controlled by the growth root moment. -/
theorem prefixEndpoint_cost (hn : 0 < n) (x : CWord n V) :
    (prefixEndpoint hn).cost x ≤
      83840 * (49 * uniformExtractionConstant + 1) * Real.sqrt (radiusAt x n 0) := by
  classical
  let C : ℝ := 49 * uniformExtractionConstant + 1
  have hC : 0 ≤ C := by dsimp [C]; unfold uniformExtractionConstant; positivity
  have hs : (∑ w : Fin (n + 1), (rightGrowth 0).prob x (some w) *
      (prefixEndpointBranch (some w)).cost x) ≤
      4096 * C * ∑ w : Fin (n + 1), (rightGrowth 0).prob x (some w) * Real.sqrt (w.val : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    have hh := mul_le_mul_of_nonneg_left (prefixEndpointBranch_cost x w)
      ((rightGrowth 0).prob_nonneg x (some w))
    dsimp [C]
    nlinarith
  have hm := rightGrowth_moment 0 hn x
  simp only [Nat.sub_zero] at hm
  have hn0 := mul_nonneg ((rightGrowth 0).prob_nonneg x none) (Real.sqrt_nonneg (n : ℝ))
  unfold growthMoment at hm
  have hg := rightGrowth_cost 0 hn x
  rw [prefixEndpoint, bind_cost, Fintype.sum_option]
  change (rightGrowth 0).cost x + ((rightGrowth 0).prob x none * 0 + _) ≤ _
  dsimp [C] at hs hC
  nlinarith [mul_le_mul_of_nonneg_left (show
    (∑ w : Fin (n + 1), (rightGrowth 0).prob x (some w) * Real.sqrt (w.val : ℝ)) ≤
      20 * Real.sqrt (radiusAt x n 0) by linarith) (show 0 ≤ 4096 * C by positivity)]

/-- The retained endpoint root moment is at most twenty times the true root radius. -/
theorem prefixEndpoint_rootMoment (hn : 0 < n) (x : CWord n V) :
    prepExpectation (prefixEndpoint hn) x (fun r => Real.sqrt (r.val : ℝ)) ≤
      20 * Real.sqrt (radiusAt x n 0) := by
  classical
  have hs : (∑ w : Fin (n + 1), (rightGrowth 0).prob x (some w) *
      prepExpectation (prefixEndpointBranch (some w)) x (fun r => Real.sqrt (r.val : ℝ))) ≤
      ∑ w : Fin (n + 1), (rightGrowth 0).prob x (some w) * Real.sqrt (w.val : ℝ) := by
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : (rightGrowth 0).prob x (some w) = 0
    · simp only [hw, zero_mul, le_refl]
    · apply mul_le_mul_of_nonneg_left _ ((rightGrowth 0).prob_nonneg x (some w))
      apply prepExpectation_le_of_support
      intro r hr
      have hh := prefixEndpointBranch_support x w r
        (lt_of_le_of_ne ((rightGrowth 0).prob_nonneg x (some w)) (Ne.symm hw)) hr
      apply Real.sqrt_le_sqrt
      exact_mod_cast hh.2
  rw [prefixEndpoint, prepExpectation_bind, Fintype.sum_option]
  have he : prepExpectation (prefixEndpointBranch (none : Option (Fin (n + 1)))) x
      (fun r => Real.sqrt (r.val : ℝ)) = Real.sqrt (n : ℝ) :=
    prepExpectation_pure _ _ _
  rw [he]
  have hm := rightGrowth_moment 0 hn x
  simp only [Nat.sub_zero, growthMoment] at hm
  linarith

/-- Each supported discovered window yields the exact radius with probability 509 / 512. -/
theorem prefixEndpointBranch_correct (x : CWord n V) (w : Fin (n + 1))
    (hw : 0 < (rightGrowth 0).prob x (some w)) :
    (509 / 512 : ℝ) ≤ (prefixEndpointBranch (some w)).prob x
      ⟨radiusAt x n 0, by have := radiusAt_le x n 0; omega⟩ := by
  classical
  obtain ⟨hp,hbad,hfirst⟩ := prefixEndpoint_bracket x w hw
  have hs := rightGrowth_sound 0 x w hw
  let first : Fin (n + 1) := ⟨radiusAt x n 0 + 1, by omega⟩
  have hc : PSExact x (∅ ∪ interval n 0 0) psEmpty := by simpa using psEmpty_exact x
  have hh := cachedPrefix_correct_constant 0 w.val hp (show w.val ≤ n by omega)
    psEmpty x ∅ hc first hfirst (by dsimp [first]; omega) (by dsimp [first]; omega)
  rw [prefixEndpointBranch, dite_eq_left hp, relabel_prob]
  apply hh.trans
  have ht := Finset.single_le_sum (s := Finset.univ) (a := first)
    (fun a (_ : a ∈ Finset.univ) => show 0 ≤
      (if prefixEndpointPred a = (⟨radiusAt x n 0, by have := radiusAt_le x n 0; omega⟩ : Fin (n + 1)) then
        (cachedPrefix 0 0 w.val hp (by omega) psEmpty).prob x a else 0) by
          split_ifs
          · exact Preparation.prob_nonneg _ _ _
          · rfl) (Finset.mem_univ first)
  simpa [first, prefixEndpointPred] using ht

/-- Growth failure plus cached-search error is below one percent. -/
theorem prefixEndpoint_correct (hn : 0 < n) (x : CWord n V) :
    (99 / 100 : ℝ) ≤ (prefixEndpoint hn).prob x
      ⟨radiusAt x n 0, by have := radiusAt_le x n 0; omega⟩ := by
  classical
  by_cases he : radiusAt x n 0 = n
  · have hg := rightGrowth_none_of_compatible 0 x (by simpa using he)
    have hh := bind_correct_of_label (rightGrowth 0) prefixEndpointBranch x none
      (⟨radiusAt x n 0, by have := radiusAt_le x n 0; omega⟩ : Fin (n + 1))
      (ε := 0) (δ := 0) (by norm_num) (by rw [hg]; norm_num)
      (by simp [prefixEndpointBranch, pure_prob, he])
    change _ ≤ ((rightGrowth 0).bind prefixEndpointBranch).prob x _
    linarith
  · have hg := rightGrowth_failure 0 x (by have := radiusAt_le x n 0; omega)
    have hh := bind_prob_ge_except_none (rightGrowth 0) prefixEndpointBranch x
      (⟨radiusAt x n 0, by have := radiusAt_le x n 0; omega⟩ : Fin (n + 1)) (509 / 512)
      (fun w hw => prefixEndpointBranch_correct x w hw)
    change _ ≤ ((rightGrowth 0).bind prefixEndpointBranch).prob x _
    linarith

/-- A uniform physical-length expected-cost cap also holds on every word. -/
theorem prefixEndpoint_uniform_cost (hn : 0 < n) (x : CWord n V) :
    (prefixEndpoint hn).cost x ≤
      83840 * (49 * uniformExtractionConstant + 1) * Real.sqrt (n : ℝ) := by
  apply (prefixEndpoint_cost hn x).trans
  apply mul_le_mul_of_nonneg_left
  · apply Real.sqrt_le_sqrt
    exact_mod_cast (show radiusAt x n 0 ≤ n by simpa using radiusAt_le x n 0)
  · unfold uniformExtractionConstant
    positivity

end MonoidProduct.ColoredInversion
