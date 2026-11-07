import MonoidProduct.Stock.ColoredPrefixEndpoint
import MonoidProduct.Stock.ColoredGeometryRestriction
import MonoidProduct.Stock.ColoredLeftWord
import MonoidProduct.Stock.ColoredFinishBand

/-! Two-sided primary preparation by two concrete prefix searches. -/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- Search the suffix starting at the physical pivot. -/
noncomputable def primaryRight (p : Fin n) :
    Preparation (Fin n) (CRecord V) (Fin (n - p.val + 1)) :=
  (prefixEndpoint (show 0 < n - p.val by omega)).pullback (subwordIndex p.val n le_rfl)

/-- Translate a suffix length to its physical endpoint. -/
def primaryRightEnd (p : Fin n) (d : Fin (n - p.val + 1)) : Fin (n + 1) :=
  ⟨p.val + d.val, by have := d.isLt; omega⟩

/-- Reject short synthetic prefixes, otherwise finish the physical band. -/
noncomputable def primaryFinish (p : Fin n) (r : Fin (n + 1)) (d : Fin (r.val + 1)) :
    Preparation (Fin n) (CRecord V) (PrimaryLabel n) :=
  if r.val - p.val ≤ d.val then
    finishBand p ⟨r.val - d.val, by have := r.isLt; omega⟩ r
  else Preparation.pure .fail

/-- Search the synthetic right-then-reversed-left word and finish its band. -/
noncomputable def primaryLeft (p : Fin n) (r : Fin (n + 1)) :
    Preparation (Fin n) (CRecord V) (PrimaryLabel n) :=
  if hr : 0 < r.val then
    ((prefixEndpoint hr).pullback (leftWordIndex p r.val (by omega))).bind
      (primaryFinish p r)
  else Preparation.pure .fail

/-- Actual two-sided primary preparation, retaining both search charges. -/
noncomputable def primaryAtPivot (p : Fin n) :
    Preparation (Fin n) (CRecord V) (PrimaryLabel n) :=
  (primaryRight p).bind fun d => primaryLeft p (primaryRightEnd p d)

/-- Every supported right endpoint is above the canonical endpoint. -/
theorem primaryRight_support (p : Fin n) (x : CWord n V)
    (d : Fin (n - p.val + 1)) (hd : 0 < (primaryRight p).prob x d) :
    bandEnd x p ≤ (primaryRightEnd p d).val := by
  have hh := prefixEndpoint_support (show 0 < n - p.val by omega)
    (subword x p.val n le_rfl) d hd
  simp only [subword_radiusAt x p.val n le_rfl 0 (Nat.zero_le _), Nat.add_zero] at hh
  change p.val + radiusAt x n p.val ≤ p.val + d.val
  omega

/-- The first stage pays for its true suffix radius, even on erroneous outcomes. -/
theorem primaryRight_cost (p : Fin n) (x : CWord n V) :
    (primaryRight p).cost x ≤
      83840 * (49 * uniformExtractionConstant + 1) * Real.sqrt (bandSize x p) := by
  have hh := prefixEndpoint_cost (show 0 < n - p.val by omega) (subword x p.val n le_rfl)
  simp only [subword_radiusAt x p.val n le_rfl 0 (Nat.zero_le _), Nat.add_zero] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left
  · apply Real.sqrt_le_sqrt
    have hs := (bandStart_spec x p).1
    change (radiusAt x n p.val : ℝ) ≤ (bandSize x p : ℝ)
    exact_mod_cast (show radiusAt x n p.val ≤ bandSize x p by
      unfold bandSize bandEnd rightEnd; omega)
  · unfold uniformExtractionConstant; positivity

/-- Finishing a synthetic prefix is charged by that prefix's root length. -/
theorem primaryFinish_cost (p : Fin n) (r : Fin (n + 1)) (d : Fin (r.val + 1))
    (x : CWord n V) :
    (primaryFinish p r d).cost x ≤
      (96 * (49 * uniformExtractionConstant + 1) + 2) * Real.sqrt (d.val : ℝ) := by
  unfold primaryFinish
  split_ifs with h
  · apply (finishBand_cost p _ r x).trans
    apply mul_le_mul_of_nonneg_left
    · apply Real.sqrt_le_sqrt
      exact_mod_cast (show r.val - (r.val - d.val) ≤ d.val by omega)
    · unfold uniformExtractionConstant; positivity
  · change (0 : ℝ) ≤ _
    unfold uniformExtractionConstant; positivity

/-- Conditional left-stage cost is bounded by the canonical band's root size. -/
theorem primaryLeft_cost (p : Fin n) (r : Fin (n + 1)) (x : CWord n V)
    (hup : bandEnd x p ≤ r.val) :
    (primaryLeft p r).cost x ≤
      86000 * (49 * uniformExtractionConstant + 1) * Real.sqrt (bandSize x p) := by
  classical
  have hr : 0 < r.val := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) (bandEnd_bounds x p).1) hup
  let z := leftWord x p r.val (show r.val ≤ n by omega)
  let P := (prefixEndpoint (V := V) hr).pullback (leftWordIndex p r.val (show r.val ≤ n by omega))
  let C : ℝ := 49 * uniformExtractionConstant + 1
  have hC : 1 ≤ C := by dsimp [C]; unfold uniformExtractionConstant; norm_num
  have hc := prefixEndpoint_cost hr z
  have hm := prefixEndpoint_rootMoment hr z
  have hs : Real.sqrt (radiusAt z r.val 0) ≤ Real.sqrt (bandSize x p) :=
    Real.sqrt_le_sqrt (by exact_mod_cast leftWord_radius_le_bandSize x p r.val _ hup)
  have hsum : (∑ d, P.prob x d * (primaryFinish p r d).cost x) ≤
      (96 * C + 2) * prepExpectation P x (fun d => Real.sqrt (d.val : ℝ)) := by
    rw [prepExpectation, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    have h := mul_le_mul_of_nonneg_left (primaryFinish_cost p r d x) (P.prob_nonneg x d)
    dsimp [C] at *
    nlinarith
  have hm' : prepExpectation P x (fun d => Real.sqrt (d.val : ℝ)) ≤
      20 * Real.sqrt (radiusAt z r.val 0) := hm
  have hc' : P.cost x ≤ 83840 * C * Real.sqrt (radiusAt z r.val 0) := hc
  rw [primaryLeft, dif_pos hr, bind_cost]
  change P.cost x + _ ≤ _
  have hprod := mul_le_mul_of_nonneg_left hs (show 0 ≤ 86000 * C by positivity)
  change _ ≤ 86000 * C * _
  nlinarith [Real.sqrt_nonneg (radiusAt z r.val 0),
    mul_nonneg (sub_nonneg.mpr hC) (Real.sqrt_nonneg (radiusAt z r.val 0))]

/-- Expected query cost of the actual two-sided primary preparation. -/
theorem primaryAtPivot_cost (p : Fin n) (x : CWord n V) :
    (primaryAtPivot p).cost x ≤
      170000 * (49 * uniformExtractionConstant + 1) * Real.sqrt (bandSize x p) := by
  classical
  rw [primaryAtPivot, bind_cost]
  have hs : (∑ d, (primaryRight p).prob x d *
      (primaryLeft p (primaryRightEnd p d)).cost x) ≤
      86000 * (49 * uniformExtractionConstant + 1) * Real.sqrt (bandSize x p) :=
    prepExpectation_le_of_support (primaryRight p) x _ _
      (fun d hd => primaryLeft_cost p _ x (primaryRight_support p x d hd))
  have hc := primaryRight_cost p x
  have hn : 0 ≤ (49 * uniformExtractionConstant + 1) * Real.sqrt (bandSize x p) := by
    unfold uniformExtractionConstant; positivity
  linarith

/-- Canonical physical endpoints used by the primary search. -/
noncomputable def primaryCanonicalLeft (x : CWord n V) (p : Fin n) : Fin (n + 1) :=
  ⟨bandStart x p, by have := bandStart_lt_end x p; have := (bandEnd_bounds x p).2; omega⟩

/-- Canonical physical right endpoint. -/
noncomputable def primaryCanonicalRight (x : CWord n V) (p : Fin n) : Fin (n + 1) :=
  ⟨bandEnd x p, by have := (bandEnd_bounds x p).2; omega⟩

/-- Deterministic classifier target of the two-sided primary search. -/
noncomputable def primaryCanonicalOutput (x : CWord n V) (p : Fin n) : PrimaryLabel n :=
  classifyBand p (primaryCanonicalLeft x p) (primaryCanonicalRight x p)
    (psExactSummary x (interval n (bandStart x p) (bandEnd x p)))
    (bandObservations x (primaryCanonicalLeft x p) (primaryCanonicalRight x p))

/-- The exact synthetic radius reconstructs the canonical physical band. -/
theorem primaryFinish_canonical (p : Fin n) (x : CWord n V)
    (d : Fin (bandEnd x p + 1)) (hd : d.val = bandSize x p) :
    primaryFinish (V := V) p (primaryCanonicalRight x p) d =
      finishBand p (primaryCanonicalLeft x p) (primaryCanonicalRight x p) := by
  have hs := (bandStart_spec x p).1
  have he := bandStart_lt_end x p
  have hd' : bandEnd x p - p.val ≤ d.val := by rw [hd]; unfold bandSize; omega
  unfold primaryFinish
  rw [if_pos (show (primaryCanonicalRight x p).val - p.val ≤ d.val from hd')]
  congr 1
  apply Fin.ext
  change bandEnd x p - d.val = bandStart x p
  rw [hd]
  unfold bandSize
  omega

/-- The second search and finish lose less than two percent at the canonical endpoint. -/
theorem primaryLeft_correct (p : Fin n) (x : CWord n V) :
    (98 / 100 : ℝ) ≤ (primaryLeft p (primaryCanonicalRight x p)).prob x
      (primaryCanonicalOutput x p) := by
  have hr : 0 < bandEnd x p := by have := (bandEnd_bounds x p).1; omega
  let z := leftWord x p (bandEnd x p) (bandEnd_bounds x p).2
  let d : Fin (bandEnd x p + 1) := ⟨radiusAt z (bandEnd x p) 0,
    by have := radiusAt_le z (bandEnd x p) 0; omega⟩
  have hd : d.val = bandSize x p := leftWord_radius_canonical x p
  have hP := prefixEndpoint_correct hr z
  have hQ := finishBand_correct p (primaryCanonicalLeft x p) (primaryCanonicalRight x p)
    ⟨(bandStart_spec x p).1, (bandEnd_bounds x p).1⟩ x
  have hfinish : 1 - 2 * (1 / 8 : ℝ) ^ 6 ≤
      (primaryFinish p (primaryCanonicalRight x p) d).prob x (primaryCanonicalOutput x p) := by
    rw [primaryFinish_canonical p x d hd]
    exact hQ
  have h := bind_correct_of_label
    ((prefixEndpoint hr).pullback (leftWordIndex p (bandEnd x p) (bandEnd_bounds x p).2))
    (primaryFinish p (primaryCanonicalRight x p)) x d (primaryCanonicalOutput x p)
    (ε := 1 / 100) (δ := 2 * (1 / 8) ^ 6) (by positivity)
    (by change 1 - (1 / 100 : ℝ) ≤ (prefixEndpoint hr).prob z d; linarith) hfinish
  unfold primaryLeft
  rw [dif_pos (show 0 < (primaryCanonicalRight x p).val from hr)]
  exact (show (98 / 100 : ℝ) ≤ 1 - 1 / 100 - 2 * (1 / 8) ^ 6 by norm_num).trans h

/-- Two prefix searches and the final summary return the canonical label with
probability at least 97/100. -/
theorem primaryAtPivot_correct (p : Fin n) (x : CWord n V) :
    (97 / 100 : ℝ) ≤ (primaryAtPivot p).prob x (primaryCanonicalOutput x p) := by
  let z := subword x p.val n le_rfl
  let d : Fin (n - p.val + 1) := ⟨radiusAt z (n - p.val) 0,
    by have := radiusAt_le z (n - p.val) 0; omega⟩
  have hd : d.val = radiusAt x n p.val := by
    dsimp [d, z]
    simpa only [Nat.add_zero] using subword_radiusAt x p.val n le_rfl 0 (Nat.zero_le _)
  have he : primaryRightEnd p d = primaryCanonicalRight x p := by
    apply Fin.ext
    change p.val + d.val = bandEnd x p
    rw [hd]; rfl
  have hp := prefixEndpoint_correct (show 0 < n - p.val by omega) z
  have hq : (98 / 100 : ℝ) ≤ (primaryLeft p (primaryRightEnd p d)).prob x
      (primaryCanonicalOutput x p) := by rw [he]; exact primaryLeft_correct p x
  have h := bind_correct_of_label (primaryRight p)
    (fun d => primaryLeft p (primaryRightEnd p d)) x d (primaryCanonicalOutput x p)
    (ε := 1 / 100) (δ := 2 / 100) (by positivity)
    (by change 1 - (1 / 100 : ℝ) ≤ (prefixEndpoint (show 0 < n - p.val by omega)).prob z d; linarith)
    (by linarith)
  exact (by norm_num at h ⊢; exact h)

/-- The finish stage's expected verifier scale is bounded by its synthetic prefix. -/
theorem primaryFinish_scale_moment (p : Fin n) (r : Fin (n + 1))
    (d : Fin (r.val + 1)) (x : CWord n V) :
    prepExpectation (primaryFinish p r d) x primaryVerifierScale ≤ Real.sqrt (d.val : ℝ) := by
  unfold primaryFinish
  split_ifs with h
  · apply (finishBand_scale_moment p _ r x).trans
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show r.val - (r.val - d.val) ≤ d.val by omega)
  · rw [prepExpectation_pure]
    exact Real.sqrt_nonneg _

/-- The second prefix search controls even invalid proposals' verifier charge. -/
theorem primaryLeft_scale_moment (p : Fin n) (r : Fin (n + 1)) (x : CWord n V)
    (hup : bandEnd x p ≤ r.val) :
    prepExpectation (primaryLeft p r) x primaryVerifierScale ≤
      20 * Real.sqrt (bandSize x p) := by
  classical
  have hr : 0 < r.val := by have := (bandEnd_bounds x p).1; omega
  rw [primaryLeft, dif_pos hr, prepExpectation_bind]
  calc
    _ ≤ prepExpectation ((prefixEndpoint hr).pullback (leftWordIndex p r.val (by omega))) x
        (fun d => Real.sqrt (d.val : ℝ)) := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (primaryFinish_scale_moment p r d x)
        (prob_nonneg _ _ _)
    _ ≤ 20 * Real.sqrt (radiusAt (leftWord x p r.val (by omega)) r.val 0) :=
      prefixEndpoint_rootMoment hr _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast leftWord_radius_le_bandSize x p r.val _ hup))
      (by norm_num)

/-- All primary outputs, including erroneous ones, have bounded mean verifier scale. -/
theorem primaryAtPivot_scale_moment (p : Fin n) (x : CWord n V) :
    prepExpectation (primaryAtPivot p) x primaryVerifierScale ≤
      20 * Real.sqrt (bandSize x p) := by
  rw [primaryAtPivot, prepExpectation_bind]
  exact prepExpectation_le_of_support (primaryRight p) x _ _
    (fun d hd => primaryLeft_scale_moment p _ x (primaryRight_support p x d hd))

/-- Every positively supported erasure contains the selected pivot, even on error paths. -/
theorem primaryAtPivot_erase_support (p : Fin n) (x : CWord n V)
    (q : Fin n) (a b : Fin (n + 1))
    (ho : 0 < (primaryAtPivot p).prob x (PrimaryLabel.erase q a b)) :
    q = p ∧ a.val ≤ p.val ∧ p.val < b.val := by
  obtain ⟨d, hd, hl⟩ := bind_support (primaryRight p)
    (fun d => primaryLeft p (primaryRightEnd p d)) x (PrimaryLabel.erase q a b) ho
  unfold primaryLeft at hl
  split_ifs at hl with hr
  · obtain ⟨e, he, hf⟩ := bind_support _ _ x (PrimaryLabel.erase q a b) hl
    unfold primaryFinish at hf
    split_ifs at hf with hlong
    · obtain ⟨hq, ha, hb, hp⟩ := finishBand_erase_support p _ _ x q a b hf
      exact ⟨hq, by simpa [ha] using hp.1, by simpa [hb] using hp.2⟩
    · have hh := pure_support (.fail : PrimaryLabel n) (.erase q a b) x hf
      cases hh
  · have hh := pure_support (.fail : PrimaryLabel n) (.erase q a b) x hl
    cases hh
end MonoidProduct.ColoredInversion
