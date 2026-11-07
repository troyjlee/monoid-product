import MonoidProduct.Stock.ColoredContinuationFamilyDefs

/-!
# Expected load of the concrete weighted erasure family

The actual auxiliary preparation is sampled independently inside a fixed primary
label. Its exact first and second moments pay for the selected positive child's
reciprocal norm weight. The selected child never depends on auxiliary outcomes.
-/
namespace MonoidProduct.ColoredInversion

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open StochasticWeights
open scoped BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Any large valid erasure has the target saving on every auxiliary outcome,
including empty-child boundary cases. -/
theorem weightedErasureFamily_large_saving {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : n ≤ 8 * (r.val - l.val))
    (a : AuxLabel n) (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    (weightedErasureFamily l r a L R).load x ≤ profile B x - B * potential x / n / 10 := by
  by_cases hboth : 0 < l.val ∧ r.val < n
  · have hlen := erasureRealLengths_pos_of_children hboth
    cases hx : CIP n x with
    | false =>
        have hh := weightedErasureFamily_negative_load_le l r a L R x hx hL hR
        rw [erasureWeights_eq_gamma l r a hboth] at hh
        exact hh.trans (valid_large_negative_continuation hB hn x p l r hv hd hlen
          (erasureSampleVector l r a) (erasureSampleVector_mem_unit l r a))
    | true =>
        have hh := weightedErasureFamily_positive_load_le l r a L R x hx hL hR
        rw [erasureWeights_eq_gamma l r a hboth] at hh
        exact hh.trans (valid_large_positive_continuation hB hn x p l r hv hd hlen
          (erasureSampleVector l r a) (erasureSampleVector_mem_unit l r a)
          (erasureSelectedChild x l))
  · by_cases hl : l.val = 0
    · apply (weightedErasureFamily_load_le_right_of_left_empty l r a L R x hl hL hR).trans
      apply valid_large_single_child_continuation hB hn x p l r hv hd
      simp [erasureRemaining, erasureLengths]
    · have hr : n - r.val = 0 := by omega
      apply (weightedErasureFamily_load_le_left_of_right_empty l r a L R x hr hL hR).trans
      apply valid_large_single_child_continuation hB hn x p l r hv hd
      simp [erasureRemaining, erasureLengths]

/-- Actual auxiliary sampling preserves the uniform physical saving for every
valid primary erasure, on both sides of the oriented dual. -/
theorem weightedErasureFamily_expected_load {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r))
    (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    prepExpectation (erasureSamples l r) x (fun a => (weightedErasureFamily l r a L R).load x) ≤
      profile B x - B * potential x / n / 10 := by
  by_cases hd : 8 * (r.val - l.val) ≤ n
  · have hboth : 0 < l.val ∧ r.val < n := by
      have h0 := valid_small_erasure_child_pos hn x p l r hv hd 0
      have h1 := valid_small_erasure_child_pos hn x p l r hv hd 1
      change 0 < l.val at h0
      change 0 < n - r.val at h1
      omega
    cases hx : CIP n x with
    | false =>
        apply prepExpectation_le_of_support
        intro a _
        have hh := weightedErasureFamily_negative_load_le l r a L R x hx hL hR
        rw [erasureWeights_eq_gamma l r a hboth] at hh
        exact hh.trans (valid_small_negative_continuation hB hn x p l r hv hd
          (erasureSampleVector l r a) (erasureSampleVector_mem_unit l r a))
    | true =>
        apply le_trans (expect_mono (fun a => (erasureSamples l r).prob_nonneg x a)
          (fun a => weightedErasureFamily_positive_load_le l r a L R x hx hL hR))
        simp_rw [erasureWeights_eq_gamma l r _ hboth]
        exact valid_small_positive_continuation ((erasureSamples l r).prob x) hB hn
          x p l r hv hd (erasureSampleVector l r)
          (fun a => (erasureSamples l r).prob_nonneg x a) ((erasureSamples l r).sum_prob x)
          (erasureSampleVector_mem_unit l r) (erasureSamples_mean l r x)
          (erasureSamples_second_moment l r x) (erasureSelectedChild x l)
  · apply prepExpectation_le_of_support
    intro a _
    exact weightedErasureFamily_large_saving hB hn x p l r hv (by omega) a L R hL hR

end MonoidProduct.ColoredInversion
