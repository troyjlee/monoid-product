import MonoidProduct.Dyck.FixedHeight.EventSemantics

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace MonoidProduct.FixedHeight

set_option allowUnsafeReducibility true
attribute [local reducible] endpointShift upT downT midpointLift DyckTriple.compT

/-- The first edge is the midpoint lift of the empty walk at every height. -/
theorem general_midpointLift_start (k : ℕ) (b : Bool) :
    midpointLift (k := k) b b 1 = dyckLetter (k + 1) b := by
  cases b <;> simp [midpointLift, DyckNF.one_def, dyckLetter, endpointShift,
    upT, downT, DyckNF.oneT]

set_option maxHeartbeats 1000000 in
/-- Exact midpoint transition at arbitrary counter height. -/
theorem general_midpointLift_step (k : ℕ) (p : DyckNF k) (first last b : Bool) :
    midpointLift first last p * dyckLetter (k + 1) b =
      midpointLift first b (p * (if last = b then dyckLetter k b else 1)) := by
  cases k with
  | zero => exact midpointLift_step ⟨0, by omega⟩ p first last b
  | succ k =>
    cases p with
    | zero => cases first <;> cases last <;> cases b <;> simp [midpointLift]
    | live t =>
      have hl := t.lower
      have hu := t.upper
      have hk := t.budget
      cases first <;> cases last <;> cases b <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one] <;>
        simp only [midpointLift, dyckLetter, show 1 ≤ k + 1 by omega,
          show 1 ≤ k + 1 + 1 by omega, dite_true] <;>
        simp only [DyckNF.live_mul_live] <;>
        unfold DyckTriple.comp <;>
        simp only [endpointShift, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
        split_ifs <;>
        try { rfl } <;>
        try { apply congrArg DyckNF.live; apply DyckTriple.ext <;>
          simp [DyckTriple.compT, endpointShift, upT, downT] <;> omega } <;>
        simp_all [endpointShift, upT, downT] <;>
        try { omega } <;>
        split <;>
        split_ifs at * <;>
        simp_all only [DyckNF.live.injEq, reduceCtorEq] <;>
        subst_vars <;>
        try { apply congrArg DyckNF.live; apply DyckTriple.ext <;>
          simp [DyckTriple.compT, endpointShift, upT, downT] <;> omega } <;>
        simp_all [upT, downT] <;>
        try { omega } <;>
        split_ifs at * <;> simp_all <;> subst_vars <;>
        simp [DyckTriple.compT] <;> omega

private theorem general_midpointLift_tail (k : ℕ) (first a : Bool) (p : DyckNF k)
    (xs : List Bool) :
    midpointLift first a p * signProduct (k + 1) xs =
      midpointLift first (lastSign a xs) (p * signProduct k (junctionTail a xs)) := by
  induction xs generalizing a p with
  | nil => simp [signProduct, junctionTail, lastSign]
  | cons b xs ih =>
    simp only [signProduct_cons, ← mul_assoc]
    rw [general_midpointLift_step, ih]
    cases hab : (a == b) with
    | false =>
      have hne : a ≠ b := by simpa using hab
      simp only [junctionTail, hne, ite_false, mul_one, lastSign]
    | true =>
      have he : a = b := by simpa using hab
      simp only [junctionTail, he, ite_true, signProduct, List.map_cons,
        List.prod_cons, lastSign, mul_assoc]

/-- Exact midpoint reduction of a nonempty sign word. -/
theorem general_signProduct_eq_midpointLift (k : ℕ) (a : Bool) (xs : List Bool) :
    signProduct (k + 1) (a :: xs) =
      midpointLift a (lastSign a xs) (signProduct k (junctions (a :: xs))) := by
  have h := general_midpointLift_tail k a a 1 xs
  rw [general_midpointLift_start] at h
  simpa only [general_midpointLift_start, signProduct, List.map_cons, List.prod_cons,
    junctions, one_mul] using h

/-- A nonempty physical sign word is zero at the next height precisely when
its equal-junction derivative is zero at the previous height. -/
theorem general_signProduct_zero_iff_junctions (k : ℕ) (xs : List Bool) :
    signProduct (k + 1) xs = DyckNF.zero ↔
      signProduct k (junctions xs) = DyckNF.zero := by
  cases xs with
  | nil => simp [signProduct, junctions, DyckNF.one_def]
  | cons a xs => rw [general_signProduct_eq_midpointLift, midpointLift_eq_zero]


end MonoidProduct.FixedHeight
