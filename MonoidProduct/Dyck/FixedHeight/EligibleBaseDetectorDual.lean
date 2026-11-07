import MonoidProduct.Dyck.FixedHeight.EligibleBase
import MonoidProduct.Dyck.M2.EligiblePromiseDetectorDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact high-reset versus bounded-volume zero-reset promise duals -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open QuantumQueryComplexity

/-- Closed-successor level-zero volume on the original physical input. -/
noncomputable abbrev localClosedVolume {n : ℕ} (x : M2Word n) (J : Window)
    (S : PublicMask) : ℕ := closedVolume (extendWord x) J S.starts

/-- Positive inputs have at least `R` resets, without a volume restriction.
Only zero-reset negative inputs are required to have volume at most `W`. -/
def EligibleDetectorPromise {n : ℕ} (J : Window) (S : PublicMask) (R W : ℕ)
    (x : M2Word n) : Prop :=
  R ≤ localResetCount x J S ∨ localResetCount x J S = 0 ∧ localClosedVolume x J S ≤ W

/-- The exact finite promise domain, queried through its original physical word. -/
abbrev EligibleDetectorInput (n : ℕ) (J : Window) (S : PublicMask) (R W : ℕ) :=
  {x : M2Word n // EligibleDetectorPromise J S R W x}

noncomputable instance eligibleDetectorInputFintype (n : ℕ) (J : Window)
    (S : PublicMask) (R W : ℕ) : Fintype (EligibleDetectorInput n J S R W) := by
  classical
  exact inferInstanceAs (Fintype {x : M2Word n // EligibleDetectorPromise J S R W x})

/-- A supplied checked eligible family yields a concrete promise dual. -/
theorem eligibleDetector_hasDualOn {n b R W : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (hF : F.Feasible) (K : ℝ)
    (hK : 0 < K) (hb : 0 < b) (hk : 0 < carrierSize J S) (hR : 0 < R)
    (hneg : ∀ x, eligiblePredicate J S x = false →
      F.load x ≤ K * Real.sqrt ((carrierSize J S : ℝ) + localClosedVolume x J S))
    (hpos : ∀ x, eligiblePredicate J S x = true →
      F.load x ≤ K * Real.sqrt ((b : ℝ) * carrierSize J S) /
        Real.sqrt (localResetCount x J S : ℝ)) :
    HasDualOn (fun x : EligibleDetectorInput n J S R W => x.val)
      (fun x => eligiblePredicate J S x.val)
      (eligibleDetectorDualCap K b (carrierSize J S) R W) := by
  classical
  apply hasDualOn_of_oriented_pos
    (u := fun x i a => F.vec x.val i a) (v := fun x i a => F.vec x.val i a)
  · intro x y hx hy
    exact hF x.val y.val hx hy
  · positivity
  · positivity
  · intro x hx
    change F.load x.val ≤ _
    have hxR : R ≤ localResetCount x.val J S := by
      rcases x.property with h | h
      · exact h
      · have := eligiblePredicate_true.mp hx
        omega
    apply (hpos x.val hx).trans
    apply div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by exact_mod_cast hR))
    exact Real.sqrt_le_sqrt (by exact_mod_cast hxR)
  · intro x hx
    change F.load x.val ≤ _
    have hxW : localClosedVolume x.val J S ≤ W := by
      rcases x.property with h | h
      · have := eligiblePredicate_false.mp hx
        omega
      · exact h.2
    apply (hneg x.val hx).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.sqrt_le_sqrt
    have hc : (localClosedVolume x.val J S : ℝ) ≤ W := by exact_mod_cast hxW
    linarith

end MonoidProduct.FixedHeight.CarrierBase
