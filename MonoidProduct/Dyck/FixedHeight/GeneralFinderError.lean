import MonoidProduct.Dyck.FixedHeight.GeneralFinderCrossingCost
import Mathlib.Data.List.Forall2

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Summable measured errors for the height-parametric physical finder -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Indexed crossing lists sum their actual canonical source error bounds. -/
theorem crossingList_correct_ofFn {q n m : ℕ} (B : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (x : Word n)
    (Ps : Fin m → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (ss : Fin m → Option (SourceHull n)) (errs : Fin m → ℝ)
    (hnon : ∀ r, 0 ≤ errs r) (hgood : ∀ r, 1-errs r ≤ (Ps r).prob x (ss r)) :
    1-((∑ r, errs r)+m*(5*(1/8:ℝ)^(t+3))) ≤
      (crossingList B right J S hhi W t (List.ofFn Ps)).prob x
        (crossingListSpec q right J S hhi W x (List.ofFn ss)) := by
  have hg : List.Forall₂ (fun P z => 1-z.2 ≤ P.prob x z.1)
      (List.ofFn Ps) ((List.ofFn ss).zip (List.ofFn errs)) := by
    rw [List.forall₂_iff_get]
    constructor
    · simp
    · intro i hi hi'
      simpa using hgood ⟨i, by simpa using hi⟩
  have hn : ∀ e ∈ List.ofFn errs, 0 ≤ e := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hnon i
  simpa only [List.sum_ofFn, List.length_ofFn] using
    crossingList_correct B right J S hhi W t x (List.ofFn Ps) (List.ofFn ss)
      (List.ofFn errs) hn hg (by simp)

/-- Height-dependent error coefficient. Physical depth always retains the same
geometric ratio, while lower-height source errors enter only linearly. -/
noncomputable def errorCoefficient (D q : ℕ) : ℝ :=
  4*(2*D+q+1+∑ r : Fin q, errorCoefficient D r.val)
termination_by q
decreasing_by exact r.isLt

/-- The height-dependent canonical error coefficient is nonnegative. -/
theorem errorCoefficient_nonneg (D q : ℕ) : 0 ≤ errorCoefficient D q := by
  rw [errorCoefficient]
  have hs : 0 ≤ ∑ r : Fin q, errorCoefficient D r.val :=
    Finset.sum_nonneg (fun r _ => errorCoefficient_nonneg D r.val)
  positivity
termination_by q
decreasing_by exact r.isLt

/-- A native pivot's error is bounded by the common geometric physical budget. -/
theorem pivotError_le (t : ℕ) : 5*(1/8:ℝ)^(t+3) ≤ (1/4:ℝ)^t := by
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1/8:ℝ) ≤ 1/4) t
  rw [pow_add]
  norm_num
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) t]

/-- The error recurrence is affine with an absolute factor five per height. -/
theorem errorCoefficient_succ (D q : ℕ) :
    errorCoefficient D (q+1) = 5*errorCoefficient D q+4 := by
  have hq : errorCoefficient D q = 4*(2*D+q+1+∑ r : Fin q, errorCoefficient D r.val) := by
    rw [errorCoefficient]
  rw [errorCoefficient, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
  rw [hq]
  ring

/-- Closed error coefficient: logarithmic confidence overhead is only linear
in height plus the logarithm of the public spacing allowance. -/
theorem errorCoefficient_closed (D q : ℕ) :
    errorCoefficient D q+1 = (8*D+5)*5^q := by
  induction q with
  | zero => rw [errorCoefficient]; simp; ring
  | succ q ih => rw [errorCoefficient_succ, pow_succ]; nlinarith

end MonoidProduct.FixedHeight.GeneralFinder
