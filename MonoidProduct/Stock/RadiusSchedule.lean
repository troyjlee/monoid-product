import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Fine geometric schedules for upward radius estimation

The certified tests use lengths `v+1`, with
`v ← v + max(1, floor(v/40000))`. This file checks the integer rounding,
nearby first-useful scale, and square-root cap accounting. These are
schedule facts, not assumptions about a search oracle.
-/

namespace MonoidProduct.ColoredInversion.RadiusSchedule

/-- The next fine geometric test parameter before clipping to the endpoint. -/
def next (v : ℕ) : ℕ := v + max 1 (v / 40000)

/-- Every step strictly advances, even before its geometric regime. -/
theorem lt_next (v : ℕ) : v < next v := by unfold next; omega

/-- No positive schedule step grows by more than a factor of two. -/
theorem next_le_double {v : ℕ} (hv : 1 ≤ v) : next v ≤ 2 * v := by
  have hd := Nat.div_le_self v 40000
  unfold next
  omega

/-- Integer rounding still gives a fixed multiplicative growth factor. -/
theorem growth (v : ℕ) : v ≤ 80000 * (next v - v) := by
  have hr := Nat.mod_lt v (by norm_num : 0 < 40000)
  have he := Nat.mod_add_div v 40000
  unfold next
  omega

/-- A non-unit step overshoots an integer target by at most its relative step. -/
theorem first_useful_le {v r : ℕ} (hvr : v < r) (hrnext : r ≤ next v) :
    (next v : ℝ) ≤ (1 + 1 / 40000 : ℝ) * r := by
  by_cases hd : v / 40000 ≤ 1
  · have he : next v = v + 1 := by unfold next; omega
    have ht : next v = r := by omega
    rw [ht]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  · have hdiv := Nat.div_mul_le_self v 40000
    have he : next v = v + v / 40000 := by unfold next; omega
    have hv' : (v : ℝ) ≤ r := by exact_mod_cast hvr.le
    have hd' : (v / 40000 : ℕ) * (40000 : ℝ) ≤ v := by exact_mod_cast hdiv
    rw [he, Nat.cast_add]
    nlinarith

/-- The square-root charge of a test is paid by the increase in the next
square-root scale, with one fixed absolute coefficient. -/
theorem sqrt_step_budget {v : ℕ} (hv : 1 ≤ v) :
    Real.sqrt (v : ℝ) ≤ 240000 * (Real.sqrt (next v : ℝ) - Real.sqrt (v : ℝ)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have ha := Real.sqrt_pos.mpr hv0
  have hb := Real.sqrt_nonneg (next v : ℝ)
  have ea := Real.sq_sqrt hv0.le
  have eb := Real.sq_sqrt (Nat.cast_nonneg (next v) : (0 : ℝ) ≤ next v)
  have hn : v ≤ next v := (lt_next v).le
  have hg : (v : ℝ) ≤ 80000 * ((next v : ℝ) - v) := by
    have h := growth v
    exact_mod_cast h
  have hd : (next v : ℝ) ≤ 2 * v := by exact_mod_cast next_le_double hv
  have hab : Real.sqrt (v : ℝ) ≤ Real.sqrt (next v : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hb2 : Real.sqrt (next v : ℝ) ≤ 2 * Real.sqrt (v : ℝ) := by nlinarith
  have hx := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb2)
  apply le_of_mul_le_mul_left (a := Real.sqrt (v : ℝ)) _ ha
  nlinarith

/-- The un-clipped sequence starting at one. -/
def point : ℕ → ℕ
  | 0 => 1
  | k + 1 => next (point k)

/-- Every scheduled parameter is positive. -/
theorem point_pos (k : ℕ) : 1 ≤ point k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (lt_next _).le

/-- The complete finite query charge telescopes with no logarithmic overhead. -/
theorem sum_sqrt_point (m : ℕ) :
    (∑ k ∈ Finset.range m, Real.sqrt (point k : ℝ)) ≤
      240000 * (Real.sqrt (point m : ℝ) - 1) := by
  induction m with
  | zero => simp [point]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have h := sqrt_step_budget (point_pos m)
      change Real.sqrt (point m : ℝ) ≤
        240000 * (Real.sqrt (point (m + 1) : ℝ) - Real.sqrt (point m : ℝ)) at h
      linarith

end MonoidProduct.ColoredInversion.RadiusSchedule
