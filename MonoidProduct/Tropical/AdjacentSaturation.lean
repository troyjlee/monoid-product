import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
set_option linter.style.header false

/-!
# Adjacent saturated blocks: the scalar reduction

This is the finite-valued algebra in `constant.tex`, equations `eq:ut-self-cross`
and `eq:ut-neighbor-identity`. It proves that self-saturation reduces every
ordered positive cross to an adjacent positive cross, with no dependence on the
number of coordinates. The self-cross inequality is derived from two explicit
switching/subpath inequalities. The actual-product switching inequalities
and simultaneous contextual deletion are proved separately in `PureSwitching`
and `ContextualDeletion`. This file supplies the scalar adjacent reduction.
-/

namespace MonoidProduct.Tropical.AdjacentSaturation

/-- The cancellation step in the self-cross bound. In the paper, `a`, `b`, `d`
are the entries `(1,k-1)`, `(2,k)`, `(2,k-1)`, and `p` is `(2,t)`.
All six entries here are finite real numbers. -/
theorem widest_le_selfCross {a b d p r c : ℝ}
    (hanti : a + p ≤ r + d) (hsub : b ≤ p + c) :
    a + b - d ≤ r + c := by
  linarith

/-- Strict saturation of the widest bound gives a positive self-cross,
provided the two displayed switching/subpath inequalities hold. -/
theorem selfCross_of_saturation {a b d p r c τ : ℝ}
    (hanti : a + p ≤ r + d) (hsub : b ≤ p + c)
    (hsat : τ < a + b - d) : τ < r + c :=
  lt_of_lt_of_le hsat (widest_le_selfCross hanti hsub)

/-- An ordered pair of distinct blocks has a positive cross at some coordinate.
Only block indices below `n` occur; the coordinate type may have any size. -/
def HasCross {T : Type*} (n : ℕ) (r c : ℕ → T → ℝ) (τ : ℝ) : Prop :=
  ∃ i j t, i < j ∧ j < n ∧ τ < r i t + c j t

/-- A positive cross between two consecutive blocks. -/
def HasAdjacentCross {T : Type*} (n : ℕ) (r c : ℕ → T → ℝ) (τ : ℝ) : Prop :=
  ∃ i t, i + 1 < n ∧ τ < r i t + c (i + 1) t

/-- In the absence of adjacent positive crosses, weak self-saturation makes
all row coordinates nondecreasing along the block sequence. -/
theorem row_mono_of_no_adjacent {T : Type*} {n : ℕ} {r c : ℕ → T → ℝ} {τ : ℝ}
    (hself : ∀ i, i < n → ∀ t, τ ≤ r i t + c i t)
    (hadj : ∀ i, i + 1 < n → ∀ t, r i t + c (i + 1) t ≤ τ)
    {i j : ℕ} (hij : i ≤ j) (hjn : j < n) (t : T) : r i t ≤ r j t := by
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases heq : i = j + 1
      · subst i
        exact le_rfl
      · have hprev : r i t ≤ r j t := ih (by omega) (by omega)
        have ha := hadj j hjn t
        have hs := hself (j + 1) hjn t
        linarith

/-- Every ordered cross is nonpositive if all adjacent crosses are nonpositive
and every block is weakly self-saturated. -/
theorem cross_le_of_no_adjacent {T : Type*} {n : ℕ} {r c : ℕ → T → ℝ} {τ : ℝ}
    (hself : ∀ i, i < n → ∀ t, τ ≤ r i t + c i t)
    (hadj : ∀ i, i + 1 < n → ∀ t, r i t + c (i + 1) t ≤ τ)
    {i j : ℕ} (hij : i < j) (hjn : j < n) (t : T) : r i t + c j t ≤ τ := by
  have hj : j - 1 + 1 = j := by omega
  have hm := row_mono_of_no_adjacent hself hadj (i := i) (j := j - 1)
    (by omega) (by omega) t
  have ha := hadj (j - 1) (by omega) t
  rw [hj] at ha
  linarith

/-- The adjacent-block reduction, valid also under weak self-saturation.
There is no cardinality, nonemptiness, or finiteness assumption on coordinates. -/
theorem hasCross_iff_hasAdjacentCross {T : Type*} {n : ℕ}
    {r c : ℕ → T → ℝ} {τ : ℝ}
    (hself : ∀ i, i < n → ∀ t, τ ≤ r i t + c i t) :
    HasCross n r c τ ↔ HasAdjacentCross n r c τ := by
  constructor
  · rintro ⟨i, j, t, hij, hjn, hpos⟩
    by_contra h
    have hadj : ∀ a, a + 1 < n → ∀ u, r a u + c (a + 1) u ≤ τ := by
      intro a ha u
      exact le_of_not_gt (fun hgt => h ⟨a, u, ha, hgt⟩)
    exact (not_lt_of_ge (cross_le_of_no_adjacent hself hadj hij hjn t)) hpos
  · rintro ⟨i, t, hin, hpos⟩
    exact ⟨i, i + 1, t, by omega, hin, hpos⟩

/-- Internally positive blocks can be retained as arbitrary vertex flags.
Replacing the all-pairs disjunct by the adjacent disjunct is exact on all inputs. -/
theorem internal_or_cross_iff {T : Type*} {n : ℕ} {r c : ℕ → T → ℝ} {τ : ℝ}
    (hself : ∀ i, i < n → ∀ t, τ ≤ r i t + c i t) (internal : Prop) :
    (internal ∨ HasCross n r c τ) ↔ (internal ∨ HasAdjacentCross n r c τ) := by
  rw [hasCross_iff_hasAdjacentCross hself]

/-- Without self-saturation the reduction is false, already for three blocks
and one coordinate: `r=(0,-10,-10)` and `c=(-10,-10,1)`. -/
theorem unsaturated_counterexample :
    let r : ℕ → Unit → ℝ := fun i _ => if i = 0 then 0 else -10
    let c : ℕ → Unit → ℝ := fun i _ => if i = 2 then 1 else -10
    HasCross 3 r c 0 ∧ ¬ HasAdjacentCross 3 r c 0 := by
  dsimp
  constructor
  · exact ⟨0, 2, (), by norm_num, by norm_num, by norm_num⟩
  · rintro ⟨i, t, hi, h⟩
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> norm_num at h

end MonoidProduct.Tropical.AdjacentSaturation
