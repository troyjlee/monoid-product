import MonoidProduct.Tropical.ExactHistorySupport
import MonoidProduct.Tropical.ExactHistoryRandom

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Supported finite public-seed histories

Orthogonal square-root probability weighting preserves both actual physical
support families. Only positive-probability seeds contribute support, and
loads are their inputwise expectation. The seed law is input-independent;
every seed's exact transcript must determine the same final output.
-/

namespace MonoidProduct.Tropical.ExactHistory

open QuantumQueryComplexity
open scoped BigOperators

variable {I S X A O R : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq O] [Fintype R]

/-- Original coordinates used on this input by at least one nonzero-weight
public seed. Zero-probability procedures contribute no support. -/
def activeSeedSupport (p : R → ℝ) (s : R → X → Set I) (x : X) : Set I :=
  {i | ∃ r, p r ≠ 0 ∧ i ∈ s r x}

/-- A finite normalized public-seed mixture preserves the union of actual
input-dependent supports and the expected loads, with no extra output mask. -/
theorem HasSupportedProfile.average {read : X → I → S} {f : X → O}
    (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (s : R → X → Set I) (c : R → X → ℝ)
    (h : ∀ r, HasSupportedProfile read f (s r) (c r)) :
    HasSupportedProfile read f (activeSeedSupport p s) (fun x => ∑ r, p r * c r x) := by
  choose K hK Q hQ hS using h
  let := hK
  refine ⟨Σ r, K r, inferInstance, averageDual p hp hprob Q, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [averageDual_sum_u_sq]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((hQ r).1 x) (hp r)
  · intro x
    rw [averageDual_sum_v_sq]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((hQ r).2 x) (hp r)
  · intro x i q hi
    by_cases hzero : p q.1 = 0
    · simp [averageDual, hzero]
    · have hnot : i ∉ s q.1 x := fun hs => hi ⟨q.1, hzero, hs⟩
      obtain ⟨hu, hv⟩ := hS q.1 x i q.2 hnot
      simp [averageDual, hu, hv]

/-- Randomized exact histories retain only the selected stage supports on the
actual input for each nonzero-weight seed. One final mask costs factor two;
there is no worst-case-over-seeds replacement or bounded-error premise. -/
theorem supported_publicSeed_output [Fintype A] {m : ℕ}
    {read : X → I → S} (answer : R → Fin m → X → A) (a₀ : A)
    (c : R → Fin m → X → ℝ) (s : R → Fin m → X → Set I)
    (p : R → ℝ) (g : X → O) (T : X → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (hlocal : ∀ (r : R) (j : Fin m) (t : Fin m → A),
      HasSupportedProfile (fiberRead read (preTrans (answer r) a₀ j.val) t)
        (fun z => answer r j z.val) (fun z => s r j z.val) (fun z => c r j z.val))
    (hdet : ∀ r x y, (fun j => answer r j x) = (fun j => answer r j y) → g x = g y)
    (hbudget : ∀ x, ∑ r, p r * (∑ j, c r j x) ≤ T x) :
    HasSupportedProfile read g
      (activeSeedSupport p (fun r x => ⋃ j, s r j x)) (fun x => 2 * T x) := by
  have hseed (r : R) : HasSupportedProfile read g (fun x => ⋃ j, s r j x)
      (fun x => 2 * ∑ j, c r j x) :=
    (supported_transcript (answer r) a₀ (c r) (s r) (hlocal r)).output g (hdet r)
  apply (HasSupportedProfile.average p hp hprob _ _ hseed).mono
  · intro x
    calc
      (∑ r, p r * (2 * ∑ j, c r j x)) =
          2 * ∑ r, p r * (∑ j, c r j x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 2 * T x := mul_le_mul_of_nonneg_left (hbudget x) (by norm_num)
  · exact fun _ => Set.Subset.refl _

end MonoidProduct.Tropical.ExactHistory
