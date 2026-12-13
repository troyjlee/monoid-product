import MonoidProduct.Tropical.Defs
import MonoidProduct.Tropical.LongProduct.GroupTesting
import MonoidProduct.Tropical.LongProduct.MaskedTest
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Batched improvement tests for tropical scores

Fix a mask of items. Each column has a maximum score among these items.
Two terminal shifts turn a subset of the columns into two scalar tests.
The first covers finite thresholds and the second covers bottom thresholds.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Real GroupTesting

variable {I σ X J : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]
  [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Nonempty J]
  {read : X → I → σ} {w h : ℕ} {V S : ℝ}

/-- Max-plus dot product of a score row and a terminal column. -/
def score (z v : J → Trop) : Trop := Finset.univ.sup fun j => z j + v j

/-- The finite thresholds, translated to zero. -/
def shift (D : J → Bool) (c : J → Trop) (j : J) : Trop :=
  if D j then WithBot.map Neg.neg (c j) else ⊥

/-- The bottom thresholds, for which only reachability matters. -/
def reachable (D : J → Bool) (c : J → Trop) (j : J) : Trop :=
  if D j = true ∧ c j = ⊥ then 0 else ⊥

private lemma two_tests (D : Bool) (c z : Trop) :
    (c < z ∧ D = true) ↔
      (0 : Trop) < z + (if D then WithBot.map Neg.neg c else ⊥) ∨
      (⊥ : Trop) < z + (if D = true ∧ c = ⊥ then 0 else ⊥) := by
  cases D
  · simp
  cases c using WithBot.recBotCoe
  · simp
  case coe a =>
    cases z using WithBot.recBotCoe
    · simp
    case coe b =>
      simp only [↓reduceIte, WithBot.map_coe, WithBot.coe_lt_coe, ← WithBot.coe_add,
        WithBot.coe_ne_bot, and_false, WithBot.add_bot, not_lt_bot, or_false, and_true]
      rw [← WithBot.coe_zero, WithBot.coe_lt_coe]
      constructor <;> intro h <;> linarith

private lemma score_gt (z v : J → Trop) (t : Trop) :
    t < score z v ↔ ∃ j, t < z j + v j := by
  simp [score, Finset.lt_sup_iff]

/-- A subset OR is a pair of masked scalar comparisons. No bound or
integrality condition on the weights is needed. -/
theorem rectangle_hit (D : J → Bool) (c z : J → Trop) :
    hit (fun j => decide (c j < z j)) D =
      (decide (0 < score z (shift D c)) || decide (⊥ < score z (reachable D c))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit, decide_eq_true_eq, Bool.or_eq_true, score_gt]
  rw [← exists_or]
  exact exists_congr fun j => two_tests (D j) (c j) (z j)

/-- One mask returns the whole improvement vector at square-root cost
in the number of columns. All subset tests use the original promise. -/
theorem improvements {b : ℝ} (z : X → J → Trop) (c : J → Trop) (hb : 0 ≤ b)
    (ht : ∀ (v : J → Trop) (t : Trop),
      HasDualOn read (fun x => decide (t < score (z x) v)) b) :
    HasDualOn read (fun x j => decide (c j < z x j)) ((b + b) * (4 * radius J)) := by
  apply recover _ (add_nonneg hb hb)
  intro D
  apply bool_of_determined ((ht (shift D c) 0).pair (ht (reachable D c) ⊥))
  intro x y he
  rw [rectangle_hit, rectangle_hit]
  exact congrArg (fun v : Bool × Bool => v.1 || v.2) he

/-- The masked decision tree and group testing estimates combined. -/
theorem tree_improvements (z : X → J → Trop) (c : J → Trop)
    (hV : 0 ≤ V) (hS : 0 < S)
    (ht : ∀ (v : J → Trop) (t : Trop),
      TestTree w V S h read (fun x => decide (t < score (z x) v))) :
    HasDualOn read (fun x j => decide (c j < z x j))
      (8 * √(Fintype.card J : ℝ) * testCost w h V S) := by
  have hb : 0 ≤ testCost w h V S := by unfold testCost; positivity
  refine (improvements z c hb (fun v t => (ht v t).dual hV hS)).mono ?_
  unfold radius
  exact le_of_eq (by ring)

end MonoidProduct.Tropical.LongProduct
