import MonoidProduct.Tropical.LongProduct.Boolean
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The masked decision recurrence

We represent a test by its decomposition on the two halves of a word.
The description is on fibres, so different outcomes of an earlier
boundary computation may have different recursive subproblems.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real

variable {w h : ℕ} {V S : ℝ}

/-- The unnormalized cost at a node of height h. V bounds the cost
of the boundary record, S that of a middle test, per square root of time. -/
def testCost (w h : ℕ) (V S : ℝ) :=
  √((2 : ℝ) ^ h) * (1 + h * V + √((w : ℝ) * h) * S)

private lemma cost_pos (hV : 0 ≤ V) (hS : 0 < S) : 0 < testCost w h V S := by
  unfold testCost
  positivity

private def orCost (w h : ℕ) (V S : ℝ) :=
  √((2 : ℝ) ^ (h + 1)) * (1 + h * V + √((w : ℝ) * (h + 1 : ℕ)) * S)

private def childCost (w h : ℕ) (V S : ℝ) : Bool ⊕ Fin w → ℝ :=
  Sum.elim (fun _ => testCost w h V S) (fun _ => √((2 : ℝ) ^ (h + 1)) * S)

private lemma child_budget (w h : ℕ) (hV : 0 ≤ V) (hS : 0 < S) :
    ∑ i, childCost w h V S i ^ 2 ≤ orCost w h V S ^ 2 := by
  simp only [childCost, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_bool, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (1 + (h : ℝ) * V + √((w : ℝ) * h) * S) ^ 2 + w * S ^ 2 ≤
      (1 + (h : ℝ) * V + √((w : ℝ) * (h + 1 : ℕ)) * S) ^ 2 := by
    have hs : √((w : ℝ) * h) ≤ √((w : ℝ) * (h + 1 : ℕ)) := by gcongr; omega
    have hmul := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 2 * (1 + (h : ℝ) * V) * S by positivity)
    have h₁ := sq_sqrt (show 0 ≤ (w : ℝ) * h by positivity)
    have h₂ := sq_sqrt (show 0 ≤ (w : ℝ) * (h + 1 : ℕ) by positivity)
    have hm := congrArg (fun x : ℝ => x * S ^ 2) h₁
    have hn := congrArg (fun x : ℝ => x * S ^ 2) h₂
    push_cast at *
    nlinarith only [hm, hn, hmul]
  unfold orCost testCost
  rw [mul_pow (√((2 : ℝ) ^ h)), mul_pow (√((2 : ℝ) ^ (h + 1))),
    mul_pow (√((2 : ℝ) ^ (h + 1))), sq_sqrt (by positivity), sq_sqrt (by positivity),
    pow_succ (2 : ℝ) h]
  norm_num only [Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (2 : ℝ) ^ h * 2 by positivity)]

variable {I σ : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]

/-- A leaf has a unit-cost test. An internal node first obtains a
descriptor, then ORs two child predicates and w middle predicates.
Unused middle coordinates can be constant false. -/
def TestTree (w : ℕ) (V S : ℝ) : (h : ℕ) → {X : Type} → [Fintype X] →
    [DecidableEq X] → (X → I → σ) → (X → Bool) → Prop
  | 0, _, _, _, read, f => HasDualOn read f 1
  | h + 1, X, _, _, read, f =>
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (g : X → O),
      HasDualOn read g (√((2 : ℝ) ^ (h + 1)) * V) ∧
      ∀ d, ∃ p : Fiber g d → Bool ⊕ Fin w → Bool,
        (∀ x, f x.val = anyBit (p x)) ∧
        (∀ b, TestTree w V S h (fiberRead read g d) (fun x => p x (.inl b))) ∧
        ∀ i, HasDualOn (fiberRead read g d) (fun x => p x (.inr i))
          (√((2 : ℝ) ^ (h + 1)) * S)

/-- The two halves share the entire Euclidean budget of the previous
level. Only the middle term accumulates under a square root. -/
theorem TestTree.dual {X : Type} [Fintype X] [DecidableEq X]
    {read : X → I → σ} {f : X → Bool} (ht : TestTree w V S h read f)
    (hV : 0 ≤ V) (hS : 0 < S) :
    HasDualOn read f (testCost w h V S) := by
  induction h generalizing X with
  | zero => simpa [TestTree, testCost] using ht
  | succ h ih =>
    rw [TestTree] at ht
    obtain ⟨O, inst, dec, g, hg, hh⟩ := ht
    have e : testCost w (h + 1) V S =
        √((2 : ℝ) ^ (h + 1)) * V + orCost w h V S := by
      unfold testCost orCost
      push_cast
      ring
    rw [e]
    apply bool_after_record hg
    intro d
    obtain ⟨p, hp, hb, hi⟩ := hh d
    have hc (i : Bool ⊕ Fin w) : 0 < childCost w h V S i := by
      cases i
      · exact cost_pos hV hS
      · change 0 < √((2 : ℝ) ^ (h + 1)) * S
        positivity
    simp_rw [hp]
    apply weighted_or p hc (by unfold orCost; positivity) (child_budget _ _ hV hS)
    rintro (b | i)
    · exact ih (hb b)
    · exact hi i

end MonoidProduct.Tropical.LongProduct
