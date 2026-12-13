import MonoidProduct.Tropical.LongProduct.SparseMasks
import MonoidProduct.Tropical.LongProduct.Improvements
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Simultaneous sparse recovery from masked tropical comparisons

Every column uses the same family of public item masks. The separation
argument gives exact lists on the sparse promise, even for tied values.
Once their scores are known the lists determine the updated maxima.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset QuantumQueryComplexity Real

variable {I σ X α J : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]
  [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype α] [DecidableEq α] {read : X → I → σ}
  {w h s L : ℕ} {V S : ℝ}

/-- Maxima in a mask, one per column. -/
def masked (Z : X → α → J → Trop) (M : Finset α) (x : X) (j : J) :=
  M.sup (fun i => Z x i j)

/-- All strict improvements over the thresholds frozen at the start of
the batch. -/
def improving (Z : X → α → J → Trop) (c : J → Trop) (x : X) (j : J) :=
  univ.filter fun i => c j < Z x i j

private lemma test_hit (Z : X → α → J → Trop) (M : Finset α) (c : J → Trop)
    (x : X) (j : J) :
    c j < masked Z M x j ↔ ∃ i ∈ M, i ∈ improving Z c x j := by
  simp [masked, Finset.lt_sup_iff, improving]

/-- A deterministic alternative to random masks. No extra failure
probability or amplification is incurred at this stage. -/
theorem sparse_recovery (Z : X → α → J → Trop) (c : J → Trop)
    (hL : Fintype.card α ≤ 2 ^ L) (hs : ∀ x j, (improving Z c x j).card ≤ s)
    (hV : 0 ≤ V) (hS : 0 < S)
    (ht : ∀ (M : Finset α) (v : J → Trop) (t : Trop),
      TestTree w V S h read (fun x => decide (t < score (masked Z M x) v))) :
    HasDualOn read (improving Z c)
      ((2 * ((s : ℝ) * L + 1)) ^ 2 * (8 * √(Fintype.card J : ℝ) * testCost w h V S)) := by
  obtain ⟨n, hn, mask, hm⟩ := separating_masks s hL
  let F (i : Fin n) (x : X) (j : J) := decide (c j < masked Z (mask i) x j)
  have hd := hasDualOn_family F (fun _ => false)
    (fun i => tree_improvements (masked Z (mask i)) c hV hS (ht (mask i)))
  have hc : 0 ≤ 8 * √(Fintype.card J : ℝ) * testCost w h V S := by
    unfold testCost
    positivity
  refine hd.ofKer ?_ |>.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc)
  intro x y
  constructor
  · intro he
    funext j
    apply hm.distinguishes (hs x j) (hs y j)
    intro i
    have h := congrFun (congrFun he i) j
    rw [← test_hit, ← test_hit]
    simpa only [F, decide_eq_decide] using h
  · intro he
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [F, decide_eq_true_eq, test_hit, he]

/-- Evaluating just the improvements gives the same updated maximum
as evaluating every item in the batch. -/
theorem update_max (Z : X → α → J → Trop) (c : J → Trop) (x : X) (j : J) :
    c j ⊔ masked Z (improving Z c x j) x j = c j ⊔ masked Z univ x j := by
  apply le_antisymm
  · exact sup_le_sup le_rfl (Finset.sup_mono (subset_univ _))
  · refine sup_le le_sup_left (Finset.sup_le fun i hi => ?_)
    by_cases ht : c j < Z x i j
    · exact le_sup_of_le_right (Finset.le_sup (f := fun i => Z x i j)
        (mem_filter.mpr ⟨hi, ht⟩))
    · exact le_sup_of_le_left (le_of_not_gt ht)

end MonoidProduct.Tropical.LongProduct
