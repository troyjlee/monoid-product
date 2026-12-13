import MonoidProduct.Tropical.LongProduct.LeafValue
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# A width step without an algorithmic assumption

This version batches time slots for a single scalar. The p + q
factor in the recurrence pays for computing each component of the two
boundary vectors by a separate narrower scalar call.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] {read : X → I → σ}
  {h H p q k : ℕ} {C D : ℝ}

/-- Number of random halving stages on at most 2^H items. -/
def rounds (H : ℕ) := 2 * H + 8

/-- There are enough halving stages for a single column of time slots. -/
lemma rounds_large (hh : h ≤ H) :
    16 * (Fintype.card (Slot h) + rounds H * Fintype.card Unit) ≤ 2 ^ rounds H := by
  have hr : rounds H ≤ 8 * 2 ^ H := by
    unfold rounds
    clear hh
    induction H with
    | zero => norm_num
    | succ H ih => rw [pow_succ]; omega
  rw [card_slot, Fintype.card_unit, mul_one]
  calc
    _ ≤ 16 * (2 ^ H + 8 * 2 ^ H) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_right (by decide) hh) hr)
    _ ≤ 2 ^ (H + 8) := by rw [pow_add]; norm_num; omega
    _ ≤ 2 ^ rounds H := Nat.pow_le_pow_right (by decide) (by unfold rounds; omega)

/-- Cost factor for batched numerical optimization. -/
def batchFactor (H : ℕ) : ℝ :=
  54 * rounds H * ((2 * ((rounds H : ℝ) * H + 1)) ^ 2 * (1 + H) +
    3 * rounds H * (3 + H))

/-- The complete polynomial in the log length paid at one width split. -/
def overhead (H : ℕ) : ℝ := 3 * (2 + batchFactor H)

/-- The componentwise overhead is at least one. -/
lemma overhead_ge_one (H : ℕ) : 1 ≤ overhead H := by
  have hb : 0 ≤ batchFactor H := by unfold batchFactor; positivity
  unfold overhead
  linarith

private lemma cross_arithmetic (hh : h ≤ H) (hd : 1 ≤ D) :
    54 * rounds H * (maskCost H (rounds H) (duration h * (1 + h * D)) +
      3 * (rounds H * (duration h * (3 + h * D)))) ≤
      duration h * (batchFactor H * D) := by
  have ht := duration_pos h
  have he : (h : ℝ) ≤ H := by exact_mod_cast hh
  have hD : 0 ≤ D := by linarith
  have h1 : 1 + (h : ℝ) * D ≤ (1 + H) * D := by nlinarith
  have h3 : 3 + (h : ℝ) * D ≤ (3 + H) * D := by nlinarith
  unfold maskCost batchFactor
  calc
    _ ≤ 54 * rounds H * ((2 * ((rounds H : ℝ) * H + 1)) ^ 2 *
        (duration h * ((1 + H) * D)) +
        3 * (rounds H * (duration h * ((3 + H) * D)))) := by gcongr
    _ = _ := by ring

/-- Crossing score on an actual time tree. The only recursive calls
in this result have strictly smaller width when both halves are nonempty. -/
theorem crossing_dual (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hC : 1 ≤ C) (hk : 1 ≤ p + q) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) :
    HasDualOn read (fun x => scalar u (across p q (node h (W x))) v)
      (duration h * (batchFactor H * boundaryCost p q C)) := by
  have hc : 0 ≤ C := by linarith
  have hd : 1 ≤ boundaryCost p q C :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) hC
  have ht := duration_pos h
  have hm := masks_of_halves hl hr hc hi hh hw u v
  have hv := values_of_halves hl hr hc hi hh hw u v (rounds H)
  have hx := batched_maxima (L := H) hi
    (by rw [card_slot]; exact Nat.pow_le_pow_right (by decide) hh)
    (by unfold rounds; omega) (rounds_large hh)
    (by unfold boundaryCost; positivity) (by unfold boundaryCost; positivity) hm hv
  apply (hx.mono (cross_arithmetic hh hd)).ofKer
  intro x y
  have he (x : X) (j : Unit) : masked (oneColumn W u v) univ x j =
      scalar u (across p q (node h (W x))) v := candidate_max h u v (W x)
  rw [funext_iff]
  simp only [he, forall_const]

/-- Increasing the scalar budget preserves its validity. -/
lemma ScalarBudget.mono (h : ScalarBudget I σ H k C) (hcd : C ≤ D) :
    ScalarBudget I σ H k D := by
  intro X inst dec read hi t ht W hw u v
  exact (h hi ht W hw u v).mono (mul_le_mul_of_nonneg_left hcd (duration_pos t).le)

/-- The scalar recurrence with an explicit degree-six polynomial in H. -/
theorem ScalarBudget.split (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hC : 1 ≤ C) (hk : 1 ≤ p + q) :
    ScalarBudget I σ H (p + q) (overhead H * ((p : ℝ) + q) * C) := by
  intro X inst dec read hi h hh W hw u v
  have h₁ := block_budget hl hi hh hw (leftBlock p q) (front p q u) (front p q v)
  have h₂ := block_budget hr hi hh hw (rightBlock p q) (back p q u) (back p q v)
  have h₃ := crossing_dual hl hr hC hk hi hh hw (front p q u) (back p q v)
  have hx := joint_dual (joint_dual h₁ h₃) h₂
  have ht := duration_pos h
  have hc : 0 ≤ C := by linarith
  have hb : 0 ≤ batchFactor H := by unfold batchFactor; positivity
  have hq := output_dual hi (by unfold boundaryCost; positivity) hx
    (f := fun x => scalar u (node h (W x)).val v) (by
      intro x y he
      rw [scalar_split (p := p) (q := q), scalar_split (p := p) (q := q) u v (node h (W y))]
      exact congrArg (fun z : (Trop × Trop) × Trop => (z.1.1 ⊔ z.1.2) ⊔ z.2) he)
  apply hq.mono
  have hw' : (1 : ℝ) ≤ (p : ℝ) + q := by exact_mod_cast hk
  have e := mul_le_mul_of_nonneg_left hw' (show 0 ≤ duration h * C by positivity)
  unfold overhead boundaryCost
  linarith

end MonoidProduct.Tropical.LongProduct
