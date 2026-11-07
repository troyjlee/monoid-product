import MonoidProduct.Stock.ColoredAuxiliaryMoments

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual sample-weighted colored erasure families

The full shared auxiliary label fixes strictly positive child norm weights.
The positive child is selected from the input and primary interval only. These
families satisfy the exact shared-valid constraint and the physical profile
load estimates needed before averaging the actual auxiliary law.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity StochasticWeights
open scoped BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Both physical child lengths are positive exactly in the two-child case. -/
theorem erasureRealLengths_pos_of_children {l r : Fin (n + 1)}
    (h : 0 < l.val ∧ r.val < n) (i : Fin 2) :
    0 < erasureRealLengths l r i := by
  fin_cases i
  · simpa [erasureRealLengths, erasureLengths] using (Nat.cast_pos.mpr h.1 : (0 : ℝ) < l.val)
  · simpa [erasureRealLengths, erasureLengths] using
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h.2) : (0 : ℝ) < (n - r.val : ℕ))

/-- Actual auxiliary norm weights, with weight one when a child is empty. -/
noncomputable def erasureWeights (l r : Fin (n + 1)) (a : AuxLabel n) : Fin 2 → ℝ :=
  if 0 < l.val ∧ r.val < n then
    gamma (physicalQ (erasureRealLengths l r)) (erasureSampleVector l r a)
  else fun _ => 1

/-- Nonempty children use exactly the normalized stochastic weights. -/
theorem erasureWeights_eq_gamma (l r : Fin (n + 1)) (a : AuxLabel n)
    (h : 0 < l.val ∧ r.val < n) :
    erasureWeights l r a = gamma (physicalQ (erasureRealLengths l r))
      (erasureSampleVector l r a) := by
  simp only [erasureWeights, if_pos h]

/-- An empty physical child invokes the deterministic weight-one convention. -/
theorem erasureWeights_eq_one (l r : Fin (n + 1)) (a : AuxLabel n)
    (h : ¬ (0 < l.val ∧ r.val < n)) : erasureWeights l r a = fun _ => 1 := by
  simp only [erasureWeights, if_neg h]

/-- Every complete auxiliary label has positive weights, including unsupported labels. -/
theorem erasureWeights_pos (l r : Fin (n + 1)) (a : AuxLabel n) (i : Fin 2) :
    0 < erasureWeights l r a i := by
  by_cases h : 0 < l.val ∧ r.val < n
  · rw [erasureWeights_eq_gamma l r a h]
    have hL := erasureRealLengths_pos_of_children h
    exact gamma_pos (fun i => (physicalQ_pos hL i).le) (physicalQ_sum hL)
      (erasureSampleVector_mem_unit l r a) i (physicalQ_pos hL i)
  · simp [erasureWeights_eq_one l r a h]

/-- The actual child-vector family indexed by the shared auxiliary outcome. -/
noncomputable abbrev weightedErasureFamily (l r : Fin (n + 1)) (a : AuxLabel n)
    (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V) : ColoredFamily n V :=
  erasureFamily l.val r.val (by have := l.isLt; omega)
    (erasureWeights l r a 0) (erasureWeights l r a 1) L R

/-- The selected child depends only on the input and primary left endpoint. -/
noncomputable def erasureSelectedChild (x : CWord n V) (l : Fin (n + 1)) : Fin 2 :=
  if CIP l.val (childLeftWord l.val (by have := l.isLt; omega) x) then 0 else 1

/-- Actual stochastic weights cancel exactly on every common valid erasure label. -/
theorem weightedErasureFamily_constraint (p : Fin n) (l r : Fin (n + 1)) (a : AuxLabel n)
    {L : ColoredFamily l.val V} {R : ColoredFamily (n - r.val) V}
    (hL : L.Feasible) (hR : R.Feasible) {x y : CWord n V}
    (hxv : PrimaryValid x (.erase p l r)) (hyv : PrimaryValid y (.erase p l r))
    (hx : CIP n x = true) (hy : CIP n y = false) :
    filteredSum (weightedErasureFamily l r a L R).vec
      (weightedErasureFamily l r a L R).vec x y = 1 :=
  erasureFamily_constraint l.val r.val (by have := l.isLt; omega)
    (erasureWeights_pos l r a 0) (erasureWeights_pos l r a 1)
    hL hR hxv.2.2.2.2.1 hyv.2.2.2.2.1 hx hy

/-- The physical prefix profile agrees with the concrete embedded child word. -/
theorem erasureChildProfile_left_word (B : ℝ) (x : CWord n V) (l r : Fin (n + 1)) :
    physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) 0 =
      profile B (childLeftWord l.val (by have := l.isLt; omega) x) := by
  rw [childLeftWord_eq_subword]
  exact erasureChildProfile_left B x l r

/-- The physical suffix profile agrees with the concrete embedded child word. -/
theorem erasureChildProfile_right_word (B : ℝ) (x : CWord n V) (l r : Fin (n + 1)) :
    physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) 1 =
      profile B (childRightWord r.val x) :=
  erasureChildProfile_right B x l r

/-- Negative inputs are bounded by the sum of the two norm-weighted physical profiles. -/
theorem weightedErasureFamily_negative_load_le (l r : Fin (n + 1)) (a : AuxLabel n)
    (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    {B : ℝ} (x : CWord n V) (hx : CIP n x = false)
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    (weightedErasureFamily l r a L R).load x ≤
      ∑ i, erasureWeights l r a i *
        physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) i := by
  rw [erasureFamily_negative_load _ _ _ (erasureWeights_pos l r a 0).le
    (erasureWeights_pos l r a 1).le L R x hx]
  rw [Fin.sum_univ_two, erasureChildProfile_left_word, erasureChildProfile_right_word]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (erasureWeights_pos l r a 0).le)
    (mul_le_mul_of_nonneg_left hR (erasureWeights_pos l r a 1).le)

/-- Positive inputs use a single reciprocal-weighted profile, with a primary-only index. -/
theorem weightedErasureFamily_positive_load_le (l r : Fin (n + 1)) (a : AuxLabel n)
    (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    {B : ℝ} (x : CWord n V) (hx : CIP n x = true)
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    (weightedErasureFamily l r a L R).load x ≤
      physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r)
        (erasureSelectedChild x l) / erasureWeights l r a (erasureSelectedChild x l) := by
  rw [erasureFamily_positive_load _ _ _ (erasureWeights_pos l r a 0).le
    (erasureWeights_pos l r a 1).le L R x hx]
  unfold erasureSelectedChild
  split_ifs with h
  · rw [erasureChildProfile_left_word]
    exact div_le_div_of_nonneg_right hL (erasureWeights_pos l r a 0).le
  · rw [erasureChildProfile_right_word]
    exact div_le_div_of_nonneg_right hR (erasureWeights_pos l r a 1).le

/-- With an empty child, every input load is bounded by the two unweighted child loads. -/
theorem weightedErasureFamily_load_le_sum_of_empty (l r : Fin (n + 1)) (a : AuxLabel n)
    (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    (x : CWord n V) (hempty : ¬ (0 < l.val ∧ r.val < n)) :
    (weightedErasureFamily l r a L R).load x ≤
      L.load (childLeftWord l.val (by have := l.isLt; omega) x) +
      R.load (childRightWord r.val x) := by
  by_cases hx : CIP n x = true
  · rw [erasureFamily_positive_load _ _ _ (erasureWeights_pos l r a 0).le
      (erasureWeights_pos l r a 1).le L R x hx, erasureWeights_eq_one l r a hempty]
    simp only [div_one]
    split_ifs
    · exact le_add_of_nonneg_right (R.load_nonneg _)
    · exact le_add_of_nonneg_left (L.load_nonneg _)
  · have hx' : CIP n x = false := Bool.eq_false_iff.mpr hx
    rw [erasureFamily_negative_load _ _ _ (erasureWeights_pos l r a 0).le
      (erasureWeights_pos l r a 1).le L R x hx', erasureWeights_eq_one l r a hempty]
    simp

/-- Empty-child fallback loads are bounded by the sum of the two actual profiles. -/
theorem weightedErasureFamily_load_le_profiles_of_empty (l r : Fin (n + 1)) (a : AuxLabel n)
    (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    {B : ℝ} (x : CWord n V) (hempty : ¬ (0 < l.val ∧ r.val < n))
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    (weightedErasureFamily l r a L R).load x ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x) +
      profile B (childRightWord r.val x) :=
  (weightedErasureFamily_load_le_sum_of_empty l r a L R x hempty).trans (add_le_add hL hR)

/-- A zero-length physical child has zero query load regardless of workspace. -/
theorem ColoredFamily.load_eq_zero_of_length_zero {m : ℕ} (F : ColoredFamily m V)
    (x : CWord m V) (hm : m = 0) : F.load x = 0 := by
  subst m
  simp [ColoredFamily.load]

/-- If the prefix is empty, the family pays at most the surviving suffix profile. -/
theorem weightedErasureFamily_load_le_right_of_left_empty (l r : Fin (n + 1))
    (a : AuxLabel n) (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    {B : ℝ} (x : CWord n V) (hl0 : l.val = 0)
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    (weightedErasureFamily l r a L R).load x ≤ profile B (childRightWord r.val x) := by
  have hz : profile B (childLeftWord l.val (by have := l.isLt; omega) x) = 0 := by
    simp [profile, hl0]
  simpa only [hz, zero_add] using
    weightedErasureFamily_load_le_profiles_of_empty l r a L R x (by omega) hL hR

/-- If the suffix is empty, the family pays at most the surviving prefix profile. -/
theorem weightedErasureFamily_load_le_left_of_right_empty (l r : Fin (n + 1))
    (a : AuxLabel n) (L : ColoredFamily l.val V) (R : ColoredFamily (n - r.val) V)
    {B : ℝ} (x : CWord n V) (hr0 : n - r.val = 0)
    (hL : L.load (childLeftWord l.val (by have := l.isLt; omega) x) ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x))
    (hR : R.load (childRightWord r.val x) ≤ profile B (childRightWord r.val x)) :
    (weightedErasureFamily l r a L R).load x ≤
      profile B (childLeftWord l.val (by have := l.isLt; omega) x) := by
  have hz : profile B (childRightWord r.val x) = 0 := by simp [profile, hr0]
  simpa only [hz, add_zero] using
    weightedErasureFamily_load_le_profiles_of_empty l r a L R x (by omega) hL hR

end MonoidProduct.ColoredInversion
