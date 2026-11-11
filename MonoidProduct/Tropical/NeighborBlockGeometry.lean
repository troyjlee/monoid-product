import MonoidProduct.Tropical.PhysicalBlocks
import MonoidProduct.Tropical.ReciprocalWeightBudget
import MonoidProduct.Tropical.NeighborSampling

set_option linter.style.header false

/-!
# Fixed original-block hosts and exact erasure geometry

Hosts are intervals of indices in one original hull family. Restriction never
rebuilds that family or moves its logical cuts (`constant.tex`, hidden-neighbor OR).
-/
namespace MonoidProduct.Tropical.NeighborBlockGeometry
open scoped BigOperators
open PhysicalBlocks NeighborPotential

variable {n : ℕ} (F : HullFamily n)

/-- Logical length between literal original cuts, including the empty host. -/
noncomputable def length (a b : ℕ) : ℝ := F.logicalCut b - F.logicalCut a

/-- Potential of the original blocks in an induced host, without new delimiters. -/
noncomputable def potential (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico a b, massPotential (F.mass i)

/-- Telescoping identifies host length with the sum of its original block masses. -/
theorem sum_mass {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, F.mass i) = length F a b := by
  simp only [HullFamily.mass, length]
  exact Finset.sum_Ico_sub (fun i => F.logicalCut i) hab

/-- Empty induced hosts have zero length. -/
@[simp] theorem length_empty (a : ℕ) : length F a a = 0 := by simp [length]

/-- Empty induced hosts have zero potential. -/
@[simp] theorem potential_empty (a : ℕ) : potential F a a = 0 := by simp [potential]

/-- Every nonempty induced host has positive logical length. -/
theorem length_pos {a b : ℕ} (hab : a < b) (hb : b ≤ n + 1) :
    0 < length F a b := sub_pos.mpr (F.logicalCut_strict hab hb)

/-- Logical host lengths are nonnegative, also for empty children. -/
theorem length_nonneg {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) :
    0 ≤ length F a b := sub_nonneg.mpr (F.logicalCut_mono hab hb)

/-- Removing exactly one whole original block conserves mass exactly. -/
theorem length_split (a b p : ℕ) :
    length F a p + length F (p + 1) b = length F a b - F.mass p := by
  simp only [length, HullFamily.mass]; ring

/-- Potential splits exactly into the two induced children and the erased block. -/
theorem potential_split {a b p : ℕ} (hap : a ≤ p) (hpb : p < b) :
    potential F a p + potential F (p + 1) b =
      potential F a b - massPotential (F.mass p) := by
  have h := Finset.sum_Ico_consecutive (f := fun i => massPotential (F.mass i)) hap hpb.le
  have h' := Finset.sum_Ico_consecutive (f := fun i => massPotential (F.mass i))
    (show p ≤ p + 1 by omega) (show p + 1 ≤ b by omega)
  simp at h'
  dsimp [potential]
  linarith

/-- Each host potential satisfies the intrinsic root bound. -/
theorem potential_bounds {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) :
    0 ≤ potential F a b ∧ potential F a b ≤ length F a b * Real.sqrt (length F a b) := by
  have hm (i) (hi : i ∈ Finset.Ico a b) : 0 ≤ F.mass i :=
    (F.mass_pos (by have := (Finset.mem_Ico.mp hi).2; omega)).le
  have hmass (i) (hi : i ∈ Finset.Ico a b) : F.mass i ≤ length F a b := by
    rw [← sum_mass F hab]
    exact Finset.single_le_sum hm hi
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hm i hi) (Real.sqrt_nonneg _)
  · calc
      potential F a b ≤ ∑ i ∈ Finset.Ico a b, F.mass i * Real.sqrt (length F a b) :=
        Finset.sum_le_sum fun i hi => erased_potential_le (hm i hi) (hmass i hi)
      _ = _ := by rw [← Finset.sum_mul, sum_mass F hab]

/-- A point in the middle quarter of a fixed logical host forces both whole-block
children to contract by three quarters. Coordinates remain in the original word. -/
theorem central_contraction {a b p : ℕ} {x : ℝ}
    (hl : F.logicalCut p ≤ x) (hr : x ≤ F.logicalCut (p + 1))
    (hcentral : 3 * length F a b ≤ 8 * (x - F.logicalCut a) ∧
      8 * (x - F.logicalCut a) ≤ 5 * length F a b) :
    4 * length F a p ≤ 3 * length F a b ∧
      4 * length F (p + 1) b ≤ 3 * length F a b := by
  dsimp [length] at *
  constructor <;> linarith

/-- A central erasure of at most one eighth leaves each child at least one
quarter of the parent. This uses the literal block endpoints, not a new partition. -/
theorem central_small_lower {a b p : ℕ} {x : ℝ}
    (hl : F.logicalCut p ≤ x) (hr : x ≤ F.logicalCut (p + 1))
    (hcentral : 3 * length F a b ≤ 8 * (x - F.logicalCut a) ∧
      8 * (x - F.logicalCut a) ≤ 5 * length F a b)
    (hd : 8 * F.mass p ≤ length F a b) :
    length F a b ≤ 4 * length F a p ∧
      length F a b ≤ 4 * length F (p + 1) b := by
  dsimp [length, HullFamily.mass] at *
  constructor <;> linarith

/-- The original partition supplies every erasure-ledger hypothesis for an
interior block containing a central point. Only nonempty children are required;
edge erasures retain the exact split and root-bound theorems above. -/
noncomputable def erasure {a b p : ℕ} {x : ℝ}
    (hap : a < p) (hpb : p + 1 < b) (hb : b ≤ n + 1)
    (hl : F.logicalCut p ≤ x) (hr : x ≤ F.logicalCut (p + 1))
    (hcentral : 3 * length F a b ≤ 8 * (x - F.logicalCut a) ∧
      8 * (x - F.logicalCut a) ≤ 5 * length F a b) :
    ReciprocalWeightBudget.Erasure (length F a b) (F.mass p) (potential F a b) where
  lengths := ![length F a p, length F (p + 1) b]
  potentials := ![potential F a p, potential F (p + 1) b]
  parent_pos := length_pos F (by omega) hb
  erased_nonneg := (F.mass_pos (by omega)).le
  lengths_pos := by
    intro i; fin_cases i
    · exact length_pos F hap (by omega)
    · exact length_pos F hpb hb
  lengths_sum := by simpa using length_split F a b p
  contraction := by
    intro i
    have h := central_contraction F hl hr hcentral
    fin_cases i
    · exact h.1
    · exact h.2
  potential_nonneg := (potential_bounds F (by omega) hb).1
  potential_bounds := by
    intro i; fin_cases i
    · exact potential_bounds F hap.le (by omega)
    · exact potential_bounds F hpb.le hb
  loss := by
    apply ReciprocalWeightBudget.loss_of_exact (F.mass_pos (by omega)).le
    · have hm := length_split F a b p
      have h₁ := (length_pos F hap (by omega)).le
      have h₂ := (length_pos F hpb hb).le
      linarith
    · have h := potential_split F hap.le (by omega : p < b)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [massPotential] at h
      linarith

end MonoidProduct.Tropical.NeighborBlockGeometry
