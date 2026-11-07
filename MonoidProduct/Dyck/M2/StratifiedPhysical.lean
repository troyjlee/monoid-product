import MonoidProduct.Dyck.M2.StratifiedMaskConcentration
import MonoidProduct.Dyck.M2.EligibleListGeometry
import MonoidProduct.Dyck.M2.EligibleFamily
import Mathlib.Logic.Equiv.Fin.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual physical coordinates of stratified eligibility masks

A mask chooses one source coordinate per physical block. Its outgoing volume
is averaged without conditioning on successful isolation or on any algorithmic
event. Noneligible active source letters remain in the word as blockers.
-/
namespace MonoidProduct.M2
open scoped BigOperators

/-- The source coordinate chosen in each physical block. -/
def stratifiedEmb {k b : ℕ} (σ : StratifiedMask k b) (i : Fin k) : Fin (k * b) :=
  finProdFinEquiv (i, σ i)

/-- The physical coordinate is block start plus the chosen within-block offset. -/
theorem stratifiedEmb_val {k b : ℕ} (σ : StratifiedMask k b) (i : Fin k) :
    (stratifiedEmb σ i).val = b * i.val + (σ i).val := by
  change (σ i).val + b * i.val = b * i.val + (σ i).val
  omega

/-- Selected block coordinates are always strictly increasing. -/
theorem stratifiedEmb_strictMono {k b : ℕ} (σ : StratifiedMask k b) : StrictMono (stratifiedEmb σ) := by
  intro i j hij
  change (stratifiedEmb σ i).val < (stratifiedEmb σ j).val
  rw [stratifiedEmb_val, stratifiedEmb_val]
  have hs := (σ i).isLt
  have hblock := Nat.mul_le_mul_left b (show i.val + 1 ≤ j.val from hij)
  nlinarith

/-- The mask's actual public physical-coordinate set. -/
def stratifiedPhysicalMask {k b : ℕ} (σ : StratifiedMask k b) : Finset ℕ := listMask (stratifiedEmb σ)

/-- Exactly one source coordinate is eligible per physical block. -/
theorem stratifiedPhysicalMask_size {k b : ℕ} (σ : StratifiedMask k b) :
    eligibleSize (hostWindow (k * b)) (stratifiedPhysicalMask σ) = k :=
  listMask_size _ (stratifiedEmb_strictMono σ).injective

/-- Outgoing distances over every active source position have total at most
the full physical length, including the right sentinel. -/
theorem all_activeListVolume_le {n : ℕ} (x : Fin n → LazyLetter) :
    activeListVolume (id : Fin n → Fin n) x ≤ n := by
  rw [activeListVolume_eq_geometry _ Function.injective_id]
  exact (eligibleVolume_le_length (extendWord x) (hostWindow n) (listMask id)).trans_eq
    (by simp [Window.length, hostWindow])

/-- Physical outgoing volume equals the selected sum of actual source gaps. -/
theorem stratifiedPhysicalVolume_eq_weight {k b : ℕ} (σ : StratifiedMask k b)
    (x : Fin (k * b) → LazyLetter) :
    (eligibleVolume (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) =
      stratifiedWeight (fun i j =>
        if x (finProdFinEquiv (i, j)) ≠ none then
          (successorDistance x (finProdFinEquiv (i, j)) : ℝ) else 0) σ := by
  unfold stratifiedPhysicalMask
  rw [← activeListVolume_eq_geometry _ (stratifiedEmb_strictMono σ).injective]
  simp only [activeListVolume, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    stratifiedWeight, stratifiedEmb]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

/-- The unconditional average actual physical eligible volume is at most the
public number of blocks. This is the volume premise used by every later tail bound. -/
theorem stratifiedPhysicalVolume_average {k b : ℕ} (hb : 0 < b)
    (x : Fin (k * b) → LazyLetter) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      (eligibleVolume (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) ≤ k := by
  simp_rw [stratifiedPhysicalVolume_eq_weight]
  apply stratified_average_weight_le_blocks hb
  have he : (∑ i : Fin k, ∑ j : Fin b,
      if x (finProdFinEquiv (i, j)) ≠ none then
        (successorDistance x (finProdFinEquiv (i, j)) : ℝ) else 0) =
      activeListVolume (id : Fin (k * b) → Fin (k * b)) x := by
    let d : Fin (k * b) → ℝ := fun q => if x q ≠ none then (successorDistance x q : ℝ) else 0
    change (∑ i : Fin k, ∑ j : Fin b, d (finProdFinEquiv (i, j))) = _
    have hp := Fintype.sum_prod_type (fun q : Fin k × Fin b => d (finProdFinEquiv q))
    rw [← hp, Equiv.sum_comp finProdFinEquiv]
    simp only [activeListVolume, Nat.cast_sum, id_eq]
    apply Finset.sum_congr rfl
    intro q _
    dsimp [d]
    split_ifs <;> simp_all
  rw [he]
  have h := all_activeListVolume_le x
  have hr : (activeListVolume (id : Fin (k * b) → Fin (k * b)) x : ℝ) ≤ (k * b : ℕ) :=
    by exact_mod_cast h
  simpa [Nat.cast_mul, mul_comm] using hr

/-- One unconditional host-volume event certifies the negative promise for all
recursive physical subwindows, including adaptively chosen ones. -/
theorem stratifiedPhysicalVolume_subwindow {k b : ℕ} (σ : StratifiedMask k b)
    (x : Fin (k * b) → LazyLetter) {J : Window} (hJ : J.Within (hostWindow (k * b))) :
    eligibleVolume (extendWord x) J (stratifiedPhysicalMask σ) ≤
      eligibleVolume (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) :=
  eligibleVolume_restrict hJ

end MonoidProduct.M2
