import MonoidProduct.Tropical.NeighborBlockGeometrySampling
import MonoidProduct.Tropical.NeighborORRecursion

set_option linter.style.header false

/-!
# Auxiliary laws on fixed original child hosts

The finite samples below are actual lattice cells, with their original containing
blocks. Hosts, child vectors and the positive selector are fixed before sampling.
This is the conditional law at one input; a public common-seed realization is a
separate obligation when host lengths vary with the input.
-/
namespace MonoidProduct.Tropical.NeighborAuxiliaryLedger
open PhysicalBlocks NeighborPotential NeighborBlockGeometry NeighborSampling
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open NeighborORContinuation
open scoped BigOperators

variable {n : ℕ} {F : HullFamily n}

/-- A nonempty original induced host with its unchanged integral endpoints. -/
structure Host (C : IntegralCuts F) where
  left : ℕ
  right : ℕ
  ordered : left ≤ right
  bounded : right ≤ n + 1
  nonempty : 0 < C.cut right - C.cut left

namespace Host
variable {C : IntegralCuts F} (H : Host C)

/-- Actual cells of the original induced host. -/
abbrev Cell := Fin (C.cut H.right - C.cut H.left)

/-- Original host length, not a count of surviving block names. -/
noncomputable def mass : ℝ := length F H.left H.right

/-- Intrinsic potential of the unchanged original partition on this host. -/
noncomputable def pot : ℝ := potential F H.left H.right

/-- The auxiliary sample obtained by locating the original containing block. -/
noncomputable def sample (p : H.Cell) : ℝ :=
  Real.sqrt (cellMass (C.block H.ordered H.bounded)
    (C.block H.ordered H.bounded p) / (C.cut H.right - C.cut H.left : ℕ))

/-- The finite uniform law on actual host cells. -/
noncomputable def weight : H.Cell → ℝ := uniformWeight _

/-- The actual cell law is normalized. -/
theorem total : ∑ p, H.weight p = 1 := uniformWeight_total H.nonempty

/-- The actual cell law is nonnegative. -/
theorem nonneg (p : H.Cell) : 0 ≤ H.weight p := uniformWeight_nonneg p

/-- Every sample lies in the unit interval. -/
theorem range (p : H.Cell) : 0 ≤ H.sample p ∧ H.sample p ≤ 1 :=
  auxiliary_range _ H.nonempty p

/-- Exact first moment of the actual original-host sample. -/
theorem mean : (∑ p, H.weight p * H.sample p) =
    H.pot / (H.mass * Real.sqrt H.mass) := by
  rw [weight, uniformWeight_sum]
  exact C.auxiliary_mean H.ordered H.bounded H.nonempty

/-- Second moment of the same actual original-host sample. -/
theorem second : (∑ p, H.weight p * H.sample p ^ 2) ≤
    H.pot / (H.mass * Real.sqrt H.mass) := by
  rw [weight, uniformWeight_sum]
  exact C.auxiliary_second_moment H.ordered H.bounded H.nonempty

/-- Expected paid locator load uses the sampled block's own mass. -/
theorem locator_load (load : H.Cell → ℝ) {c : ℝ}
    (hload : ∀ p, load p ≤ c * Real.sqrt
      (cellMass (C.block H.ordered H.bounded) (C.block H.ordered H.bounded p))) :
    (∑ p, H.weight p * load p) ≤ c * H.pot / H.mass := by
  rw [weight, uniformWeight_sum]
  have h := auxiliary_load_le (C.block H.ordered H.bounded) load hload
  rw [C.sum_cell_potential H.ordered H.bounded,
    C.length_eq H.ordered H.bounded] at h
  rw [C.length_eq H.ordered H.bounded]
  exact h
end Host

variable {C : IntegralCuts F} (H K : Host C)

/-- A pair of actual auxiliary cells in the two fixed children. -/
abbrev Samples := H.Cell × K.Cell

/-- Explicit normalized product law; independence is a construction, not a premise. -/
noncomputable def weight (s : Samples H K) : ℝ := H.weight s.1 * K.weight s.2

/-- Both auxiliary block observations, indexed by the fixed child names. -/
noncomputable def sample (s : Samples H K) : Fin 2 → ℝ := ![H.sample s.1, K.sample s.2]

/-- The first coordinate has exactly its original cell law. -/
theorem marginal_left (v : H.Cell → ℝ) :
    (∑ s, weight H K s * v s.1) = ∑ p, H.weight p * v p := by
  simp only [weight, Fintype.sum_prod_type]
  simp_rw [mul_right_comm (H.weight _) (K.weight _) (v _), ← Finset.mul_sum]
  simp only [K.total, mul_one]

/-- The second coordinate has exactly its original cell law. -/
theorem marginal_right (v : K.Cell → ℝ) :
    (∑ s, weight H K s * v s.2) = ∑ p, K.weight p * v p := by
  simp only [weight, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,
    ← Finset.sum_mul, H.total, one_mul]

/-- The two-child law has total mass one. -/
theorem weight_total : ∑ s, weight H K s = 1 := by
  simpa using (marginal_left H K (fun _ => 1)).trans (by simpa using H.total)

/-- All weights in the two-child law are nonnegative. -/
theorem weight_nonneg (s : Samples H K) : 0 ≤ weight H K s :=
  mul_nonneg (H.nonneg s.1) (K.nonneg s.2)

/-- Range of both actual samples. -/
theorem sample_range (s : Samples H K) (j : Fin 2) :
    0 ≤ sample H K s j ∧ sample H K s j ≤ 1 := by
  fin_cases j
  · exact H.range s.1
  · exact K.range s.2

/-- Both exact first moments with fixed child lengths and potentials. -/
theorem sample_mean (j : Fin 2) :
    expect (weight H K) (fun s => sample H K s j) =
      physicalF ![H.mass, K.mass] ![H.pot, K.pot] j := by
  fin_cases j
  · exact (marginal_left H K H.sample).trans H.mean
  · exact (marginal_right H K K.sample).trans K.mean

/-- Both second moments under the same normalized joint law. -/
theorem sample_second (j : Fin 2) :
    expect (weight H K) (fun s => (sample H K s j) ^ 2) ≤
      physicalF ![H.mass, K.mass] ![H.pot, K.pot] j := by
  fin_cases j
  · exact (marginal_left H K (fun p => H.sample p ^ 2)).trans_le H.second
  · exact (marginal_right H K (fun p => K.sample p ^ 2)).trans_le K.second

/-- Actual auxiliary cells instantiate the continuation saving. The two child
families and selector are fixed outside the sample space. Only geometric
identification with the erasure's children is required, not moment premises. -/
theorem continuation_saved {X I : Type} [Finite X] [Fintype I]
    {L d P B : ℝ} (e : ReciprocalWeightBudget.Erasure L d P)
    (hlen : e.lengths = ![H.mass, K.mass])
    (hpot : e.potentials = ![H.pot, K.pot])
    (hB : 0 ≤ B) (hq : ∀ j, 1 / 4 ≤ physicalQ e.lengths j)
    (f g : X → Bool) (left right : Family X I) (x : X)
    (hl : left.load x ≤ physicalChildProfile B e.lengths e.potentials 0)
    (hr : right.load x ≤ physicalChildProfile B e.lengths e.potentials 1) :
    expect (weight H K) (fun s => (continuation f g
      (gamma (physicalQ e.lengths) (sample H K s) 0)
      (gamma (physicalQ e.lengths) (sample H K s) 1) left right).load x) ≤
      ReciprocalWeightBudget.budget B L P - B * P / L / 10 := by
  let := Fintype.ofFinite X
  apply NeighborORRecursion.small_continuation_expected_load e hB hq
    (weight H K) (sample H K) (weight_nonneg H K) (weight_total H K)
    (sample_range H K) _ _ f g left right x hl hr
  · intro j; rw [hlen, hpot]; exact sample_mean H K j
  · intro j; rw [hlen, hpot]; exact sample_second H K j

/-- Strict original endpoints provide a nonempty lattice host automatically. -/
def Host.ofInterval (C : IntegralCuts F) {a b : ℕ}
    (hab : a < b) (hb : b ≤ n + 1) : Host C where
  left := a
  right := b
  ordered := hab.le
  bounded := hb
  nonempty := by
    have h := length_pos F hab hb
    rw [← C.length_eq hab.le hb] at h
    exact_mod_cast h

/-- The original left child of an actual sampled block. -/
noncomputable def leftHost (C : IntegralCuts F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) (p : Fin (C.cut b - C.cut a))
    (hl : a < (C.block hab hb p).val) : Host C :=
  Host.ofInterval C hl (by have := (C.block hab hb p).isLt; omega)

/-- The original right child of an actual sampled block. -/
noncomputable def rightHost (C : IntegralCuts F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) (p : Fin (C.cut b - C.cut a))
    (hr : (C.block hab hb p).val + 1 < b) : Host C :=
  Host.ofInterval C hr hb

/-- A central actual pivot and a small erased original block supply balanced
child proportions directly, with no assumed probability ledger. -/
theorem sampled_balance (C : IntegralCuts F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) (p : Fin (C.cut b - C.cut a))
    (hp : CentralPivot (C.cut b - C.cut a) p)
    (hl : a < (C.block hab hb p).val) (hr : (C.block hab hb p).val + 1 < b)
    (hd : 8 * F.mass (C.block hab hb p).val ≤ length F a b) (j : Fin 2) :
    1 / 4 ≤ physicalQ (C.sampledErasure hab hb p hp hl hr).lengths j := by
  apply ReciprocalWeightBudget.proportion_lower
  intro i
  have h := central_small_lower F (C.block_spec hab hb p).2.2.1.le
    (C.block_spec hab hb p).2.2.2 (C.central_coordinates hab hb p hp) hd
  fin_cases i
  · exact h.1
  · exact h.2

/-- The small-erasure continuation ledger for literal sampled original cells.
There are no abstract moment or continuation-saving premises. Child vectors and
the positive selector are fixed while only the two auxiliary cells vary. -/
theorem sampled_continuation_saved {X I : Type} [Finite X] [Fintype I]
    (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (hp : CentralPivot (C.cut b - C.cut a) p)
    (hl : a < (C.block hab hb p).val) (hr : (C.block hab hb p).val + 1 < b)
    (hd : 8 * F.mass (C.block hab hb p).val ≤ length F a b)
    {B : ℝ} (hB : 0 ≤ B) (f g : X → Bool) (left right : Family X I) (x : X)
    (hleft : left.load x ≤ physicalChildProfile B
      (C.sampledErasure hab hb p hp hl hr).lengths
      (C.sampledErasure hab hb p hp hl hr).potentials 0)
    (hright : right.load x ≤ physicalChildProfile B
      (C.sampledErasure hab hb p hp hl hr).lengths
      (C.sampledErasure hab hb p hp hl hr).potentials 1) :
    let H := leftHost C hab hb p hl
    let K := rightHost C hab hb p hr
    let e := C.sampledErasure hab hb p hp hl hr
    expect (weight H K) (fun s => (continuation f g
      (gamma (physicalQ e.lengths) (sample H K s) 0)
      (gamma (physicalQ e.lengths) (sample H K s) 1) left right).load x) ≤
      ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
        B * potential F a b / length F a b / 10 := by
  exact continuation_saved (leftHost C hab hb p hl) (rightHost C hab hb p hr)
    (C.sampledErasure hab hb p hp hl hr) rfl rfl hB
    (sampled_balance C hab hb p hp hl hr hd) f g left right x hleft hright

end MonoidProduct.Tropical.NeighborAuxiliaryLedger
