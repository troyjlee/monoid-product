import MonoidProduct.Tropical.PaidGatedPrimaryAuxiliary
import MonoidProduct.Tropical.PaidPrimaryAverage

set_option linter.style.header false

/-! # Actual central primary and gated auxiliary discovery
A retained physical host chooses a public central cell. Its original containing
block is correctness data only. Two fresh public seeds pay all five actual
locator calls at total expected load `28 * 14336 * C₃ * P/M`.
This local discovery statement does not include recursive payloads (`lem:ut-hidden-or`).
-/
namespace MonoidProduct.DyadicNode.PaidCentralDiscovery
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidPrimaryHistory
open PaidDerivedAuxiliary Tropical Tropical.ExactHistory Tropical.LocalQuery
open scoped BigOperators
variable {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- The public central pivot uses only the retained offset and length. -/
noncomputable def pivot (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) : ℕ :=
  lo + (PublicCellSeeds.central r m hm hN).val

/-- The executable pivot satisfies the real central-quarter inequalities
used by the public small-erasure gate, with its retained physical offset removed. -/
theorem pivot_central (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) :
    3 * (m : ℝ) ≤ 8 * ((pivot (lo := lo) hm hN r + 1 : ℝ) - lo) ∧
      8 * ((pivot (lo := lo) hm hN r + 1 : ℝ) - lo) ≤ 5 * m := by
  have hc := PublicCellSeeds.central_spec r hm hN
  have hl : 3 * (m : ℝ) ≤ 8 * ((PublicCellSeeds.central r m hm hN).val + 1 : ℝ) := by
    exact_mod_cast hc.1
  have hr : 8 * ((PublicCellSeeds.central r m hm hN).val + 1 : ℝ) ≤ 5 * m := by
    exact_mod_cast hc.2
  simpa only [pivot, Nat.cast_add] using
    (show 3 * (m : ℝ) ≤ 8 * (((lo : ℝ) +
        (PublicCellSeeds.central r m hm hN).val + 1) - lo) ∧
      8 * (((lo : ℝ) + (PublicCellSeeds.central r m hm hN).val + 1) - lo) ≤ 5 * m by
      constructor <;> linarith)

/-- Transport the public central cell to the original retained host. -/
noncomputable def cell (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : (G.host x).Cell :=
  Fin.cast (G.length_eq x).symm (PublicCellSeeds.central r m hm hN)

/-- The original containing block is used only in correctness and accounting. -/
noncomputable def index (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : ℕ :=
  ((G.cuts x).block (G.host x).ordered (G.host x).bounded (cell G hm hN r x)).val

/-- Every selected original block lies inside its original retained host. -/
theorem index_mem (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    (G.host x).left ≤ index G hm hN r x ∧ index G hm hN r x < (G.host x).right :=
  ⟨((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded _).1,
    ((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded _).2.1⟩

/-- The selected original block is a valid global partition index. -/
theorem index_lt (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : index G hm hN r x < hullCount (S x) := by
  have := index_mem G hm hN r x
  have := (G.host x).bounded
  have := h x
  omega

/-- The actual public pivot lies in its correctness-side original block. -/
theorem contains (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    (pivot (lo := lo) hm hN r + 1 : ℝ) ∈
      (physicalFamily (S x) (h x)).logicalBlock (index G hm hN r x) := by
  have hp := ((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded
    (cell G hm hN r x)).2.2
  simpa only [index, cell, Fin.val_cast, G.left_eq x, pivot,
    Nat.cast_add, Nat.cast_one] using hp

/-- The three actual primary calls pay precisely their selected original masses. -/
noncomputable def primaryCost (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  let i := index G hm hN r x
  (14336 * WidthThree.fullDualConstant * Real.sqrt ((physicalFamily (S x) (h x)).mass i) +
    neighborCost (lo < (physicalBoundary (S x) (h x) i).coordinate / 2)
      ((physicalFamily (S x) (h x)).mass (i - 1))) +
    neighborCost ((physicalBoundary (S x) (h x) (i + 1)).coordinate / 2 < lo + m)
      ((physicalFamily (S x) (h x)).mass (i + 1))

/-- Public-central sampling commutes with transport between equal host lengths. -/
theorem central_cast {a b : ℕ} (he : a = b) (ha : 16 < a) (hb : 16 < b)
    (haN : a ≤ N) (hbN : b ≤ N) (r : PublicCellSeeds.Seed N) :
    Fin.cast he (PublicCellSeeds.central r a ha haN) =
      PublicCellSeeds.central r b hb hbN := by
  subst b
  rfl

/-- Every selected retained cell satisfies the original host's centrality predicate. -/
theorem cell_central (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    MonoidProduct.ColoredInversion.CentralPivot
      ((G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left)
      (cell G hm hN r x) := by
  have hm' : 16 < (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left := by
    rw [G.length_eq x]; exact hm
  have hN' : (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left ≤ N := by
    rw [G.length_eq x]; exact hN
  rw [cell, central_cast (G.length_eq x).symm hm hm' hN hN']
  exact PublicCellSeeds.central_spec r hm' hN'

/-- Execution uses the same physical pivot as the original host-cell semantics. -/
theorem pivot_eq_cell (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    pivot (lo := lo) hm hN r = (G.cuts x).cut (G.host x).left + (cell G hm hN r x).val := by
  simp only [pivot, cell, Fin.val_cast, G.left_eq x]

/-- The actual primary profile equals the original within-host three-block load. -/
theorem primaryCost_eq (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    primaryCost G hm hN r x = (14336 * WidthThree.fullDualConstant) *
      Tropical.PaidPrimaryAverage.withinHostLoad (physicalFamily (S x) (h x))
        (G.host x).left (G.host x).right (index G hm hN r x) := by
  have he := PaidPrimaryAverage.paid_profile_eq (h x) (G.cuts x)
    (index_mem G hm hN r x).1 (index_mem G hm hN r x).2 (G.host x).bounded
  simpa only [primaryCost, G.left_eq x, PaidRetainedHosts.RetainedHost.right_eq G x] using he

/-- Actual central primary discovery has expected load at most `24 * 14336 * C₃ * P/M`. -/
theorem expected_primary (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * primaryCost G hm hN r x) ≤
      24 * 14336 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) := by
  have hm' : 16 < (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left := by
    rw [G.length_eq x]; exact hm
  have hN' : (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left ≤ N := by
    rw [G.length_eq x]; exact hN
  have he := Tropical.PaidPrimaryAverage.public_withinHostLoad (G.cuts x)
    (G.host x).ordered (G.host x).bounded hm' hN'
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14336) WidthThree.fullDualConstant_nonneg)
  simp_rw [primaryCost_eq]
  have hc (r : PublicCellSeeds.Seed N) : cell G hm hN r x =
      PublicCellSeeds.central r _ hm' hN' := central_cast (G.length_eq x).symm hm hm' hN hN' r
  simpa only [index, hc, G.length_eq x, mul_assoc,
    NeighborAuxiliaryLedger.Host.pot] using he

/-- Actual small-erasure-gated child profiles, using a fresh public seed after
all primary answers. These are the same programs as the supported composition. -/
noncomputable def auxiliaryCost (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r t : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  let i := index G hm hN r
  let d := descriptor (S x) (h x) (i x)
  profile (PaidSmallAuxiliary.left G hN i (index_mem G hm hN r)
    (pivot (lo := lo) hm hN r) d) WidthThree.fullDualConstant t ⟨x, rfl⟩ +
  profile (PaidSmallAuxiliary.right G hN i (index_mem G hm hN r)
    (pivot (lo := lo) hm hN r) d) WidthThree.fullDualConstant t ⟨x, rfl⟩

/-- Conditional on every primary seed and its full retained output, auxiliary
preparation costs at most `4 * 14336 * C₃ * P/M`. -/
theorem expected_auxiliary (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    (∑ t : PublicCellSeeds.Seed N,
      PublicCellSeeds.weight _ t * auxiliaryCost G hm hN r t x) ≤
      4 * 14336 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) :=
  PaidSmallAuxiliary.expected_profile_le G hN (index G hm hN r) (index_mem G hm hN r)
    (pivot hm hN r) _ WidthThree.fullDualConstant WidthThree.fullDualConstant_nonneg ⟨x, rfl⟩

/-- Two fresh public seeds pay the literal primary-plus-gated-auxiliary profile
at most `28 * 14336 * C₃ * P/M`; no expected-charge hypothesis is assumed. -/
theorem expected_discovery (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      ∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t *
        (primaryCost G hm hN r x + auxiliaryCost G hm hN r t x)) ≤
      28 * 14336 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) := by
  have he := expected_primary G hm hN x
  calc
    _ = (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * primaryCost G hm hN r x) +
        ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          ∑ t : PublicCellSeeds.Seed N,
            PublicCellSeeds.weight _ t * auxiliaryCost G hm hN r t x := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        PublicCellSeeds.weight_sum, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 24 * 14336 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) +
        ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          (4 * 14336 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ)) := by
      exact add_le_add he (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (expected_auxiliary G hm hN r x)
          (PublicCellSeeds.weight_nonneg _ r))
    _ = _ := by rw [← Finset.sum_mul, PublicCellSeeds.weight_sum]; ring

/-- The retained original host implies the primary neighbor correctness
promises; no boundary or neighbor membership is supplied as extra advice. -/
theorem neighbor_promises (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    (lo < (physicalBoundary (S x) (h x) (index G hm hN r x)).coordinate / 2 →
      0 < index G hm hN r x) ∧
    ((physicalBoundary (S x) (h x) (index G hm hN r x + 1)).coordinate / 2 < lo + m →
      index G hm hN r x + 1 < hullCount (S x)) := by
  have hi := index_mem G hm hN r x
  have hb := (G.host x).bounded
  have hh := h x
  constructor
  · intro he
    rw [← PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x) (by omega)] at he
    have he' : (G.cuts x).cut (G.host x).left <
        (G.cuts x).cut (index G hm hN r x) := by simpa only [G.left_eq x] using he
    have := (NeighborLocalAlgorithm.cut_lt (G.cuts x) (by omega : (G.host x).left ≤
      hullCount (S x) - 1 + 1) (by omega : index G hm hN r x ≤ hullCount (S x) - 1 + 1)).mp he'
    omega
  · intro he
    rw [← PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x) (by omega),
      ← PaidRetainedHosts.RetainedHost.right_eq G x] at he
    have := (NeighborLocalAlgorithm.cut_lt (G.cuts x)
      (by omega : index G hm hN r x + 1 ≤ hullCount (S x) - 1 + 1) hb).mp he
    omega

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

set_option synthInstance.maxSize 256 in
/-- The same profiles bounded by `expected_discovery` support the full literal
five-call output and union of actual query traces. Public central selection
constructs all pivot and neighbor promises from the retained parent geometry.
Only root correctness and parent geometry are prior-history assumptions. -/
theorem widthFour_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r t : PublicCellSeeds.Seed N) :
    let i := index G hm hN r
    let c := pivot (lo := lo) hm hN r
    let test := fun x u => saturationBit τ (u.product letter (read x))
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    let lp := fun x => PaidNeighborCalls.left lo (d x).1 q
    let rp := fun x => PaidNeighborCalls.right (lo + m) (d x).2 q
    let primary := fun x => ((d x, (NodeProgram.run (test x) (lp x)).1),
      (NodeProgram.run (test x) (rp x)).1)
    let lc := fun x => PaidSmallAuxiliary.left G hN i (index_mem G hm hN r) c (d x)
    let rc := fun x => PaidSmallAuxiliary.right G hN i (index_mem G hm hN r) c (d x)
    HasSupportedProfile read
      (fun x => (primary x, ((NodeProgram.run (test x) (program (lc x) q t)).1,
        (NodeProgram.run (test x) (program (rc x) q t)).1)))
      (fun x => ((callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (lp x)) ∪ callSupport (test x) (rp x)) ∪
        (callSupport (test x) (program (lc x) q t) ∪
          callSupport (test x) (program (rc x) q t)))
      (fun x => primaryCost G hm hN r x + auxiliaryCost G hm hN r t x) := by
  exact PaidGatedPrimaryAuxiliary.widthFour_supported hL read τ q hq h G hN
    (pivot hm hN r) (index G hm hN r) (index_lt G hm hN r) (index_mem G hm hN r)
    (contains G hm hN r) (fun x => (neighbor_promises G hm hN r x).1)
    (fun x => (neighbor_promises G hm hN r x).2) t

end MonoidProduct.DyadicNode.PaidCentralDiscovery
