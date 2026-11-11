import MonoidProduct.Tropical.PaidPrimaryPayload
import MonoidProduct.Tropical.PaidCentralDiscovery

set_option linter.style.header false

/-! # Full paid primary payload and auxiliary preparation
The complete rich primary output is retained before the two actual gated
auxiliary calls in `lem:ut-hidden-or`. The two fresh seeds pay their actual
profiles, with no assumed local factors or expected charges.
-/
namespace MonoidProduct.DyadicNode.PaidFullPreparation
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidPrimaryHistory
open PaidDerivedAuxiliary PaidCentralDiscovery Tropical Tropical.ExactHistory Tropical.LocalQuery
open scoped BigOperators
variable {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- The complete primary preparation profile includes boundary discovery and
all three canonical validations at each present block's own mass. -/
noncomputable def primaryCost (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  let i := index G hm hN r x
  PaidPrimaryPayload.preparationCost lo (lo + m) (descriptor (S x) (h x) i)
    ((physicalFamily (S x) (h x)).mass i)
    ((physicalFamily (S x) (h x)).mass (i - 1))
    ((physicalFamily (S x) (h x)).mass (i + 1))

/-- The actual discovery-and-validation profile equals the within-host three-block load. -/
theorem primaryCost_eq (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    primaryCost G hm hN r x = (14672 * WidthThree.fullDualConstant) *
      Tropical.PaidPrimaryAverage.withinHostLoad (physicalFamily (S x) (h x))
        (G.host x).left (G.host x).right (index G hm hN r x) := by
  have he := PaidPrimaryPayload.preparationCost_eq (h x) (G.cuts x)
    (index_mem G hm hN r x).1 (index_mem G hm hN r x).2 (G.host x).bounded
  simpa only [primaryCost, G.left_eq x, PaidRetainedHosts.RetainedHost.right_eq G x] using he

/-- Actual central primary discovery and validation have expected load
at most `24 * 14672 * C₃ * P/M`. -/
theorem expected_primary (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * primaryCost G hm hN r x) ≤
      24 * 14672 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) := by
  have hm' : 16 < (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left := by
    rw [G.length_eq x]; exact hm
  have hN' : (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left ≤ N := by
    rw [G.length_eq x]; exact hN
  have he := Tropical.PaidPrimaryAverage.public_withinHostLoad (G.cuts x)
    (G.host x).ordered (G.host x).bounded hm' hN'
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14672) WidthThree.fullDualConstant_nonneg)
  simp_rw [primaryCost_eq]
  have hc (r : PublicCellSeeds.Seed N) : PaidCentralDiscovery.cell G hm hN r x =
      PublicCellSeeds.central r _ hm' hN' := central_cast (G.length_eq x).symm hm hm' hN hN' r
  simpa only [index, hc, G.length_eq x, mul_assoc,
    NeighborAuxiliaryLedger.Host.pot] using he

/-- Two fresh public seeds pay the literal rich-primary-plus-gated-auxiliary profile
at most `409472 * C₃ * P/M`; no expected-charge hypothesis is assumed. -/
theorem expected_preparation (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      ∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t *
        (primaryCost G hm hN r x + auxiliaryCost G hm hN r t x)) ≤
      409472 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) := by
  have he := expected_primary G hm hN x
  calc
    _ = (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * primaryCost G hm hN r x) +
        ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          ∑ t : PublicCellSeeds.Seed N,
            PublicCellSeeds.weight _ t * auxiliaryCost G hm hN r t x := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        PublicCellSeeds.weight_sum, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 24 * 14672 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ) +
        ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          (4 * 14336 * WidthThree.fullDualConstant * (G.host x).pot / (m : ℝ)) := by
      exact add_le_add he (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (expected_auxiliary G hm hN r x)
          (PublicCellSeeds.weight_nonneg _ r))
    _ = _ := by rw [← Finset.sum_mul, PublicCellSeeds.weight_sum]; ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

open Classical in
set_option synthInstance.maxSize 256 in
/-- Actual central discovery and all three validated canonical payloads compose
with the two actual gated auxiliary programs, on fibers fixing the complete rich
primary history. The profile is precisely the one bounded by `expected_preparation`.
Only the genuine retained root and original whole-block host are prior promises. -/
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
    let boundary := fun x => PaidPrimaryPayload.history letter τ q lo (lo + m) (d x) (read x)
    let primary := fun x => (boundary x,
      PaidPrimaryPayload.payloads letter τ q (boundary x) (read x))
    let lc := fun x => PaidSmallAuxiliary.left G hN i (index_mem G hm hN r) c (d x)
    let rc := fun x => PaidSmallAuxiliary.right G hN i (index_mem G hm hN r) c (d x)
    HasSupportedProfile read
      (fun x => (primary x, ((NodeProgram.run (test x) (program (lc x) q t)).1,
        (NodeProgram.run (test x) (program (rc x) q t)).1)))
      (fun x => (((callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (lp x)) ∪ callSupport (test x) (rp x)) ∪
        PaidPrimaryPayload.payloadSupport q (boundary x)) ∪
        (callSupport (test x) (program (lc x) q t) ∪
          callSupport (test x) (program (rc x) q t)))
      (fun x => primaryCost G hm hN r x + auxiliaryCost G hm hN r t x) := by
  dsimp only
  let i := index G hm hN r
  let c := pivot (lo := lo) hm hN r
  let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
  let boundary := fun x => PaidPrimaryPayload.history letter τ q lo (lo + m) (d x) (read x)
  let primary := fun x => (boundary x,
    PaidPrimaryPayload.payloads letter τ q (boundary x) (read x))
  have hp := PaidPrimaryPayload.widthFour_supported hL read τ q hq h i
    (index_lt G hm hN r) lo (lo + m)
    (fun x => (neighbor_promises G hm hN r x).1)
    (fun x => (neighbor_promises G hm hN r x).2) c (contains G hm hN r)
  change HasSupportedProfile read primary _ (fun x => primaryCost G hm hN r x) at hp
  apply PaidPrimaryPayload.append read primary _ _ _ _ _ hp
  intro a
  let e : {x // primary x = a} →
      Fiber (fun x => Saturated letter (read x) τ) h i a.1.1.1 :=
    fun x => ⟨x.val, congrArg (fun z => z.1.1.1) x.property⟩
  have H := (PaidSmallAuxiliary.widthFour_supported hL read τ q hq h G hN i
    (index_mem G hm hN r) c a.1.1.1 t).comap e
  convert H using 1 <;> try rfl
  all_goals
    funext x
    rcases x with ⟨x, hx⟩
    subst a
    rfl

end MonoidProduct.DyadicNode.PaidFullPreparation
