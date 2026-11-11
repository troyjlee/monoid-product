import MonoidProduct.Tropical.PaidSmallAuxiliary

set_option linter.style.header false

/-! # Paid primary history followed by derived auxiliary discovery
The full primary output is retained before a fresh public seed is used for the
two derived children. This is discovery only: root preparation and recursive
matrix payloads are not asserted by these local profiles (`lem:ut-hidden-or`).
-/
namespace MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidPrimaryHistory
open PaidDerivedAuxiliary Tropical Tropical.ExactHistory Tropical.LocalQuery QuantumQueryComplexity
open scoped BigOperators
variable {L N lo m : ℕ} {X σ : Type} [Fintype X] [Fintype σ] [DecidableEq σ]
set_option synthInstance.maxSize 256


/-- Compose actual pivot and neighbor discovery with the two actual auxiliary
programs derived from the paid descriptor. The fiber used for composition fixes
the entire primary answer, including both neighbor answers. Every cost and
support is that of an executed call, and no primary or child factor is assumed.
The root witness and retained parent geometry remain prior-history promises. -/
theorem widthFour_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (hN : m ≤ N) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x))
    (hl : ∀ x, lo < (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x)).coordinate / 2 → 0 < i x)
    (hr : ∀ x, (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x + 1)).coordinate / 2 < lo + m →
      i x + 1 < hullCount (Saturated letter (read x) τ))
    (r : PublicCellSeeds.Seed N) :
    let test := fun x u => saturationBit τ (u.product letter (read x))
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    let lp := fun x => PaidNeighborCalls.left lo (d x).1 q
    let rp := fun x => PaidNeighborCalls.right (lo + m) (d x).2 q
    let primary := fun x => ((d x, (NodeProgram.run (test x) (lp x)).1),
      (NodeProgram.run (test x) (rp x)).1)
    let lc := fun x => PaidSmallAuxiliary.left G hN i hin c (d x)
    let rc := fun x => PaidSmallAuxiliary.right G hN i hin c (d x)
    HasSupportedProfile read
      (fun x => (primary x, ((NodeProgram.run (test x) (program (lc x) q r)).1,
        (NodeProgram.run (test x) (program (rc x) q r)).1)))
      (fun x => ((callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (lp x)) ∪ callSupport (test x) (rp x)) ∪
        (callSupport (test x) (program (lc x) q r) ∪
          callSupport (test x) (program (rc x) q r)))
      (fun x => ((14336 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x)) +
        neighborCost (lo < (d x).1.coordinate / 2)
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) +
        neighborCost ((d x).2.coordinate / 2 < lo + m)
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) +
        (profile (lc x) WidthThree.fullDualConstant r ⟨x, rfl⟩ +
          profile (rc x) WidthThree.fullDualConstant r ⟨x, rfl⟩)) := by
  classical
  dsimp only
  apply (widthFour_history_supported hL read τ q hq h c i hi hp lo (lo + m) hl hr).descriptorCompose
  intro a
  let e : {x // ((descriptor (Saturated letter (read x) τ) (h x) (i x),
      (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.left lo
          (descriptor (Saturated letter (read x) τ) (h x) (i x)).1 q)).1),
      (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.right (lo + m)
          (descriptor (Saturated letter (read x) τ) (h x) (i x)).2 q)).1) = a} →
      Fiber (fun x => Saturated letter (read x) τ) h i a.1.1 :=
    fun x => ⟨x.val, congrArg (fun z => z.1.1) x.property⟩
  have H := (PaidSmallAuxiliary.widthFour_supported hL read τ q hq h G hN i hin
    c a.1.1 r).comap e
  convert H using 1 <;> try rfl
  all_goals
    funext x
    rcases x with ⟨x, hx⟩
    subst a
    rfl

omit [Fintype X] [Fintype σ] [DecidableEq σ] in
/-- Conditional on the entire primary answer, the fresh common public seed
costs at most `4 * 14336 * A * P/M` from the constructed children.
The neighbor answers remain fixed in this fiber; neither selects a new seed law. -/
theorem expected_profile_on_primary
    {S : X → DyadicNode L → Prop} {h : ∀ x, 0 < hullCount (S x)}
    (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (test : X → DyadicNode L → Bool) (q : DyadicNode L) (c : ℕ) (A : ℝ)
    (hA : 0 ≤ A) :
    let d := fun x => descriptor (S x) (h x) (i x)
    let primary := fun x => ((d x,
      (NodeProgram.run (test x) (PaidNeighborCalls.left lo (d x).1 q)).1),
      (NodeProgram.run (test x) (PaidNeighborCalls.right (lo + m) (d x).2 q)).1)
    ∀ a, ∀ x : {x // primary x = a},
      let y : Fiber S h i a.1.1 := ⟨x.val, congrArg (fun z => z.1.1) x.property⟩
      (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
        (profile (PaidSmallAuxiliary.left G hN i hin c a.1.1) A r y +
          profile (PaidSmallAuxiliary.right G hN i hin c a.1.1) A r y)) ≤
        4 * 14336 * A * (G.host x.val).pot / (m : ℝ) := by
  intro d primary a x
  exact PaidSmallAuxiliary.expected_profile_le G hN i hin c a.1.1 A hA
    ⟨x.val, congrArg (fun z => z.1.1) x.property⟩

end MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary
