import MonoidProduct.Tropical.PaidNeighborCalls

set_option linter.style.header false

/-! # Actual paid three-locator histories
The boundary-discovery part of `constant.tex`, `lem:ut-hidden-or`, composes
actual pivot and conditional neighbor calls. The root context is retained prior
history; no local factor is assumed and no block ordinal is returned.
-/
namespace MonoidProduct.DyadicNode.PaidPrimaryHistory
open PaidBlockLocator PaidNeighborCalls MidpointHullSearch WindowHullSearch
open Tropical.ExactHistory Tropical.LocalQuery QuantumQueryComplexity
variable {L : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- Boundary labels form a finite alphabet of source nodes and two sentinels. -/
noncomputable instance boundaryFintype : Fintype (Boundary L) :=
  Fintype.ofInjective (fun b : Boundary L => match b with
    | .left => (none : Option (Option (DyadicNode L)))
    | .hull u => some (some u)
    | .right => some none) (by
      intro a b hab
      cases a <;> cases b <;> simp_all)

/-- Physical addresses touched by an actual boundary call. -/
def callSupport (test : DyadicNode L → Bool)
    (p : NodeProgram L (Option (Boundary L) × Option (Boundary L))) :
    Set (Fin (2 ^ L)) := {j | ∃ u ∈ (NodeProgram.run test p).2, j ∈ u.positions}

/-- Conditional existing-neighbor cost; an absent call costs exactly zero. -/
noncomputable def neighborCost (enabled : Prop) [Decidable enabled] (mass : ℝ) : ℝ :=
  if enabled then 14336 * Tropical.WidthThree.fullDualConstant * Real.sqrt mass else 0

/-- The left call has its own-mass profile, including zero cost and empty
executed support when the public host endpoint suppresses it. -/
theorem left_supported {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (i : X → ℕ) (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (lo : ℕ) (a : Boundary L)
    (ha : ∀ x, a = physicalBoundary (Saturated letter (read x) τ) (h x) (i x))
    (hne : lo < a.coordinate / 2 → ∀ x, 0 < i x) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.left lo a q)).1)
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.left lo a q))
      (fun x => neighborCost (lo < a.coordinate / 2)
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) := by
  classical
  by_cases he : lo < a.coordinate / 2
  · simpa only [neighborCost, ite_eq_left he, callSupport] using
      widthFour_left_supported hL read τ q hq h i hi (hne he) lo a ha he
  · simpa only [neighborCost, ite_eq_right he] using
      HasSupportedProfile.const read _ (fun x y => by
        rw [left_absent _ _ _ _ (Nat.le_of_not_gt he),
          left_absent _ _ _ _ (Nat.le_of_not_gt he)]) _

/-- The right call is charged only when present, at its own block's mass. -/
theorem right_supported {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (i : X → ℕ) (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hiHost : ℕ) (b : Boundary L)
    (hb : ∀ x, b = physicalBoundary (Saturated letter (read x) τ) (h x) (i x + 1))
    (hne : b.coordinate / 2 < hiHost →
      ∀ x, i x + 1 < hullCount (Saturated letter (read x) τ)) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.right hiHost b q)).1)
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.right hiHost b q))
      (fun x => neighborCost (b.coordinate / 2 < hiHost)
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  classical
  by_cases he : b.coordinate / 2 < hiHost
  · simpa only [neighborCost, ite_eq_left he, callSupport] using
      widthFour_right_supported hL read τ q hq h i hi (hne he) hiHost b hb he
  · simpa only [neighborCost, ite_eq_right he] using
      HasSupportedProfile.const read _ (fun x y => by
        rw [right_absent _ _ _ _ (Nat.le_of_not_gt he),
          right_absent _ _ _ _ (Nat.le_of_not_gt he)]) _

/-- The retained physical descriptor is the two semantic cuts, not the hidden
index. The theorem below derives its factor from the executable pivot locator. -/
noncomputable def descriptor (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) : Boundary L × Boundary L :=
  (physicalBoundary S h i, physicalBoundary S h (i + 1))

/-- The physical descriptor is literally the actual locator answer with
public defaults removed. Correctness proves both options present, so these
defaults are never used; no hidden ordinal is exposed. -/
theorem descriptor_eq_run {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (q : DyadicNode L) (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) (c i : ℕ) (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i) :
    descriptor S h i =
      ((NodeProgram.run test (doubling L c q.lo)).1.1.getD .left,
        (NodeProgram.run test (doubling L c q.lo)).1.2.getD .right) := by
  rw [doubling_eq_physical_boundaries test hexact hmono hleaf hq h hi hp]
  rfl

/-- Three actual boundary calls compose on literal retained-label fibers.
Only geometric correctness premises remain: there are no assumed local-call
profiles. Existing neighbors pay their own mass; suppressed calls pay zero.
This pays discovery only, not the subsequent matrix payloads or root context. -/
theorem widthFour_history_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x))
    (lo hiHost : ℕ)
    (hl : ∀ x, lo < (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x)).coordinate / 2 → 0 < i x)
    (hr : ∀ x, (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x + 1)).coordinate / 2 < hiHost →
      i x + 1 < hullCount (Saturated letter (read x) τ)) :
    let test := fun x u => saturationBit τ (u.product letter (read x))
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    let lp := fun x => PaidNeighborCalls.left lo (d x).1 q
    let rp := fun x => PaidNeighborCalls.right hiHost (d x).2 q
    HasSupportedProfile read
      (fun x => ((d x, (NodeProgram.run (test x) (lp x)).1),
        (NodeProgram.run (test x) (rp x)).1))
      (fun x => (callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (lp x)) ∪ callSupport (test x) (rp x))
      (fun x => (14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x)) +
        neighborCost (lo < (d x).1.coordinate / 2)
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) +
        neighborCost ((d x).2.coordinate / 2 < hiHost)
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  classical
  dsimp only
  have hex (x : X) := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x)))
    (saturationBit_product_eq_true letter (read x) τ)
    (saturated_hereditary hL (read x) τ) (not_saturated_leaf hL (read x) τ)
    (hq x) (h x) (hi x) (hp x)
  have hzero := (widthFour_doubling_supported_mass hL read τ q hq h c i hi hp).ofKer
    (g := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x))
    (fun x y => by rw [hex x, hex y]; simp [descriptor])
  apply (hzero.descriptorCompose ?_).descriptorCompose ?_
  · intro a
    have ha (x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a}) :=
      congrArg Prod.fst x.property
    have hf := left_supported hL (fun x : {x // descriptor
      (Saturated letter (read x) τ) (h x) (i x) = a} =>
        read x.val) τ q
      (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val)
      (fun x => hi x.val) lo a.1 (fun x => (ha x).symm)
      (fun he x => hl x.val (by
        change lo < (descriptor _ _ _).1.coordinate / 2
        rw [ha x]
        exact he))
    simp only [ha]
    exact hf
  · intro a
    have hb (x : {x // (descriptor (Saturated letter (read x) τ) (h x) (i x),
        (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
          (PaidNeighborCalls.left lo
            (descriptor (Saturated letter (read x) τ) (h x) (i x)).1 q)).1) = a}) :=
      (congrArg (fun z => z.1.2) x.property :
        (descriptor (Saturated letter (read x.val) τ) (h x.val) (i x.val)).2 = a.1.2)
    have hf := right_supported hL (fun x : {x //
      (descriptor (Saturated letter (read x) τ) (h x) (i x),
        (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
          (PaidNeighborCalls.left lo
            (descriptor (Saturated letter (read x) τ) (h x) (i x)).1 q)).1) = a} =>
        read x.val) τ q
      (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val)
      (fun x => hi x.val) hiHost a.1.2 (fun x => (hb x).symm)
      (fun he x => hr x.val (by
        change (descriptor _ _ _).2.coordinate / 2 < hiHost
        rw [hb x]
        exact he))
    simp only [hb]
    exact hf

end MonoidProduct.DyadicNode.PaidPrimaryHistory
