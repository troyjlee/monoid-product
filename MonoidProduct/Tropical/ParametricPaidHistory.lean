import MonoidProduct.Tropical.WidthParametricPayload
import MonoidProduct.Tropical.PaidPrimaryHistory

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Actual width-parametric paid discovery histories
The boundary discovery of `lem:ut-hidden-or` is paid solely by smaller-output
records. Optional neighbors retain their actual execution supports and masses.
-/
namespace MonoidProduct.DyadicNode.ParametricPaidHistory
open PaidBlockLocator PaidNeighborCalls PaidPrimaryHistory MidpointHullSearch WindowHullSearch
open Tropical Tropical.ExactHistory Tropical.LocalQuery QuantumQueryComplexity
open WidthParametricPayload
variable {L k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]
variable (H : SmallerOutput σ k)

/-- Two actual smaller records determine saturation, with one Boolean mask.
The cost is `4 C sqrt(size)` and every address remains on the original node. -/
theorem supported_saturation {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * H.coefficient * Real.sqrt (u.positions.card : ℝ)) := by
  classical
  have hl := supported_nodeWord u read
    (H.factor (fun a => (hL a).leadingPrincipal))
  have hr := supported_nodeWord u read
    (H.factor (fun a => (hL a).trailingPrincipal))
  have hf := (hl.pair hr).boolOutput
    (fun x => saturationBit τ (u.product letter (read x))) (by
      intro x y hxy
      have hl := H.determines _ _ (congrArg Prod.fst hxy)
      have hr := H.determines _ _ (congrArg Prod.snd hxy)
      simp only [u.product_eq_linProd_localAddress, saturationBit,
        widestSwitch_linProd (fun a => (hL a).toIsUtri), hl, hr])
  convert hf using 1
  rw [card_positions]
  push_cast
  ring

/-- Arbitrary-width adaptive boundary discovery has the proved inputwise
`14336 C sqrt(D)` profile. All marking, radius, and geometric
premises are discharged from actual pure products and containing-block geometry.
The previously paid last hull remains an explicit retained context. -/
theorem discovery_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x))) (doubling L c q.lo)).2,
        j ∈ u.positions})
      (fun x => 14336 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => (4 * H.coefficient) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_saturation H hL read τ u).supportedProfile
  have hf := doubling_supported_mass
    (fun x u => saturationBit τ (u.product letter (read x)))
    (fun x => Saturated letter (read x) τ)
    (fun x => saturationBit_product_eq_true letter (read x) τ)
    (fun x => saturated_hereditary hL (read x) τ)
    (fun x => not_saturated_leaf hL (read x) τ)
    q hq h c i hi hp (4 * H.coefficient) (mul_nonneg (by norm_num) H.nonneg)
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  exact hf.mono (fun _ => le_of_eq (by ring))
    (fun _ => Set.Subset.refl _)

/-- On a literal retained-pivot fiber, the existing left neighbor is located
with its own `14336 C sqrt(D)` profile, supported on the actual executed trace.
Neither a block count nor an ordinal is supplied to the executable call. -/
theorem existing_left_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (i : X → ℕ) (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hne : ∀ x, 0 < i x) (hostLo : ℕ) (boundary : Boundary L)
    (hb : ∀ x, boundary = physicalBoundary (Saturated letter (read x) τ) (h x) (i x))
    (hen : hostLo < boundary.coordinate / 2) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.left hostLo boundary q)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.left hostLo boundary q)).2, j ∈ u.positions})
      (fun x => 14336 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) := by
  classical
  rw [PaidNeighborCalls.left, ite_eq_left hen]
  apply discovery_supported H hL read τ q hq h _ (fun x => i x - 1)
  · intro x
    have := hi x
    have := hne x
    omega
  · intro x
    rw [hb x]
    exact left_point (h x) (not_saturated_leaf hL (read x) τ) (hi x) (hne x)

/-- On a literal retained-pivot fiber, the existing right neighbor is located
with its own `14336 C sqrt(D)` profile, supported on the actual executed trace.
Neither a block count nor an ordinal is supplied to the executable call. -/
theorem existing_right_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (i : X → ℕ) (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hne : ∀ x, i x + 1 < hullCount (Saturated letter (read x) τ))
    (hostHi : ℕ) (boundary : Boundary L)
    (hb : ∀ x, boundary =
      physicalBoundary (Saturated letter (read x) τ) (h x) (i x + 1))
    (hen : boundary.coordinate / 2 < hostHi) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.right hostHi boundary q)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (PaidNeighborCalls.right hostHi boundary q)).2, j ∈ u.positions})
      (fun x => 14336 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  classical
  rw [PaidNeighborCalls.right, ite_eq_left hen]
  apply discovery_supported H hL read τ q hq h _ (fun x => i x + 1)
  · intro x
    have := hi x
    have := hne x
    omega
  · intro x
    rw [hb x]
    exact right_point (h x) (not_saturated_leaf hL (read x) τ) (hne x)

/-- Conditional existing-neighbor cost; an absent call costs exactly zero. -/
noncomputable def neighborCost (enabled : Prop) [Decidable enabled] (mass : ℝ) : ℝ :=
  if enabled then 14336 * H.coefficient * Real.sqrt mass else 0

/-- The left call has its own-mass profile, including zero cost and empty
executed support when the public host endpoint suppresses it. -/
theorem left_supported {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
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
      (fun x => neighborCost H (lo < a.coordinate / 2)
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) := by
  classical
  by_cases he : lo < a.coordinate / 2
  · simpa only [neighborCost, ite_eq_left he, callSupport] using
      existing_left_supported H hL read τ q hq h i hi (hne he) lo a ha he
  · simpa only [neighborCost, ite_eq_right he] using
      HasSupportedProfile.const read _ (fun x y => by
        rw [left_absent _ _ _ _ (Nat.le_of_not_gt he),
          left_absent _ _ _ _ (Nat.le_of_not_gt he)]) _

/-- The right call is charged only when present, at its own block's mass. -/
theorem right_supported {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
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
      (fun x => neighborCost H (b.coordinate / 2 < hiHost)
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  classical
  by_cases he : b.coordinate / 2 < hiHost
  · simpa only [neighborCost, ite_eq_left he, callSupport] using
      existing_right_supported H hL read τ q hq h i hi (hne he) hiHost b hb he
  · simpa only [neighborCost, ite_eq_right he] using
      HasSupportedProfile.const read _ (fun x y => by
        rw [right_absent _ _ _ _ (Nat.le_of_not_gt he),
          right_absent _ _ _ _ (Nat.le_of_not_gt he)]) _

/-- Three actual boundary calls compose on literal retained-label fibers.
Only geometric correctness premises remain: there are no assumed local-call
profiles. Existing neighbors pay their own mass; suppressed calls pay zero.
This pays discovery only, not the subsequent matrix payloads or root context. -/
theorem history_supported {letter : σ → TMat (k + 4)}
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
      (fun x => (14336 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x)) +
        neighborCost H (lo < (d x).1.coordinate / 2)
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) +
        neighborCost H ((d x).2.coordinate / 2 < hiHost)
          ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  classical
  dsimp only
  have hex (x : X) := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x)))
    (saturationBit_product_eq_true letter (read x) τ)
    (saturated_hereditary hL (read x) τ) (not_saturated_leaf hL (read x) τ)
    (hq x) (h x) (hi x) (hp x)
  have hzero := (discovery_supported H hL read τ q hq h c i hi hp).ofKer
    (g := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x))
    (fun x y => by rw [hex x, hex y]; simp [descriptor])
  apply (hzero.descriptorCompose ?_).descriptorCompose ?_
  · intro a
    have ha (x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a}) :=
      congrArg Prod.fst x.property
    have hf := left_supported H hL (fun x : {x // descriptor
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
    have hf := right_supported H hL (fun x : {x //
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

end MonoidProduct.DyadicNode.ParametricPaidHistory
