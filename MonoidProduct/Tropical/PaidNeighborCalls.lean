import MonoidProduct.Tropical.PaidBlockDoublingSupport
import MonoidProduct.Tropical.DyadicIntegralCuts

set_option linter.style.header false

/-! # Neighbor boundary calls from retained physical labels
The fixed-lattice calls in `constant.tex`, `lem:ut-hidden-or`, inspect the
coordinate of an already paid pivot delimiter. They neither query an ordinal
nor rediscover the root context. Endpoint premises below describe a prior
history fiber, and do not make the pivot discovery free.
-/
namespace MonoidProduct.DyadicNode.PaidNeighborCalls
open PaidBlockLocator MidpointHullSearch WindowHullSearch
open Tropical.ExactHistory Tropical.LocalQuery
variable {L : ℕ}

/-- Locate immediately to the left of a retained delimiter, unless that
delimiter is the public host's left endpoint. -/
def left (hostLo : ℕ) (boundary : Boundary L) (q : DyadicNode L) :
    NodeProgram L (Option (Boundary L) × Option (Boundary L)) :=
  if hostLo < boundary.coordinate / 2 then
    doubling L (boundary.coordinate / 2 - 1) q.lo else .pure (none, none)

/-- Locate immediately to the right of a retained delimiter, unless that
delimiter is the public host's right endpoint. -/
def right (hostHi : ℕ) (boundary : Boundary L) (q : DyadicNode L) :
    NodeProgram L (Option (Boundary L) × Option (Boundary L)) :=
  if boundary.coordinate / 2 < hostHi then
    doubling L (boundary.coordinate / 2) q.lo else .pure (none, none)

/-- The last lattice point at a pivot's left delimiter belongs to its
immediate predecessor, including when the predecessor is the first block. -/
theorem left_point {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {i : ℕ}
    (hi : i < hullCount S) (hpos : 0 < i) :
    (((physicalBoundary S h i).coordinate / 2 - 1 : ℕ) + 1 : ℝ) ∈
      (physicalFamily S h).logicalBlock (i - 1) := by
  have he := naturalLogicalCut_agrees h hleaf (j := i) (by omega)
  have hzero := (physicalFamily S h).logicalCut_strict hpos (by omega)
  rw [Tropical.PhysicalBlocks.HullFamily.logicalCut_zero, ← he] at hzero
  have hn : 0 < naturalLogicalCut S h i := by exact_mod_cast hzero
  have hnat : naturalLogicalCut S h i - 1 + 1 = naturalLogicalCut S h i := by omega
  change ((naturalLogicalCut S h i - 1 : ℕ) : ℝ) + 1 ∈ _
  have hr : ((naturalLogicalCut S h i - 1 : ℕ) : ℝ) + 1 =
      (naturalLogicalCut S h i : ℝ) := by exact_mod_cast hnat
  rw [hr, he]
  change _ < _ ∧ _ ≤ _
  have hs := (physicalFamily S h).logicalCut_lt_succ (i := i - 1) (by omega)
  have hid : i - 1 + 1 = i := by omega
  rw [hid] at hs ⊢
  exact ⟨hs, le_rfl⟩

/-- Integrality places the next lattice point in the immediate successor,
without any bound involving the pivot's mass. -/
theorem right_point {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {i : ℕ}
    (hi : i + 1 < hullCount S) :
    (((physicalBoundary S h (i + 1)).coordinate / 2 : ℕ) + 1 : ℝ) ∈
      (physicalFamily S h).logicalBlock (i + 1) := by
  have he := naturalLogicalCut_agrees h hleaf (j := i + 1) (by omega)
  have he' := naturalLogicalCut_agrees h hleaf (j := i + 1 + 1) (by omega)
  have hs := (physicalFamily S h).logicalCut_lt_succ (i := i + 1) (by omega)
  rw [← he, ← he'] at hs
  have hn : naturalLogicalCut S h (i + 1) < naturalLogicalCut S h (i + 1 + 1) :=
    by exact_mod_cast hs
  have hn' : (naturalLogicalCut S h (i + 1) : ℝ) + 1 ≤
      (naturalLogicalCut S h (i + 1 + 1) : ℝ) := by exact_mod_cast hn
  change (physicalFamily S h).logicalCut (i + 1) <
    (naturalLogicalCut S h (i + 1) : ℝ) + 1 ∧ _
  rw [← he, ← he']
  exact ⟨by linarith, hn'⟩

/-- An absent left neighbor makes no node calls. -/
theorem left_absent (test : DyadicNode L → Bool) (hostLo : ℕ)
    (boundary : Boundary L) (q : DyadicNode L)
    (h : boundary.coordinate / 2 ≤ hostLo) :
    NodeProgram.run test (left hostLo boundary q) = ((none, none), []) := by
  simp [left, Nat.not_lt.mpr h, NodeProgram.run]

/-- An absent right neighbor makes no node calls. -/
theorem right_absent (test : DyadicNode L → Bool) (hostHi : ℕ)
    (boundary : Boundary L) (q : DyadicNode L)
    (h : hostHi ≤ boundary.coordinate / 2) :
    NodeProgram.run test (right hostHi boundary q) = ((none, none), []) := by
  simp [right, Nat.not_lt.mpr h, NodeProgram.run]

/-- The actual left call returns the original neighbor's two physical labels.
The pivot ordinal occurs only in this semantic specification. -/
theorem left_exact {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (q : DyadicNode L) (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) (i : ℕ) (hi : i < hullCount S)
    (hne : 0 < i) (hostLo : ℕ) (boundary : Boundary L)
    (hb : boundary = physicalBoundary S h (i))
    (hen : hostLo < boundary.coordinate / 2) :
    (NodeProgram.run test (left hostLo boundary q)).1 =
      (some (physicalBoundary S h (i - 1)),
        some (physicalBoundary S h ((i - 1) + 1))) := by
  rw [left, ite_eq_left hen, hb]
  exact doubling_eq_physical_boundaries test hexact hmono hleaf hq h
    (by omega) (left_point h hleaf hi hne)

/-- The actual right call returns the original neighbor's two physical labels.
The pivot ordinal occurs only in this semantic specification. -/
theorem right_exact {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (q : DyadicNode L) (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) (i : ℕ) (_hi : i < hullCount S)
    (hne : i + 1 < hullCount S) (hostHi : ℕ) (boundary : Boundary L)
    (hb : boundary = physicalBoundary S h (i + 1))
    (hen : boundary.coordinate / 2 < hostHi) :
    (NodeProgram.run test (right hostHi boundary q)).1 =
      (some (physicalBoundary S h (i + 1)),
        some (physicalBoundary S h ((i + 1) + 1))) := by
  rw [right, ite_eq_left hen, hb]
  exact doubling_eq_physical_boundaries test hexact hmono hleaf hq h
    (by omega) (right_point h hleaf hne)

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- On a literal retained-pivot fiber, the existing left neighbor is located
with its own `14336 C₃ sqrt(D)` profile, supported on the actual executed trace.
Neither a block count nor an ordinal is supplied to the executable call. -/
theorem widthFour_left_supported {letter : σ → TMat 4}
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
        (left hostLo boundary q)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (left hostLo boundary q)).2, j ∈ u.positions})
      (fun x => 14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))) := by
  classical
  rw [left, ite_eq_left hen]
  apply widthFour_doubling_supported_mass hL read τ q hq h _ (fun x => i x - 1)
  · intro x
    have := hi x
    have := hne x
    omega
  · intro x
    rw [hb x]
    exact left_point (h x) (not_saturated_leaf hL (read x) τ) (hi x) (hne x)

/-- On a literal retained-pivot fiber, the existing right neighbor is located
with its own `14336 C₃ sqrt(D)` profile, supported on the actual executed trace.
Neither a block count nor an ordinal is supplied to the executable call. -/
theorem widthFour_right_supported {letter : σ → TMat 4}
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
        (right hostHi boundary q)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (right hostHi boundary q)).2, j ∈ u.positions})
      (fun x => 14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  classical
  rw [right, ite_eq_left hen]
  apply widthFour_doubling_supported_mass hL read τ q hq h _ (fun x => i x + 1)
  · intro x
    have := hi x
    have := hne x
    omega
  · intro x
    rw [hb x]
    exact right_point (h x) (not_saturated_leaf hL (read x) τ) (hne x)

/-- On a whole-block host, comparing the paid left delimiter with the
public host cut detects exactly the existence of a predecessor inside the host. -/
theorem left_enabled_iff {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {a i : ℕ}
    (hai : a ≤ i) (hi : i < hullCount S) :
    naturalLogicalCut S h a < (physicalBoundary S h i).coordinate / 2 ↔ a < i := by
  change naturalLogicalCut S h a < naturalLogicalCut S h i ↔ a < i
  constructor
  · intro hn
    by_contra hni
    have : a = i := by omega
    simp [this] at hn
  · intro hai'
    have hs := (physicalFamily S h).logicalCut_strict hai' (by omega)
    rw [← naturalLogicalCut_agrees h hleaf (j := a) (by omega),
      ← naturalLogicalCut_agrees h hleaf (j := i) (by omega)] at hs
    exact_mod_cast hs

/-- The public right host endpoint detects exactly an existing successor;
no call crosses an erased host gap. -/
theorem right_enabled_iff {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {i b : ℕ}
    (hib : i < b) (hb : b ≤ hullCount S) :
    (physicalBoundary S h (i + 1)).coordinate / 2 < naturalLogicalCut S h b ↔
      i + 1 < b := by
  change naturalLogicalCut S h (i + 1) < naturalLogicalCut S h b ↔ i + 1 < b
  constructor
  · intro hn
    by_contra hni
    have : i + 1 = b := by omega
    simp [this] at hn
  · intro hib'
    have hs := (physicalFamily S h).logicalCut_strict hib' (by omega)
    rw [← naturalLogicalCut_agrees h hleaf (j := i + 1) (by omega),
      ← naturalLogicalCut_agrees h hleaf (j := b) (by omega)] at hs
    exact_mod_cast hs

omit [Fintype σ] in
/-- On an absent-neighbor history fiber the left call has zero profile and
empty support, not a charge for root discovery or for the pivot block. -/
theorem left_absent_supported (read : X → Fin (2 ^ L) → σ)
    (test : X → DyadicNode L → Bool) (hostLo : ℕ)
    (boundary : Boundary L) (q : DyadicNode L)
    (h : boundary.coordinate / 2 ≤ hostLo) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (test x) (left hostLo boundary q)).1)
      (fun _ => ∅) (fun _ => 0) := by
  classical
  apply HasSupportedProfile.const
  intro x y
  rw [left_absent (test x) hostLo boundary q h, left_absent (test y) hostLo boundary q h]

omit [Fintype σ] in
/-- On an absent-neighbor history fiber the right call is constant and free. -/
theorem right_absent_supported (read : X → Fin (2 ^ L) → σ)
    (test : X → DyadicNode L → Bool) (hostHi : ℕ)
    (boundary : Boundary L) (q : DyadicNode L)
    (h : hostHi ≤ boundary.coordinate / 2) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (test x) (right hostHi boundary q)).1)
      (fun _ => ∅) (fun _ => 0) := by
  classical
  apply HasSupportedProfile.const
  intro x y
  rw [right_absent (test x) hostHi boundary q h, right_absent (test y) hostHi boundary q h]

/-- The literal outcome fiber of the actual paid pivot locator. The subtype
records only the two returned physical labels, never the hidden block index. -/
abbrev PivotFiber (test : X → DyadicNode L → Bool) (c : ℕ) (q : DyadicNode L)
    (a b : Boundary L) :=
  {x : X // (NodeProgram.run (test x) (doubling L c q.lo)).1 = (some a, some b)}

/-- Specialization to the literal pivot-history fiber: the paid locator's
returned left label supplies the neighbor query, and the factor charges that
neighbor's actual mass. The pivot call and retained root context remain prior
paid history; this theorem charges only the new neighbor call. -/
theorem widthFour_left_on_pivot_fiber {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x))
    (a b : Boundary L) (hostLo : ℕ)
    (hne : ∀ x : PivotFiber (fun x u => saturationBit τ (u.product letter (read x)))
      c q a b, 0 < i x.val)
    (hen : hostLo < a.coordinate / 2) :
    HasSupportedProfile
      (fun x : PivotFiber (fun x u => saturationBit τ (u.product letter (read x)))
        c q a b => read x.val)
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x.val)))
        (left hostLo a q)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x.val)))
        (left hostLo a q)).2, j ∈ u.positions})
      (fun x => 14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x.val) τ) (h x.val)).mass
          (i x.val - 1))) := by
  apply widthFour_left_supported
    (X := PivotFiber (fun x u => saturationBit τ (u.product letter (read x))) c q a b)
    hL (fun x => read x.val) τ q
    (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val)
    (fun x => hi x.val) hne hostLo a _ hen
  intro x
  have he := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x.val)))
    (saturationBit_product_eq_true letter (read x.val) τ)
    (saturated_hereditary hL (read x.val) τ)
    (not_saturated_leaf hL (read x.val) τ) (hq x.val) (h x.val) (hi x.val) (hp x.val)
  have hout := x.property.symm.trans he
  exact Option.some.inj (congrArg Prod.fst hout)

/-- Specialization to the literal pivot-history fiber: the paid locator's
returned right label supplies the neighbor query, and the factor charges that
neighbor's actual mass. The pivot call and retained root context remain prior
paid history; this theorem charges only the new neighbor call. -/
theorem widthFour_right_on_pivot_fiber {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x))
    (a b : Boundary L) (hostHi : ℕ)
    (hne : ∀ x : PivotFiber (fun x u => saturationBit τ (u.product letter (read x)))
      c q a b, i x.val + 1 < hullCount (Saturated letter (read x.val) τ))
    (hen : b.coordinate / 2 < hostHi) :
    HasSupportedProfile
      (fun x : PivotFiber (fun x u => saturationBit τ (u.product letter (read x)))
        c q a b => read x.val)
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x.val)))
        (right hostHi b q)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x.val)))
        (right hostHi b q)).2, j ∈ u.positions})
      (fun x => 14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x.val) τ) (h x.val)).mass
          (i x.val + 1))) := by
  apply widthFour_right_supported
    (X := PivotFiber (fun x u => saturationBit τ (u.product letter (read x))) c q a b)
    hL (fun x => read x.val) τ q
    (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val)
    (fun x => hi x.val) hne hostHi b _ hen
  intro x
  have he := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x.val)))
    (saturationBit_product_eq_true letter (read x.val) τ)
    (saturated_hereditary hL (read x.val) τ)
    (not_saturated_leaf hL (read x.val) τ) (hq x.val) (h x.val) (hi x.val) (hp x.val)
  have hout := x.property.symm.trans he
  exact Option.some.inj (congrArg Prod.snd hout)

end MonoidProduct.DyadicNode.PaidNeighborCalls
