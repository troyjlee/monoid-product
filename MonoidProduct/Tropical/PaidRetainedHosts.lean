import MonoidProduct.Tropical.PaidAuxiliaryCalls
import MonoidProduct.Tropical.PaidNeighborCalls
import MonoidProduct.Tropical.NeighborLocalAlgorithm

set_option linter.style.header false

/-! # Child hosts determined by paid boundary labels

A literal output fiber of the paid pivot locator fixes both physical child
endpoints. The original block indices may still vary with the input. This
constructs the retained-host data needed by auxiliary calls, without treating
child endpoints or an index lookup as additional advice (`lem:ut-hidden-or`).
-/
namespace MonoidProduct.DyadicNode.PaidRetainedHosts
open PaidBlockLocator PaidAuxiliaryCalls Tropical.NeighborBlockGeometry
open Tropical.NeighborAuxiliaryLedger Tropical.NeighborLocalAlgorithm
variable {L : ℕ}

/-- Any integral realization of the original cuts agrees with the coordinate
read from the paid physical boundary, including both sentinels. -/
theorem cut_eq_boundary {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (C : IntegralCuts (physicalFamily S h)) {i : ℕ} (hi : i ≤ hullCount S) :
    C.cut i = (physicalBoundary S h i).coordinate / 2 := by
  have hc := physicalBoundary_coordinate S h hi
  rw [← C.agrees i (by omega)] at hc
  have hn : (physicalBoundary S h i).coordinate = 2 * C.cut i := by
    exact_mod_cast hc
  rw [hn]
  omega

/-- The full original lattice is a retained host without supplied hidden
endpoints. Its cuts are constructed from the intrinsic minimal hull family. -/
noncomputable def rootHost {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x))
    (hleaf : ∀ x u, u.height = 0 → ¬ S x u) :
    PaidAuxiliaryCalls.RetainedHost S h 0 (2 ^ L) where
  cuts x := physicalIntegralCuts (h x) (hleaf x)
  host x := Host.ofInterval (physicalIntegralCuts (h x) (hleaf x))
    (a := 0) (b := hullCount (S x)) (h x) (by have := h x; omega)
  left_eq x := naturalLogicalCut_zero (S x) (h x)
  length_eq x := by
    change naturalLogicalCut (S x) (h x) (hullCount (S x)) -
      naturalLogicalCut (S x) (h x) 0 = 2 ^ L
    rw [naturalLogicalCut_zero, naturalLogicalCut_last, Nat.sub_zero]

namespace RetainedHost
variable {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} {lo m : ℕ} (G : PaidAuxiliaryCalls.RetainedHost S h lo m)

/-- The upper endpoint of a retained original host is also fixed by its
retained lower endpoint and length. -/
theorem right_eq (x : X) : (G.cuts x).cut (G.host x).right = lo + m := by
  have hm := (G.cuts x).mono (G.host x).ordered (G.host x).bounded
  have hl := G.left_eq x
  have hd := G.length_eq x
  omega

/-- True retained pivot labels give an ordered nonempty block contained in
the public host. No endpoint inequalities are supplied as additional advice. -/
theorem label_geometry (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (a b : Boundary L)
    (ha : ∀ x, a = physicalBoundary (S x) (h x) (i x))
    (hb : ∀ x, b = physicalBoundary (S x) (h x) (i x + 1)) (x : X) :
    lo ≤ a.coordinate / 2 ∧ a.coordinate / 2 < b.coordinate / 2 ∧
      b.coordinate / 2 ≤ lo + m := by
  have hcount := h x
  have hbound := (G.host x).bounded
  have hinx := hin x
  have hea : (G.cuts x).cut (i x) = a.coordinate / 2 := by
    rw [ha x]; exact cut_eq_boundary (h x) (G.cuts x) (by omega)
  have heb : (G.cuts x).cut (i x + 1) = b.coordinate / 2 := by
    rw [hb x]; exact cut_eq_boundary (h x) (G.cuts x) (by omega)
  have hl := (G.cuts x).mono hinx.1 (show i x ≤ hullCount (S x) - 1 + 1 by omega)
  have hm := (cut_lt (G.cuts x) (by omega : i x ≤ hullCount (S x) - 1 + 1)
    (by omega : i x + 1 ≤ hullCount (S x) - 1 + 1)).mpr (by omega : i x < i x + 1)
  have hr := (G.cuts x).mono (show i x + 1 ≤ (G.host x).right by omega) hbound
  rw [G.left_eq x, hea] at hl
  rw [hea, heb] at hm
  rw [heb, right_eq G x] at hr
  exact ⟨hl, hm, hr⟩

/-- The paid descriptor alone names strictly smaller physical recursion states.
This bound includes either empty child and does not depend on hidden ordinals. -/
theorem label_children_smaller (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (a b : Boundary L)
    (ha : ∀ x, a = physicalBoundary (S x) (h x) (i x))
    (hb : ∀ x, b = physicalBoundary (S x) (h x) (i x + 1)) (x : X) :
    a.coordinate / 2 - lo < m ∧ lo + m - b.coordinate / 2 < m := by
  have hg := label_geometry G i hin a b ha hb x
  omega

/-- Restriction to any exact-history fiber keeps the same public host. -/
def comap {Y : Type} (f : Y → X) :
    PaidAuxiliaryCalls.RetainedHost (fun y => S (f y)) (fun y => h (f y)) lo m where
  cuts y := G.cuts (f y)
  host y := G.host (f y)
  left_eq y := G.left_eq (f y)
  length_eq y := G.length_eq (f y)

/-- A retained left boundary and the original containing-block specification
construct the nonempty left auxiliary host. Hidden indices are proof-side only. -/
noncomputable def left (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (a : Boundary L)
    (ha : ∀ x, a = physicalBoundary (S x) (h x) (i x))
    (hne : lo < a.coordinate / 2) :
    PaidAuxiliaryCalls.RetainedHost S h lo (a.coordinate / 2 - lo) where
  cuts := G.cuts
  host x := Host.ofInterval (G.cuts x) (a := (G.host x).left) (b := i x) (by
    have hi : i x ≤ hullCount (S x) := by
      have := h x; have := (G.host x).bounded; have := hin x; omega
    have he : (G.cuts x).cut (i x) = a.coordinate / 2 := by
      rw [ha x]; exact cut_eq_boundary (h x) (G.cuts x) hi
    apply (cut_lt (G.cuts x) (by
      have := h x; have := (G.host x).bounded; have := (G.host x).ordered; omega)
      (by omega)).mp
    rw [G.left_eq x, he]
    exact hne) (by have := h x; have := (G.host x).bounded; have := hin x; omega)
  left_eq := G.left_eq
  length_eq x := by
    change (G.cuts x).cut (i x) - (G.cuts x).cut (G.host x).left = _
    rw [G.left_eq x, ha x, cut_eq_boundary (h x) (G.cuts x) (by
      have := h x; have := (G.host x).bounded; have := hin x; omega)]

/-- The corresponding right auxiliary host is determined by the other paid
boundary and the already retained parent endpoint. -/
noncomputable def right (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (b : Boundary L)
    (hb : ∀ x, b = physicalBoundary (S x) (h x) (i x + 1))
    (hne : b.coordinate / 2 < lo + m) :
    PaidAuxiliaryCalls.RetainedHost S h (b.coordinate / 2) (lo + m - b.coordinate / 2) where
  cuts := G.cuts
  host x := Host.ofInterval (G.cuts x) (a := i x + 1) (b := (G.host x).right) (by
    have hi : i x + 1 ≤ hullCount (S x) := by
      have := h x; have := (G.host x).bounded; have := hin x; omega
    have he : (G.cuts x).cut (i x + 1) = b.coordinate / 2 := by
      rw [hb x]; exact cut_eq_boundary (h x) (G.cuts x) hi
    apply (cut_lt (G.cuts x) (by omega) (G.host x).bounded).mp
    rw [right_eq G x, he]
    exact hne) (G.host x).bounded
  left_eq x := by
    change (G.cuts x).cut (i x + 1) = _
    rw [hb x]
    exact cut_eq_boundary (h x) (G.cuts x) (by
      have := h x; have := (G.host x).bounded; have := hin x; omega)
  length_eq x := by
    change (G.cuts x).cut (G.host x).right - (G.cuts x).cut (i x + 1) = _
    rw [right_eq G x, hb x, cut_eq_boundary (h x) (G.cuts x) (by
      have := h x; have := (G.host x).bounded; have := hin x; omega)]

end RetainedHost

section PaidFiber
variable {X : Type} (S : X → DyadicNode L → Prop)
    (test : X → DyadicNode L → Bool)
    (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x))
    (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (S x)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (S x))
    (hp : ∀ x, (c + 1 : ℝ) ∈ (physicalFamily (S x) (h x)).logicalBlock (i x))
    (a b : Boundary L)

include hexact hmono hleaf hq hi hp

/-- Literal equality of the paid adaptive output certifies both retained
labels, even if their hidden original ordinal varies across the fiber. -/
theorem fiber_labels (x : PaidNeighborCalls.PivotFiber test c q a b) :
    a = physicalBoundary (S x.val) (h x.val) (i x.val) ∧
      b = physicalBoundary (S x.val) (h x.val) (i x.val + 1) := by
  have he := doubling_eq_physical_boundaries (test x.val) (hexact x.val)
    (hmono x.val) (hleaf x.val) (hq x.val) (h x.val) (hi x.val) (hp x.val)
  have hout := x.property.symm.trans he
  exact ⟨Option.some.inj (congrArg Prod.fst hout), Option.some.inj (congrArg Prod.snd hout)⟩

/-- On a literal paid pivot fiber, the left child host required by an actual
auxiliary call is constructed from the parent host and the paid label. -/
noncomputable def leftOnFiber {lo m : ℕ} (G : PaidAuxiliaryCalls.RetainedHost S h lo m)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (hne : lo < a.coordinate / 2) :
    PaidAuxiliaryCalls.RetainedHost
      (fun x : PaidNeighborCalls.PivotFiber test c q a b => S x.val)
      (fun x => h x.val) lo (a.coordinate / 2 - lo) :=
  RetainedHost.left (RetainedHost.comap G Subtype.val) (fun x => i x.val) (fun x => hin x.val) a
    (fun x => (fiber_labels S test hexact hmono hleaf q hq h c i hi hp a b x).1) hne

/-- The right child is constructed on the same exact primary fiber. Fresh
auxiliary randomness is drawn only after this fixed physical host is retained. -/
noncomputable def rightOnFiber {lo m : ℕ} (G : PaidAuxiliaryCalls.RetainedHost S h lo m)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (hne : b.coordinate / 2 < lo + m) :
    PaidAuxiliaryCalls.RetainedHost
      (fun x : PaidNeighborCalls.PivotFiber test c q a b => S x.val)
      (fun x => h x.val) (b.coordinate / 2) (lo + m - b.coordinate / 2) :=
  RetainedHost.right (RetainedHost.comap G Subtype.val) (fun x => i x.val) (fun x => hin x.val) b
    (fun x => (fiber_labels S test hexact hmono hleaf q hq h c i hi hp a b x).2) hne

end PaidFiber
end MonoidProduct.DyadicNode.PaidRetainedHosts
