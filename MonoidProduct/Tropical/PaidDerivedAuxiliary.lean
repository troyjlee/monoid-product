import MonoidProduct.Tropical.PaidAuxiliaryHistory
import MonoidProduct.Tropical.PaidRetainedHosts

set_option linter.style.header false

/-! # Auxiliary calls on children derived from paid pivot labels
The parent host is retained history. Its literal pivot descriptor determines
both child endpoints. Public coordinate gates make nonexistent fibers harmless,
and original cuts and host witnesses are inherited rather than supplied anew.
This is the auxiliary discovery step of `lem:ut-hidden-or`.
-/
namespace MonoidProduct.DyadicNode.PaidDerivedAuxiliary
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidPrimaryHistory
open Tropical Tropical.ExactHistory Tropical.LocalQuery
open scoped BigOperators

variable {L N : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)} {lo m : ℕ}

/-- The left child exists only when its paid coordinate is inside the parent
and strictly above its lower endpoint. This gate also bounds its seed size. -/
noncomputable def left (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (a : Boundary L) (ha : ∀ x, a = physicalBoundary (S x) (h x) (i x)) :
    Option (Child S h N) :=
  if hg : lo < a.coordinate / 2 ∧ a.coordinate / 2 ≤ lo + m then
    some { lo := lo, size := a.coordinate / 2 - lo
           positive := by omega
           bounded := by omega
           geometry := PaidRetainedHosts.RetainedHost.left G i hin a ha hg.1 }
  else none

/-- The right child is built from the paid upper boundary and parent endpoint.
Out-of-parent coordinates select no call, including on impossible fibers. -/
noncomputable def right (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (b : Boundary L) (hb : ∀ x, b = physicalBoundary (S x) (h x) (i x + 1)) :
    Option (Child S h N) :=
  if hg : lo ≤ b.coordinate / 2 ∧ b.coordinate / 2 < lo + m then
    some { lo := b.coordinate / 2, size := lo + m - b.coordinate / 2
           positive := by omega
           bounded := by omega
           geometry := PaidRetainedHosts.RetainedHost.right G i hin b hb hg.2 }
  else none

/-- True retained labels always pass the extra containment gates. Thus on a
real input the left call is absent exactly for an empty left physical child. -/
theorem left_present_iff (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (a b : Boundary L) (ha : ∀ x, a = physicalBoundary (S x) (h x) (i x))
    (hb : ∀ x, b = physicalBoundary (S x) (h x) (i x + 1)) (x : X) :
    (left G hN i hin a ha).isSome = true ↔ lo < a.coordinate / 2 := by
  have hg := PaidRetainedHosts.RetainedHost.label_geometry G i hin a b ha hb x
  simp only [left]
  split_ifs with he
  · simp only [Option.isSome_some, true_iff]; exact he.1
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

/-- On a real retained history, the right call is absent exactly for an empty
right physical child, rather than through an input-dependent sampling law. -/
theorem right_present_iff (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (a b : Boundary L) (ha : ∀ x, a = physicalBoundary (S x) (h x) (i x))
    (hb : ∀ x, b = physicalBoundary (S x) (h x) (i x + 1)) (x : X) :
    (right G hN i hin b hb).isSome = true ↔ b.coordinate / 2 < lo + m := by
  have hg := PaidRetainedHosts.RetainedHost.label_geometry G i hin a b ha hb x
  simp only [right]
  split_ifs with he
  · simp only [Option.isSome_some, true_iff]; exact he.2
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

/-- A literal physical pivot descriptor fiber. The hidden ordinal is used
only to certify that the actual paid locator produced these two labels. -/
def Fiber (S : X → DyadicNode L → Prop) (h : ∀ x, 0 < hullCount (S x))
    (i : X → ℕ) (d : Boundary L × Boundary L) :=
  {x // descriptor (S x) (h x) (i x) = d}

/-- A paid descriptor fiber has a finite input alphabet inherited from the parent. -/
noncomputable instance fiberFintype [Fintype X]
    (i : X → ℕ) (d : Boundary L × Boundary L) : Fintype (Fiber S h i d) := by
  classical
  unfold Fiber
  infer_instance

/-- The semantic descriptor fiber is exactly the actual paid output fiber;
there is no oracle for an index, endpoint, or count in this restriction. -/
theorem fiber_iff_paid (test : X → DyadicNode L → Bool)
    (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x))
    (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (c : ℕ) (i : X → ℕ) (hi : ∀ x, i x < hullCount (S x))
    (hp : ∀ x, (c + 1 : ℝ) ∈ (physicalFamily (S x) (h x)).logicalBlock (i x))
    (d : Boundary L × Boundary L) (x : X) :
    descriptor (S x) (h x) (i x) = d ↔
      (NodeProgram.run (test x) (doubling L c q.lo)).1 = (some d.1, some d.2) := by
  rw [doubling_eq_physical_boundaries (test x) (hexact x) (hmono x)
    (hleaf x) (hq x) (h x) (hi x) (hp x)]
  simp [descriptor, Prod.ext_iff]

/-- Construct the left child on a literal paid descriptor fiber by restricting
the parent cuts, then using its retained lower physical boundary. -/
noncomputable def leftOnFiber (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (d : Boundary L × Boundary L) :
    Option (Child (fun x : Fiber S h i d => S x.val) (fun x => h x.val) N) :=
  left (PaidRetainedHosts.RetainedHost.comap G Subtype.val) hN
    (fun x => i x.val) (fun x => hin x.val) d.1
    (fun x => (congrArg Prod.fst x.property).symm)

/-- Construct the right child on the same fixed descriptor fiber. The host
uses the parent's original cuts; no new child host is an assumed input. -/
noncomputable def rightOnFiber (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (d : Boundary L × Boundary L) :
    Option (Child (fun x : Fiber S h i d => S x.val) (fun x => h x.val) N) :=
  right (PaidRetainedHosts.RetainedHost.comap G Subtype.val) hN
    (fun x => i x.val) (fun x => hin x.val) d.2
    (fun x => (congrArg Prod.snd x.property).symm)

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- Actual auxiliary factors on a paid descriptor fiber, with both child hosts
derived from the parent and its paid labels. Empty children have zero costs.
The root and parent host are prior retained history; no child factor is assumed. -/
theorem widthFour_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (d : Boundary L × Boundary L) (r : PublicCellSeeds.Seed N) :
    let leftChild := leftOnFiber G hN i hin d
    let rightChild := rightOnFiber G hN i hin d
    let test := fun x : Fiber (fun x => Saturated letter (read x) τ) h i d =>
      fun u => saturationBit τ (u.product letter (read x.val))
    HasSupportedProfile (fun x => read x.val)
      (fun x => ((NodeProgram.run (test x) (program leftChild q r)).1,
        (NodeProgram.run (test x) (program rightChild q r)).1))
      (fun x => callSupport (test x) (program leftChild q r) ∪
        callSupport (test x) (program rightChild q r))
      (fun x => profile leftChild WidthThree.fullDualConstant r x +
        profile rightChild WidthThree.fullDualConstant r x) := by
  classical
  exact widthFour_pair_supported hL
    (fun x : Fiber (fun x => Saturated letter (read x) τ) h i d => read x.val) τ q
    (fun x => hq x.val) (fun x => h x.val)
    (leftOnFiber G hN i hin d) (rightOnFiber G hN i hin d) r

omit [Fintype X] in
/-- Under the common fresh public seed the derived pair pays only its two
original child potential-per-mass charges, including either empty child. -/
theorem expected_profile (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (d : Boundary L × Boundary L) (A : ℝ) (x : Fiber S h i d) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (profile (leftOnFiber G hN i hin d) A r x +
        profile (rightOnFiber G hN i hin d) A r x)) ≤
      charge (leftOnFiber G hN i hin d) A x + charge (rightOnFiber G hN i hin d) A x :=
  expected_pair_profile _ _ A x

end MonoidProduct.DyadicNode.PaidDerivedAuxiliary
