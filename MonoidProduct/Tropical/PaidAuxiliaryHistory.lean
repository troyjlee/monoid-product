import MonoidProduct.Tropical.PaidAuxiliaryCalls
import MonoidProduct.Tropical.PaidPrimaryHistory

set_option linter.style.header false

/-! # Two actual auxiliary calls on retained physical hosts
The host descriptors and retained root context are fixed on a prior exact-history
fiber, before the fresh public seed is sampled. Missing children run no locator.
The profile charges are derived from the actual paid programs, rather than
assumed local factors. This is the auxiliary discovery step of `hid:neighbor-or`.
-/
namespace MonoidProduct.DyadicNode.PaidAuxiliaryHistory
open PaidBlockLocator PaidAuxiliaryCalls PaidPrimaryHistory
open Tropical Tropical.ExactHistory Tropical.LocalQuery
open scoped BigOperators

/-- A nonempty child retains only a physical offset and length for execution.
The original partition and host witness are correctness data, not oracle advice. -/
structure Child {L : ℕ} {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x)) (N : ℕ) where
  lo : ℕ
  size : ℕ
  positive : 0 < size
  bounded : size ≤ N
  geometry : RetainedHost S h lo size

variable {L N : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- Execute the actual public-seed locator for an existing child; a missing
child returns two absent labels and has an empty query trace. -/
def program (child : Option (Child S h N)) (q : DyadicNode L)
    (r : PublicCellSeeds.Seed N) : NodeProgram L (Option (Boundary L) × Option (Boundary L)) :=
  match child with
  | none => .pure (none, none)
  | some c => call c.lo c.size c.positive c.bounded q r

/-- Pointwise charge at the genuine original block selected by the paid call.
The absent-child charge is exactly zero. -/
noncomputable def profile (child : Option (Child S h N)) (A : ℝ)
    (r : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  match child with
  | none => 0
  | some c => 14336 * A * Real.sqrt ((physicalFamily (S x) (h x)).mass
      (c.geometry.index c.positive c.bounded r x))

/-- The expected charge uses each child's own original potential and mass. -/
noncomputable def charge (child : Option (Child S h N)) (A : ℝ) (x : X) : ℝ :=
  match child with
  | none => 0
  | some c => 14336 * A * (c.geometry.host x).pot / (c.geometry.host x).mass

/-- The optional call's expected profile follows from the actual uniform-cell
marginal, including the zero-call case. -/
theorem expected_profile (child : Option (Child S h N)) (A : ℝ) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * profile child A r x) ≤
      charge child A x := by
  cases child with
  | none => simp [profile, charge]
  | some c => exact c.geometry.expected_profile c.positive c.bounded A x

/-- Two children may share one fresh public seed. Linearity alone gives the
sum of their own-host charges, with no independence or nonempty-child premise. -/
theorem expected_pair_profile (left right : Option (Child S h N)) (A : ℝ) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (profile left A r x + profile right A r x)) ≤ charge left A x + charge right A x := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_le_add (expected_profile left A x) (expected_profile right A x)

/-- The decoded observation of an actual existing child equals its genuine
original-host cell statistic. Root and geometric premises are correctness
premises on the retained history, not extra executable inputs. -/
theorem observation_true (c : Child S h N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x))
    (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed N) (x : X) :
    observation c.size (NodeProgram.run (test x) (program (some c) q r)).1 =
      (c.geometry.host x).sample (c.geometry.cell c.positive c.bounded r x) := by
  have ht := cell_observation (test x) (hexact x) (hmono x) (hleaf x) q (hq x)
    (h x) (c.geometry.cuts x) (c.geometry.host x)
    (c.geometry.cell c.positive c.bounded r x)
  conv_lhs at ht =>
    arg 1
    rw [c.geometry.length_eq x]
  simpa only [program, call, pivot, RetainedHost.cell, Fin.val_cast,
    c.geometry.left_eq x] using ht

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- An optional actual auxiliary call has its proved supported profile.
Missing branches have empty executed support and zero cost. -/
theorem widthFour_optional_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (child : Option (Child (fun x => Saturated letter (read x) τ) h N))
    (r : PublicCellSeeds.Seed N) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (program child q r)).1)
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (program child q r))
      (profile child WidthThree.fullDualConstant r) := by
  classical
  cases child with
  | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) _
  | some c =>
    exact widthFour_supported hL read τ q hq h c.lo c.size c.positive
      c.bounded c.geometry r

/-- Two actual paid auxiliary outputs compose with the union of executed
supports and the pointwise sum of their derived profiles. Both physical child
descriptors and the retained root context are fixed before the auxiliary seed.
No root-discovery or prior-history cost is included in this local theorem. -/
theorem widthFour_pair_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (left right : Option (Child (fun x => Saturated letter (read x) τ) h N))
    (r : PublicCellSeeds.Seed N) :
    let test := fun x u => saturationBit τ (u.product letter (read x))
    HasSupportedProfile read
      (fun x => ((NodeProgram.run (test x) (program left q r)).1,
        (NodeProgram.run (test x) (program right q r)).1))
      (fun x => callSupport (test x) (program left q r) ∪
        callSupport (test x) (program right q r))
      (fun x => profile left WidthThree.fullDualConstant r x +
        profile right WidthThree.fullDualConstant r x) := by
  classical
  exact (widthFour_optional_supported hL read τ q hq h left r).descriptorCompose
    (fun _ => (widthFour_optional_supported hL read τ q hq h right r).comap Subtype.val)

/-- An optional actual auxiliary call has its proved supported profile.
Missing branches have empty executed support and zero cost. -/
theorem saturation_optional_supported {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ A : ℝ) (hA : 0 ≤ A) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (child : Option (Child (fun x => Saturated letter (read x) τ) h N))
    (r : PublicCellSeeds.Seed N)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (A * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (A * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (program child q r)).1)
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (program child q r))
      (profile child A r) := by
  classical
  cases child with
  | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) _
  | some c =>
    exact saturation_supported hL read τ A hA q hq h c.lo c.size
      c.positive
      c.bounded c.geometry r hleft hright

/-- Two actual paid auxiliary outputs compose with the union of executed
supports and the pointwise sum of their derived profiles. Both physical child
descriptors and the retained root context are fixed before the auxiliary seed.
No root-discovery or prior-history cost is included in this local theorem. -/
theorem saturation_pair_supported {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ A : ℝ) (hA : 0 ≤ A) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (left right : Option (Child (fun x => Saturated letter (read x) τ) h N))
    (r : PublicCellSeeds.Seed N)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (A * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (A * Real.sqrt ((2 : ℝ) ^ u.height))) :
    let test := fun x u => saturationBit τ (u.product letter (read x))
    HasSupportedProfile read
      (fun x => ((NodeProgram.run (test x) (program left q r)).1,
        (NodeProgram.run (test x) (program right q r)).1))
      (fun x => callSupport (test x) (program left q r) ∪
        callSupport (test x) (program right q r))
      (fun x => profile left A r x +
        profile right A r x) := by
  classical
  exact (saturation_optional_supported hL read τ A hA q hq h left r hleft hright).descriptorCompose
    (fun _ =>
      (saturation_optional_supported hL read τ A hA q hq h right r hleft hright).comap
        Subtype.val)

end MonoidProduct.DyadicNode.PaidAuxiliaryHistory
