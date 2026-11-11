import MonoidProduct.Tropical.PaidBlockDoublingSupport
import MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds

set_option linter.style.header false

/-! # Actual paid auxiliary cells on retained original hosts
The executable locator sees only retained physical endpoints, a retained last
hull and a public auxiliary seed. Hidden block indices occur only in proofs.
This implements the auxiliary-call step of `hid:neighbor-or`.
The first and second moments therefore apply to observations decoded from paid
boundary labels, rather than to an assumed oracle for block masses.
-/
namespace MonoidProduct.DyadicNode.PaidAuxiliaryCalls
open PaidBlockLocator Tropical Tropical.ExactHistory Tropical.LocalQuery
open Tropical.NeighborBlockGeometry Tropical.NeighborAuxiliaryLedger
open scoped BigOperators

/-- A public auxiliary seed selects an actual original cell at the retained
host offset. Neither a hull count nor a hidden block name is read. -/
def pivot {N : ℕ} (lo m : ℕ) (hm : 0 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) : ℕ :=
  lo + (PublicCellSeeds.cell r m hm hN).val

/-- The actual adaptive paid program at the selected auxiliary cell. The
already retained last hull supplies its cut without another root discovery. -/
def call {L N : ℕ} (lo m : ℕ) (hm : 0 < m) (hN : m ≤ N)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :=
  doubling L (pivot lo m hm hN r) q.lo

/-- Decode the block mass from the two paid labels' doubled coordinates.
Incomplete outputs have a harmless total default. -/
noncomputable def mass {L : ℕ} (v : Option (Boundary L) × Option (Boundary L)) : ℝ :=
  match v with
  | (some a, some b) => ((b.coordinate : ℝ) - (a.coordinate : ℝ)) / 2
  | _ => 0

/-- The auxiliary observation is a deterministic function of paid boundary
labels and the retained host length. -/
noncomputable def observation {L : ℕ} (m : ℕ)
    (v : Option (Boundary L) × Option (Boundary L)) : ℝ := Real.sqrt (mass v / m)

/-- Equal exact labels always yield equal auxiliary observations. -/
theorem observation_determined {L : ℕ} (m : ℕ)
    {v w : Option (Boundary L) × Option (Boundary L)} (h : v = w) :
    observation m v = observation m w := congrArg (observation m) h

variable {L N : ℕ} {S : DyadicNode L → Prop}

/-- Decoding true paid labels returns the original logical block mass,
including either sentinel case. -/
theorem mass_physical (h : 0 < hullCount S) {i : ℕ} (hi : i < hullCount S) :
    mass (some (physicalBoundary S h i), some (physicalBoundary S h (i + 1))) =
      (physicalFamily S h).mass i := by
  simp only [mass, physicalBoundary_coordinate S h (show i ≤ hullCount S by omega),
    physicalBoundary_coordinate S h (show i + 1 ≤ hullCount S by omega)]
  unfold PhysicalBlocks.HullFamily.mass
  ring

section Geometry
variable (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (q : DyadicNode L) (hq : WindowHullSearch.Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) (C : IntegralCuts (physicalFamily S h)) (H : Host C)

include hexact hmono hleaf hq

/-- The original host cell's hidden index is used only to certify the paid
locator's returned physical labels. -/
theorem cell_labels (p : H.Cell) :
    (NodeProgram.run test (doubling L (C.cut H.left + p.val) q.lo)).1 =
      (some (physicalBoundary S h (C.block H.ordered H.bounded p).val),
       some (physicalBoundary S h ((C.block H.ordered H.bounded p).val + 1))) := by
  apply doubling_eq_physical_boundaries test hexact hmono hleaf hq h
  · have := (C.block H.ordered H.bounded p).isLt
    omega
  · simpa only [Nat.cast_add, Nat.cast_one] using
      (C.block_spec H.ordered H.bounded p).2.2

/-- The actual paid observation agrees with the genuine original-host cell
statistic, not a surrogate distribution on surviving block names. -/
theorem cell_observation (p : H.Cell) :
    observation (C.cut H.right - C.cut H.left)
      (NodeProgram.run test (doubling L (C.cut H.left + p.val) q.lo)).1 = H.sample p := by
  rw [cell_labels test hexact hmono hleaf q hq h C H p]
  unfold observation Host.sample
  rw [mass_physical h (by have := (C.block H.ordered H.bounded p).isLt; omega),
    C.cellMass_eq H.ordered H.bounded _
      (C.block_spec H.ordered H.bounded p).1
      (C.block_spec H.ordered H.bounded p).2.1]

/-- Under the common public seed, the paid output yields precisely the
observation whose physical moments have already been proved. -/
theorem call_observation (hN : C.cut H.right - C.cut H.left ≤ N)
    (r : PublicCellSeeds.Seed N) :
    observation (C.cut H.right - C.cut H.left)
      (NodeProgram.run test (call (C.cut H.left) _ H.nonempty hN q r)).1 =
        NeighborAuxiliaryPublicSeeds.observe H hN r :=
  cell_observation test hexact hmono hleaf q hq h C H _

/-- The actual repeated-node trace, rather than an assumed scalar charge,
has the expected original potential-per-length bound. -/
theorem expected_trace (hN : C.cut H.right - C.cut H.left ≤ N) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (((NodeProgram.run test (call (C.cut H.left) _ H.nonempty hN q r)).2).map
        (fun u => Real.sqrt (u.positions.card : ℝ))).sum) ≤ 1792 * H.pot / H.mass := by
  apply NeighborAuxiliaryPublicSeeds.locator_load H hN
    (fun p => (((NodeProgram.run test (doubling L (C.cut H.left + p.val) q.lo)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum)
  intro p
  rw [C.cellMass_eq H.ordered H.bounded _
    (C.block_spec H.ordered H.bounded p).1
    (C.block_spec H.ordered H.bounded p).2.1]
  exact doubling_sqrt_mass_bound test hexact hmono hleaf hq h
    (by have := (C.block H.ordered H.bounded p).isLt; omega)
    (by simpa only [Nat.cast_add, Nat.cast_one] using
      (C.block_spec H.ordered H.bounded p).2.2)

end Geometry

/-- Geometric realization of retained host endpoints on one exact primary
history fiber. The original partition and block indices may vary with input;
only the physical offset and length are fixed before auxiliary sampling. -/
structure RetainedHost {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x)) (lo m : ℕ) where
  cuts : ∀ x, IntegralCuts (physicalFamily (S x) (h x))
  host : ∀ x, Host (cuts x)
  left_eq : ∀ x, (cuts x).cut (host x).left = lo
  length_eq : ∀ x, (cuts x).cut (host x).right - (cuts x).cut (host x).left = m

namespace RetainedHost
variable {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} {lo m : ℕ} (G : RetainedHost S h lo m)

/-- The publicly selected cell, transported to its original host. -/
def cell (hm : 0 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) (x : X) :
    (G.host x).Cell := Fin.cast (G.length_eq x).symm (PublicCellSeeds.cell r m hm hN)

/-- A correctness-side index for the actual selected original block. -/
noncomputable def index (hm : 0 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : ℕ :=
  ((G.cuts x).block (G.host x).ordered (G.host x).bounded (G.cell hm hN r x)).val

/-- The correctness-side selected block always belongs to the true partition. -/
theorem index_lt (hm : 0 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) (x : X) :
    G.index hm hN r x < hullCount (S x) := by
  have := ((G.cuts x).block (G.host x).ordered (G.host x).bounded
    (G.cell hm hN r x)).isLt
  have := h x
  unfold index
  omega

/-- Fixed physical endpoints make the selected pivot genuinely public even
though the containing original block can depend on the input. -/
theorem contains (hm : 0 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) (x : X) :
    (pivot lo m hm hN r + 1 : ℝ) ∈
      (physicalFamily (S x) (h x)).logicalBlock (G.index hm hN r x) := by
  have hp := ((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded
    (G.cell hm hN r x)).2.2
  simpa only [index, cell, Fin.val_cast, G.left_eq x, pivot,
    Nat.cast_add, Nat.cast_one] using hp
/-- The explicit exact-history profile envelope has the required expected
potential-per-length charge under the input-independent auxiliary seed law. -/
theorem expected_profile (hm : 0 < m) (hN : m ≤ N) (A : ℝ) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (14336 * A * Real.sqrt ((physicalFamily (S x) (h x)).mass
        (G.index hm hN r x)))) ≤ 14336 * A * (G.host x).pot / (G.host x).mass := by
  have hb : (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left ≤ N := by
    rw [G.length_eq x]
    exact hN
  have hh := NeighborAuxiliaryPublicSeeds.locator_load (G.host x) hb
    (fun p => 14336 * A * Real.sqrt ((physicalFamily (S x) (h x)).mass
      ((G.cuts x).block (G.host x).ordered (G.host x).bounded p).val))
    (c := 14336 * A) (fun p => by
      rw [(G.cuts x).cellMass_eq (G.host x).ordered (G.host x).bounded _
        ((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded p).1
        ((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded p).2.1])
  convert hh using 1
  apply Finset.sum_congr rfl
  intro r _
  have he : G.cell hm hN r x = PublicCellSeeds.cell r _ (G.host x).nonempty hb := by
    apply Fin.ext
    simp only [cell, PublicCellSeeds.cell, Fin.val_cast]
    apply congrArg (fun i : Fin N => (r i).val)
    apply Fin.ext
    exact congrArg (fun z => z - 1) (G.length_eq x).symm
  simp only [index, he]

end RetainedHost

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- On a primary-history fiber the actual public auxiliary call has a
supported profile of `14336 fullDualConstant sqrt(selected block mass)`.
No profile of the auxiliary answer or scalar load is assumed. -/
theorem widthFour_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (lo m : ℕ) (hm : 0 < m) (hN : m ≤ N)
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (r : PublicCellSeeds.Seed N) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (call lo m hm hN q r)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (call lo m hm hN q r)).2, j ∈ u.positions})
      (fun x => 14336 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass
          (G.index hm hN r x))) := by
  classical
  exact widthFour_doubling_supported_mass hL read τ q hq h (pivot lo m hm hN r)
    (G.index hm hN r) (G.index_lt hm hN r) (G.contains hm hN r)

/-- Supported previous-width factors pay each original-node query of the
actual auxiliary call. Only the selected trace contributes support. -/
theorem saturation_supported {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ A : ℝ) (hA : 0 ≤ A) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (lo m : ℕ) (hm : 0 < m) (hN : m ≤ N)
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (r : PublicCellSeeds.Seed N)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (A * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (A * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (call lo m hm hN q r)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (call lo m hm hN q r)).2, j ∈ u.positions})
      (fun x => 14336 * A *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass
          (G.index hm hN r x))) := by
  classical
  exact saturation_doubling_supported_mass hL read τ A hA q hq h (pivot lo m hm hN r)
    (G.index hm hN r) (G.index_lt hm hN r) (G.contains hm hN r) hleft hright

end MonoidProduct.DyadicNode.PaidAuxiliaryCalls
