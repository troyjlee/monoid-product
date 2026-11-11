import MonoidProduct.Tropical.PaidCentralDiscovery
import MonoidProduct.Tropical.NeighborGatedContinuation

set_option linter.style.header false

/-! # Actual paid observations in the reciprocal continuation
The small-erasure gate supplies executed observations; skipped large erasures
supply zero. Recursive child factors remain explicit and fixed before sampling.
This connects the local discovery and continuation ledgers of `lem:ut-hidden-or`.
-/
namespace MonoidProduct.DyadicNode.PaidGatedContinuation
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory
open PaidDerivedAuxiliary PaidPrimaryHistory
open Tropical Tropical.NeighborBlockGeometry Tropical.NeighborAuxiliaryLedger
open Tropical.NeighborAuxiliaryPublicSeeds Tropical.NeighborORContinuation
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators
variable {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- The uniform public cell construction commutes with length transport. -/
theorem cell_cast {a b : ℕ} (he : a = b) (ha : 0 < a) (hb : 0 < b)
    (haN : a ≤ N) (hbN : b ≤ N) (r : PublicCellSeeds.Seed N) :
    Fin.cast he (PublicCellSeeds.cell r a ha haN) =
      PublicCellSeeds.cell r b hb hbN := by
  subst b
  rfl

/-- An actually executed optional child returns the original-host public-seed
observation. Its marginal laws therefore need no additional moment premise. -/
theorem sample_eq_observe (child : Child S h N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed N) (x : X)
    (hN : (child.geometry.cuts x).cut (child.geometry.host x).right -
      (child.geometry.cuts x).cut (child.geometry.host x).left ≤ N) :
    PaidSmallAuxiliary.sample (some child) (test x) q r =
      observe (child.geometry.host x) hN r := by
  rw [PaidSmallAuxiliary.sample_true child test hexact hmono hleaf q hq r x]
  unfold observe RetainedHost.cell
  congr 1
  exact cell_cast (child.geometry.length_eq x).symm child.positive
    (child.geometry.host x).nonempty child.bounded hN r

/-- The literal pair of decoded actual gated programs on a paid descriptor fiber. -/
noncomputable def observations (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) : Fin 2 → ℝ :=
  ![PaidSmallAuxiliary.sample (PaidSmallAuxiliary.left G hN i hin c d) test q r,
    PaidSmallAuxiliary.sample (PaidSmallAuxiliary.right G hN i hin c d) test q r]

/-- Rejected public gates give the constant observation vector without queries. -/
theorem observations_disabled (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (hg : ¬ PaidSmallAuxiliary.Gate lo m c d)
    (test : DyadicNode L → Bool) (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :
    observations G hN i hin c d test q r = fun _ => 0 := by
  have hs := PaidSmallAuxiliary.skipped_samples G hN i hin c d hg test q r
  funext j
  fin_cases j <;> simp [observations, hs.1, hs.2]

/-- Either original child has at most the retained parent's public length. -/
theorem child_bounds (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    (G.cuts x).cut (PaidCentralDiscovery.index G hm hN r x) -
      (G.cuts x).cut (G.host x).left ≤ N ∧
    (G.cuts x).cut (G.host x).right -
      (G.cuts x).cut (PaidCentralDiscovery.index G hm hN r x + 1) ≤ N := by
  have hi := PaidCentralDiscovery.index_mem G hm hN r x
  have hb := (G.host x).bounded
  have hl := (G.cuts x).mono hi.1 (show PaidCentralDiscovery.index G hm hN r x ≤ _ by omega)
  have hr := (G.cuts x).mono (show PaidCentralDiscovery.index G hm hN r x ≤
    (G.host x).right by omega) hb
  have hl' := (G.cuts x).mono (show (G.host x).left ≤
    PaidCentralDiscovery.index G hm hN r x + 1 by omega)
    (show PaidCentralDiscovery.index G hm hN r x + 1 ≤ _ by omega)
  have he := G.length_eq x
  omega

/-- Actual decoded programs agree with the small-gated geometric observations
for the original two children selected by the public central pivot. -/
theorem observations_eq (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (x : X)
    (hl : (G.host x).left < PaidCentralDiscovery.index G hm hN r x)
    (hr : PaidCentralDiscovery.index G hm hN r x + 1 < (G.host x).right)
    (t : PublicCellSeeds.Seed N) :
    let i := PaidCentralDiscovery.index G hm hN r
    let d := descriptor (S x) (h x) (i x)
    let c := PaidCentralDiscovery.pivot (lo := lo) hm hN r
    let H := leftHost (G.cuts x) (G.host x).ordered (G.host x).bounded
      (PaidCentralDiscovery.cell G hm hN r x) hl
    let K := rightHost (G.cuts x) (G.host x).ordered (G.host x).bounded
      (PaidCentralDiscovery.cell G hm hN r x) hr
    observations G hN i (PaidCentralDiscovery.index_mem G hm hN r) c d (test x) q t =
      NeighborGatedContinuation.observations (decide (PaidSmallAuxiliary.Gate lo m c d))
        H K (child_bounds G hm hN r x).1 (child_bounds G hm hN r x).2 t := by
  classical
  dsimp only
  let i := PaidCentralDiscovery.index G hm hN r
  let d := descriptor (S x) (h x) (i x)
  let c := PaidCentralDiscovery.pivot (lo := lo) hm hN r
  let y : Fiber S h i d := ⟨x, rfl⟩
  by_cases hg : PaidSmallAuxiliary.Gate lo m c d
  · have low := PaidSmallAuxiliary.gate_lower hg
    have hgl : lo < d.1.coordinate / 2 ∧ d.1.coordinate / 2 ≤ lo + m := by
      unfold PaidSmallAuxiliary.Gate at hg; omega
    have hgr : lo ≤ d.2.coordinate / 2 ∧ d.2.coordinate / 2 < lo + m := by
      unfold PaidSmallAuxiliary.Gate at hg; omega
    change observations G hN i (PaidCentralDiscovery.index_mem G hm hN r) c d (test x) q t = _
    simp only [observations, PaidSmallAuxiliary.left, PaidSmallAuxiliary.right,
      ite_eq_left hg, leftOnFiber, rightOnFiber,
      PaidDerivedAuxiliary.left, PaidDerivedAuxiliary.right,
      dite_eq_left hgl, dite_eq_left hgr]
    have hlt := sample_eq_observe
      (Child.mk lo (d.1.coordinate / 2 - lo) (by omega) (by omega)
        (PaidRetainedHosts.RetainedHost.left (PaidRetainedHosts.RetainedHost.comap G Subtype.val)
          (fun z : Fiber S h i d => i z.val)
          (fun z => PaidCentralDiscovery.index_mem G hm hN r z.val)
          d.1 (fun z => (congrArg Prod.fst z.property).symm) hgl.1))
      (fun z : Fiber S h i d => test z.val) (fun z => hexact z.val)
      (fun z => hmono z.val) (fun z => hleaf z.val) q (fun z => hq z.val) t y
      (child_bounds G hm hN r x).1
    have hrt := sample_eq_observe
      (Child.mk (d.2.coordinate / 2) (lo + m - d.2.coordinate / 2) (by omega) (by omega)
        (PaidRetainedHosts.RetainedHost.right (PaidRetainedHosts.RetainedHost.comap G Subtype.val)
          (fun z : Fiber S h i d => i z.val)
          (fun z => PaidCentralDiscovery.index_mem G hm hN r z.val)
          d.2 (fun z => (congrArg Prod.snd z.property).symm) hgr.2))
      (fun z : Fiber S h i d => test z.val) (fun z => hexact z.val)
      (fun z => hmono z.val) (fun z => hleaf z.val) q (fun z => hq z.val) t y
      (child_bounds G hm hN r x).2
    erw [hlt, hrt]
    dsimp [c, d, i] at hg
    simp only [decide_eq_true hg,
      NeighborGatedContinuation.observations, ite_true,
      NeighborAuxiliaryPublicSeeds.observations]
    rfl
  · have hs := observations_disabled G hN i (PaidCentralDiscovery.index_mem G hm hN r)
      c d hg (test x) q t
    rw [hs]
    dsimp [c, d, i] at hg
    simp [hg, NeighborGatedContinuation.observations]

/-- The actual central paid gate is certified by the erased original block's
physical mass, with no additional gate-equivalence assumption. -/
theorem gate_small (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    decide (PaidSmallAuxiliary.Gate lo m (PaidCentralDiscovery.pivot (lo := lo) hm hN r)
      (descriptor (S x) (h x) (PaidCentralDiscovery.index G hm hN r x))) = true ↔
      8 * (physicalFamily (S x) (h x)).mass (PaidCentralDiscovery.index G hm hN r x) ≤
        length (physicalFamily (S x) (h x)) (G.host x).left (G.host x).right := by
  rw [decide_eq_true_eq]
  have he := PaidSmallAuxiliary.gate_iff_small G (PaidCentralDiscovery.index G hm hN r)
    (PaidCentralDiscovery.index_mem G hm hN r) (PaidCentralDiscovery.pivot hm hN r)
    (descriptor (S x) (h x) (PaidCentralDiscovery.index G hm hN r x)) (by omega)
    (PaidCentralDiscovery.pivot_central hm hN r) ⟨x, rfl⟩
    (PaidCentralDiscovery.contains G hm hN r x)
  change _ ↔ _ ≤ (G.host x).mass
  rw [PaidSmallAuxiliary.retained_mass]
  exact he

/-- Actual paid observations give the two-child reciprocal saving under the
fresh public seed. Child families, their profile bounds, and the positive selector
are fixed before that seed varies. This is not full recursive OR assembly. -/
theorem two_child_saved {Y I : Type} [Finite Y] [Fintype I]
    (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (x : X)
    (hl : (G.host x).left < PaidCentralDiscovery.index G hm hN r x)
    (hr : PaidCentralDiscovery.index G hm hN r x + 1 < (G.host x).right)
    {B : ℝ} (hB : 0 ≤ B) (f g : Y → Bool) (left right : Family Y I) (y : Y)
    (hleft : left.load y ≤ physicalChildProfile B
      ((G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
        (PaidCentralDiscovery.cell G hm hN r x)
        (PaidCentralDiscovery.cell_central G hm hN r x) hl hr).lengths
      ((G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
        (PaidCentralDiscovery.cell G hm hN r x)
        (PaidCentralDiscovery.cell_central G hm hN r x) hl hr).potentials 0)
    (hright : right.load y ≤ physicalChildProfile B
      ((G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
        (PaidCentralDiscovery.cell G hm hN r x)
        (PaidCentralDiscovery.cell_central G hm hN r x) hl hr).lengths
      ((G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
        (PaidCentralDiscovery.cell G hm hN r x)
        (PaidCentralDiscovery.cell_central G hm hN r x) hl hr).potentials 1) :
    let i := PaidCentralDiscovery.index G hm hN r
    let d := descriptor (S x) (h x) (i x)
    let c := PaidCentralDiscovery.pivot (lo := lo) hm hN r
    let e := (G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
      (PaidCentralDiscovery.cell G hm hN r x)
      (PaidCentralDiscovery.cell_central G hm hN r x) hl hr
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N)) (fun t =>
      (continuation f g
        (gamma (physicalQ e.lengths)
          (observations G hN i (PaidCentralDiscovery.index_mem G hm hN r) c d (test x) q t) 0)
        (gamma (physicalQ e.lengths)
          (observations G hN i (PaidCentralDiscovery.index_mem G hm hN r) c d (test x) q t) 1)
        left right).load y) ≤
      ReciprocalWeightBudget.budget B (m : ℝ) (G.host x).pot -
        B * (G.host x).pot / (m : ℝ) / 10 := by
  classical
  dsimp only
  simp_rw [observations_eq G hm hN r test hexact hmono hleaf q hq x hl hr]
  have ht := NeighborGatedContinuation.two_child_saved (G.cuts x)
    (G.host x).ordered (G.host x).bounded (PaidCentralDiscovery.cell G hm hN r x)
    (PaidCentralDiscovery.cell_central G hm hN r x) hl hr
    (child_bounds G hm hN r x).1 (child_bounds G hm hN r x).2
    (decide (PaidSmallAuxiliary.Gate lo m (PaidCentralDiscovery.pivot hm hN r)
      (descriptor (S x) (h x) (PaidCentralDiscovery.index G hm hN r x))))
    (gate_small G hm hN r x) hB f g left right y hleft hright
  change _ ≤ ReciprocalWeightBudget.budget B (G.host x).mass (G.host x).pot -
    B * (G.host x).pot / (G.host x).mass / 10 at ht
  simpa only [PaidSmallAuxiliary.retained_mass] using ht

end MonoidProduct.DyadicNode.PaidGatedContinuation
