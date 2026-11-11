import MonoidProduct.Tropical.PaidGatedContinuation

set_option linter.style.header false

/-! # Total reciprocal weights from public paid labels
The decoder is positive even on incompatible primary and auxiliary labels.
Clipping affects only invalid observations; no oracle or recursive factor is
introduced by this deterministic readout for `lem:ut-hidden-or`.
-/
namespace MonoidProduct.DyadicNode.PaidSharedWeights
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidDerivedAuxiliary
open Tropical Tropical.NeighborORContinuation
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights

/-- Raw outcomes of the two executed optional locator programs. -/
abbrev Labels (L : ℕ) :=
  (Option (Boundary L) × Option (Boundary L)) ×
    (Option (Boundary L) × Option (Boundary L))

/-- Public original-child lengths read only from retained endpoints. -/
def lengths {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L) : Fin 2 → ℝ :=
  ![(d.1.coordinate / 2 - lo : ℕ), (lo + m - d.2.coordinate / 2 : ℕ)]

/-- Total clipping keeps even incompatible raw labels in the unit interval. -/
noncomputable def clip (u : ℝ) : ℝ := max 0 (min 1 u)

/-- Every clipped observation lies in the unit interval. -/
theorem clip_range (u : ℝ) : 0 ≤ clip u ∧ clip u ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Genuine unit-interval observations are unchanged by clipping. -/
theorem clip_eq {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : clip u = u := by
  simp [clip, min_eq_right hu.2, max_eq_right hu.1]

/-- Decode both raw outputs using the public child lengths, then clip. -/
noncomputable def observations {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L)
    (a : Labels L) : Fin 2 → ℝ :=
  ![clip (observation (d.1.coordinate / 2 - lo) a.1),
    clip (observation (lo + m - d.2.coordinate / 2) a.2)]

/-- Every public auxiliary-label combination gives bounded observations. -/
theorem observations_range {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L)
    (a : Labels L) (j : Fin 2) :
    0 ≤ observations lo m d a j ∧ observations lo m d a j ≤ 1 := by
  fin_cases j <;> exact clip_range _

/-- Disabled raw calls decode to the constant zero vector. -/
theorem observations_disabled {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L) :
    observations lo m d ((none, none), (none, none)) = fun _ => 0 := by
  funext j
  fin_cases j <;> simp [observations, observation, mass, clip]

/-- Shared reciprocal weights use only public primary and auxiliary labels.
Empty-child configurations have the positive fallback weight one. -/
noncomputable def weights {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L)
    (a : Labels L) (j : Fin 2) : ℝ :=
  if ∀ k, 0 < lengths lo m d k then
    gamma (physicalQ (lengths lo m d)) (observations lo m d a) j else 1

/-- Positivity holds for all label combinations, without a reachability premise. -/
theorem weights_pos {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L)
    (a : Labels L) (j : Fin 2) : 0 < weights lo m d a j := by
  classical
  unfold weights
  split_ifs with h
  · exact gamma_pos (fun k => (physicalQ_pos h k).le) (physicalQ_sum h)
      (observations_range lo m d a) j (physicalQ_pos h j)
  · norm_num

/-- On positive public lengths the total decoder is exactly the reciprocal formula. -/
theorem weights_eq {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L)
    (a : Labels L) (hl : ∀ k, 0 < lengths lo m d k) (j : Fin 2) :
    weights lo m d a j =
      gamma (physicalQ (lengths lo m d)) (observations lo m d a) j := by
  simp [weights, hl]

variable {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- Retain the literal outputs of both actually executed gated programs. -/
noncomputable def outputs (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) : Labels L :=
  ((NodeProgram.run test (program (PaidSmallAuxiliary.left G hN i hin c d) q r)).1,
   (NodeProgram.run test (program (PaidSmallAuxiliary.right G hN i hin c d) q r)).1)

/-- Public decoding of actual outputs is the clipped actual sample vector.
This identity holds for every test oracle, not just on correct histories. -/
theorem observations_outputs (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :
    observations lo m d (outputs G hN i hin c d test q r) =
      fun j => clip (PaidGatedContinuation.observations G hN i hin c d test q r j) := by
  classical
  by_cases hg : PaidSmallAuxiliary.Gate lo m c d
  · have low := PaidSmallAuxiliary.gate_lower hg
    have hgl : lo < d.1.coordinate / 2 ∧ d.1.coordinate / 2 ≤ lo + m := by
      unfold PaidSmallAuxiliary.Gate at hg; omega
    have hgr : lo ≤ d.2.coordinate / 2 ∧ d.2.coordinate / 2 < lo + m := by
      unfold PaidSmallAuxiliary.Gate at hg; omega
    funext j
    fin_cases j <;> simp [observations, outputs, PaidGatedContinuation.observations,
      PaidSmallAuxiliary.sample, PaidSmallAuxiliary.left, PaidSmallAuxiliary.right,
      hg, leftOnFiber, rightOnFiber, PaidDerivedAuxiliary.left, PaidDerivedAuxiliary.right,
      hgl, hgr]
  · funext j
    fin_cases j <;> simp [observations, outputs, PaidGatedContinuation.observations,
      PaidSmallAuxiliary.sample, PaidSmallAuxiliary.left, PaidSmallAuxiliary.right,
      hg, program, NodeProgram.run, observation, mass, clip]

/-- Public descriptor lengths agree with the original geometric erasure lengths. -/
theorem lengths_reached (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X)
    (hl : (G.host x).left < PaidCentralDiscovery.index G hm hN r x)
    (hr : PaidCentralDiscovery.index G hm hN r x + 1 < (G.host x).right) :
    lengths lo m (PaidPrimaryHistory.descriptor (S x) (h x)
      (PaidCentralDiscovery.index G hm hN r x)) =
      ((G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
        (PaidCentralDiscovery.cell G hm hN r x)
        (PaidCentralDiscovery.cell_central G hm hN r x) hl hr).lengths := by
  have hi := PaidCentralDiscovery.index_mem G hm hN r x
  have hb := (G.host x).bounded
  have hc := h x
  have he₁ := PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x)
    (show PaidCentralDiscovery.index G hm hN r x ≤ hullCount (S x) by omega)
  have he₂ := PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x)
    (show PaidCentralDiscovery.index G hm hN r x + 1 ≤ hullCount (S x) by omega)
  funext j
  fin_cases j
  · change ((PaidPrimaryHistory.descriptor (S x) (h x)
        (PaidCentralDiscovery.index G hm hN r x)).1.coordinate / 2 - lo : ℕ) =
      NeighborBlockGeometry.length _ (G.host x).left (PaidCentralDiscovery.index G hm hN r x)
    rw [← (G.cuts x).length_eq hl.le (by omega), G.left_eq x, he₁]
    rfl
  · change ((lo + m - (PaidPrimaryHistory.descriptor (S x) (h x)
        (PaidCentralDiscovery.index G hm hN r x)).2.coordinate / 2 : ℕ) : ℝ) =
      NeighborBlockGeometry.length _ (PaidCentralDiscovery.index G hm hN r x + 1) (G.host x).right
    rw [← (G.cuts x).length_eq hr.le hb, PaidRetainedHosts.RetainedHost.right_eq G x, he₂]
    rfl

/-- On a true central history with two nonempty children, clipping leaves the
actual paid observations unchanged. No additional oracle or sample is used. -/
theorem observations_reached (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (x : X)
    (hl : (G.host x).left < PaidCentralDiscovery.index G hm hN r x)
    (hr : PaidCentralDiscovery.index G hm hN r x + 1 < (G.host x).right)
    (t : PublicCellSeeds.Seed N) :
    let i := PaidCentralDiscovery.index G hm hN r
    let d := PaidPrimaryHistory.descriptor (S x) (h x) (i x)
    let c := PaidCentralDiscovery.pivot (lo := lo) hm hN r
    observations lo m d
      (outputs G hN i (PaidCentralDiscovery.index_mem G hm hN r) c d (test x) q t) =
      PaidGatedContinuation.observations G hN i (PaidCentralDiscovery.index_mem G hm hN r)
        c d (test x) q t := by
  dsimp only
  rw [observations_outputs]
  funext j
  apply clip_eq
  rw [PaidGatedContinuation.observations_eq G hm hN r test hexact hmono hleaf q hq x hl hr]
  exact NeighborGatedContinuation.observations_range _ _ _ _ _ _ j

/-- The total public weights recover the genuine reciprocal continuation weights
on every reached central history. Children and their lengths are fixed before the
auxiliary seed varies; this is a deterministic readout, not a recursive factor. -/
theorem weights_reached (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (x : X)
    (hl : (G.host x).left < PaidCentralDiscovery.index G hm hN r x)
    (hr : PaidCentralDiscovery.index G hm hN r x + 1 < (G.host x).right)
    (t : PublicCellSeeds.Seed N) (j : Fin 2) :
    let i := PaidCentralDiscovery.index G hm hN r
    let d := PaidPrimaryHistory.descriptor (S x) (h x) (i x)
    let c := PaidCentralDiscovery.pivot (lo := lo) hm hN r
    let e := (G.cuts x).sampledErasure (G.host x).ordered (G.host x).bounded
      (PaidCentralDiscovery.cell G hm hN r x)
      (PaidCentralDiscovery.cell_central G hm hN r x) hl hr
    weights lo m d
      (outputs G hN i (PaidCentralDiscovery.index_mem G hm hN r) c d (test x) q t) j =
      gamma (physicalQ e.lengths)
        (PaidGatedContinuation.observations G hN i (PaidCentralDiscovery.index_mem G hm hN r)
          c d (test x) q t) j := by
  dsimp only
  have he := lengths_reached G hm hN r x hl hr
  have hp : ∀ k, 0 < lengths lo m (PaidPrimaryHistory.descriptor (S x) (h x)
      (PaidCentralDiscovery.index G hm hN r x)) k := by
    rw [he]
    exact ReciprocalWeightBudget.Erasure.lengths_pos _
  rw [weights_eq _ _ _ _ hp, he,
    observations_reached G hm hN r test hexact hmono hleaf q hq x hl hr t]

end MonoidProduct.DyadicNode.PaidSharedWeights
