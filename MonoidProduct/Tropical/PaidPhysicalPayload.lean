import MonoidProduct.Tropical.PaidCanonicalPayload
import MonoidProduct.Tropical.PaidBlockSentinels
import MonoidProduct.Tropical.PaidRightContextPayload

set_option linter.style.header false

/-!
# Paid represented-block payloads from retained physical boundaries

The gap before a genuine unknown hull and that hull's child records are paid
on the represented original block. The output map depends on public
retained source labels, never on the hidden ordinal used in its proof.
-/
namespace MonoidProduct.DyadicNode.PaidPhysicalPayload
open PaidBlockLocator MidpointHullSearch Tropical.LocalQuery
variable {L : ℕ}

/-- Original source cut encoded by a retained physical boundary label. -/
def source : Boundary L → ℕ
  | .left => 0
  | .hull u => u.hi
  | .right => 2 ^ L

/-- Decoding a genuine boundary recovers its actual original source cut. -/
theorem source_physicalBoundary (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i ≤ hullCount S) :
    (source (physicalBoundary S h i) : ℝ) = (physicalFamily S h).physicalCut i := by
  cases i with
  | zero => simp [source, physicalBoundary]
  | succ i =>
    by_cases hn : i < hullCount S - 1
    · simp only [physicalBoundary, ite_eq_left hn, source,
        (physicalFamily S h).physicalCut_succ hn]
      rfl
    · have he : i = hullCount S - 1 := by omega
      subst i
      simp only [physicalBoundary, ite_eq_right (lt_irrefl _), source,
        (physicalFamily S h).physicalCut_last, physicalFamily_N]

/-- A true retained predecessor source is before the next whole original hull. -/
theorem source_le_hull (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S) :
    source (physicalBoundary S h i) ≤ (physicalHull S h i).lo := by
  have hc := (physicalFamily S h).physicalCut_le_left (show i ≤ hullCount S - 1 by omega)
  rw [← source_physicalBoundary S h (by omega)] at hc
  change (source (physicalBoundary S h i) : ℝ) ≤ ((physicalHull S h i).lo : ℝ) at hc
  exact_mod_cast hc

/-- The gap following a true source and preceding its own hull contains no
original minimal hull, including the first-block sentinel case. -/
theorem source_gap_hullFree (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S) :
    ¬ ∃ u, Minimal S u ∧ u.positions ⊆
      window L (source (physicalBoundary S h i)) (physicalHull S h i).lo := by
  cases i with
  | zero => exact physicalHull_prefix_hull_free S h
  | succ i =>
    have hn : i < hullCount S - 1 := by omega
    simpa only [physicalBoundary, ite_eq_left hn, source] using
      physicalHull_gap_hull_free S h hi

/-- The gap of an unknown original block costs at most twice its logical mass. -/
theorem source_gap_length_le (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S - 1) :
    (((physicalHull S h i).lo - source (physicalBoundary S h i) : ℕ) : ℝ) ≤
      2 * (physicalFamily S h).mass i := by
  have hb := (physicalFamily S h).payload_length_le_two_mass hi.le
  rw [(physicalFamily S h).physicalCut_succ hi,
    ← source_physicalBoundary S h (by omega)] at hb
  rw [Nat.cast_sub (source_le_hull S h (by omega))]
  have hh : ((physicalHull S h i).lo : ℝ) ≤ (physicalHull S h i).hi := by
    exact_mod_cast (physicalHull S h i).lo_lt_hi.le
  change ((physicalHull S h i).hi : ℝ) - _ ≤ _ at hb
  linarith

/-- A square-root charge on length at most twice the mass is at most twice
its mass-root charge. The loose constant avoids hidden rounding assumptions. -/
theorem sqrt_le_two_sqrt {a D : ℝ} (hD : 0 ≤ D) (ha : a ≤ 2 * D) :
    Real.sqrt a ≤ 2 * Real.sqrt D := by
  have h := Real.sqrt_le_sqrt (ha.trans (show 2 * D ≤ 4 * D by linarith))
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  norm_num at h
  exact h

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- Retain the entire ordered gap transcript, canonical hull-child records,
and their capped matrix multiplication. -/
noncomputable def payload (letter : σ → TMat 4) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (hu : 0 < u.height) (x : Fin (2 ^ L) → σ) :=
  let g := PaidCanonical.gap letter τ a u.lo x
  let h := PaidCanonical.hull letter τ u hu x
  ((g, h), joinTiles τ g.2 h.2)

open Classical in
/-- A represented gap-plus-hull payload has original-interval support and
clean cost `16 C3 sqrt(gap length) + 4 C3 sqrt(hull length)`.
The final matrix is a readout of the retained canonical shorter records. -/
theorem supported_payload {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (hu : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => payload letter τ a u hu (read x))
      (window L a u.hi : Set (Fin (2 ^ L)))
      (16 * Tropical.WidthThree.fullDualConstant * Real.sqrt ((u.lo - a : ℕ) : ℝ) +
        4 * Tropical.WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  have hg := (PaidCanonical.supported_gap hL read τ a u.lo
    (u.lo_lt_hi.le.trans u.hi_le_length)).support_mono
    (show (window L a u.lo : Set (Fin (2 ^ L))) ⊆ window L a u.hi from by
      intro i hi
      rw [Finset.mem_coe, mem_window] at hi ⊢
      exact ⟨hi.1, hi.2.trans u.lo_lt_hi⟩)
  have hh := (PaidCanonical.supported_hull hL read τ u hu).support_mono
    (show (u.positions : Set (Fin (2 ^ L))) ⊆ window L a u.hi from by
      intro i hi
      rw [Finset.mem_coe, mem_positions_iff] at hi
      exact mem_window.mpr ⟨ha.trans hi.1, hi.2⟩)
  have hp := hg.pair hh
  exact @HasSupportedDual.ofKer _ σ X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => payload letter τ a u hu (read x)) _ _ hp (by
      intro x y
      constructor
      · intro h
        apply Prod.ext h
        exact congrArg (fun p => joinTiles τ p.1.2 p.2.2) h
      · exact fun h => congrArg Prod.fst h)

/-- Actual hull-free gap and minimality identify the exact represented
original interval matrix, including positive paths crossing the gap/hull split. -/
theorem payload_exact {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (a : ℕ) (u : DyadicNode L) (hu : 0 < u.height)
    (ha : a ≤ u.lo) (x : Fin (2 ^ L) → σ)
    (hgap : ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L a u.lo)
    (hull : MinimalSaturated letter x τ u) :
    (payload letter τ a u hu x).2 =
      some (Tropical.CappedProduct.cap τ
        (intervalProduct letter x a u.hi (ha.trans u.lo_lt_hi.le) u.hi_le_length)) := by
  simp only [payload]
  rw [PaidCanonical.gap_exact hL τ a u.lo ha
    (u.lo_lt_hi.le.trans u.hi_le_length) x hgap, PaidCanonical.hull_exact hL τ u hu x hull]
  change some (Tropical.CappedProduct.cap τ
    (tmul (Tropical.CappedProduct.cap τ _) (Tropical.CappedProduct.cap τ _))) = _
  have hM : IsUtri (intervalProduct letter x a u.lo ha
      (u.lo_lt_hi.le.trans u.hi_le_length)) :=
    isUtri_linProd (fun s => (hL s).toIsUtri) _ _
  have hN : IsUtri (u.product letter x) :=
    isUtri_nodeProd (fun s => (hL s).toIsUtri) _ _ x
  rw [← Tropical.CappedProduct.cap_tmul τ hM hN]
  rw [intervalProduct_split letter x a u.lo u.hi ha u.lo_lt_hi.le u.hi_le_length,
    PaidRightContext.node_interval letter x u]

open Classical in
/-- Genuine retained unknown-block labels give a canonical represented payload
at inputwise clean cost `40 C3 sqrt(D)`. Original ordinal indices are used only
to prove the mass bounds and never enter the payload definition. -/
theorem supported_intrinsic_payload {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (a : ℕ) (u : DyadicNode L) (hu : 0 < u.height) (ha : a ≤ u.lo)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hs : ∀ x, source (physicalBoundary (Saturated letter (read x) τ) (h x) (i x)) = a)
    (hull : ∀ x, physicalHull (Saturated letter (read x) τ) (h x) (i x) = u) :
    Tropical.ExactHistory.HasSupportedProfile read
      (fun x => payload letter τ a u hu (read x))
      (fun _ => (window L a u.hi : Set (Fin (2 ^ L))))
      (fun x => 40 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  have H := (supported_payload hL read τ a u hu ha).supportedProfile
  apply H.mono ?_ (fun _ => Set.Subset.refl _)
  intro x
  let S := Saturated letter (read x) τ
  let F := physicalFamily S (h x)
  have hD : 0 ≤ F.mass (i x) := (F.mass_pos (hi x).le).le
  have hg := source_gap_length_le S (h x) (hi x)
  rw [hs x, hull x] at hg
  have hh := F.own_hull_length_le_two_mass (hi x).le
  rw [physicalFamily_hullLength, hull x] at hh
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
  have hgs := sqrt_le_two_sqrt hD hg
  have hhs := sqrt_le_two_sqrt hD hh
  have hc := Tropical.WidthThree.fullDualConstant_nonneg
  have hgs' := mul_le_mul_of_nonneg_left hgs (show 0 ≤
    16 * Tropical.WidthThree.fullDualConstant by positivity)
  have hhs' := mul_le_mul_of_nonneg_left hhs (show 0 ≤
    4 * Tropical.WidthThree.fullDualConstant by positivity)
  change 16 * Tropical.WidthThree.fullDualConstant * Real.sqrt ((u.lo - a : ℕ) : ℝ) +
    4 * Tropical.WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height) ≤ _
  dsimp [F] at hgs' hhs'
  nlinarith

/-- For an actual intrinsic block the predecessor gap and minimal-hull
premises are discharged by the unchanged original family. -/
theorem intrinsic_payload_exact {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) {i : ℕ}
    (hi : i < hullCount (Saturated letter x τ))
    (hu : 0 < (physicalHull (Saturated letter x τ) h i).height) :
    (payload letter τ (source (physicalBoundary (Saturated letter x τ) h i))
      (physicalHull (Saturated letter x τ) h i) hu x).2 =
      some (Tropical.CappedProduct.cap τ (intervalProduct letter x
        (source (physicalBoundary (Saturated letter x τ) h i))
        (physicalHull (Saturated letter x τ) h i).hi
        ((source_le_hull _ h hi).trans (physicalHull _ h i).lo_lt_hi.le)
        (physicalHull _ h i).hi_le_length)) :=
  payload_exact hL τ _ _ hu (source_le_hull _ h hi) x
    (source_gap_hullFree _ h hi) (physicalHull_minimal _ h i)

end MonoidProduct.DyadicNode.PaidPhysicalPayload
