import MonoidProduct.Tropical.PaidRetainedHosts
import MonoidProduct.Tropical.PaidCentralDiscovery
import MonoidProduct.Tropical.PaidRootCases

set_option linter.style.header false

/-! # Promised physical states for paid neighbor recursion

States retain only two physical endpoints. Validity asserts that these are
ordered cuts of the original partition, including equal cuts for empty states.
Hidden ordinals are chosen only in semantic proofs and host accounting; they
are not extra locator queries or an off-promise geometry (`lem:ut-hidden-or`).
-/
namespace MonoidProduct.DyadicNode.PaidStatePromises
open PaidBlockLocator Tropical.NeighborLocalAlgorithm Tropical.NeighborAuxiliaryLedger
variable {L : ℕ} {X : Type} (S : X → DyadicNode L → Prop)
  (h : ∀ x, 0 < hullCount (S x))
  (hleaf : ∀ x u, u.height = 0 → ¬ S x u)

/-- A physical state is valid exactly when its endpoints are ordered original
canonical cuts. Equal indices are allowed and describe empty child states. -/
def Valid (u : State) (x : X) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b ≤ hullCount (S x) ∧
    (physicalIntegralCuts (h x) (hleaf x)).cut a = u.1 ∧
    (physicalIntegralCuts (h x) (hleaf x)).cut b = u.2

/-- The full original lattice is valid without any supplied hidden endpoints. -/
theorem root_valid (x : X) : Valid S h hleaf (0, 2 ^ L) x := by
  refine ⟨0, hullCount (S x), Nat.zero_le _, le_rfl, ?_, ?_⟩
  · exact naturalLogicalCut_zero (S x) (h x)
  · exact naturalLogicalCut_last (S x) (h x)

/-- Every original cut also names a valid empty physical state. -/
theorem empty_valid (x : X) (a : ℕ) (ha : a ≤ hullCount (S x)) :
    Valid S h hleaf ((physicalIntegralCuts (h x) (hleaf x)).cut a,
      (physicalIntegralCuts (h x) (hleaf x)).cut a) x :=
  ⟨a, a, le_rfl, ha, rfl, rfl⟩

/-- Valid endpoints are ordered in physical coordinates. -/
theorem ordered {u : State} {x : X} (hx : Valid S h hleaf u x) : u.1 ≤ u.2 := by
  obtain ⟨a, b, hab, hb, haeq, hbeq⟩ := hx
  have := (physicalIntegralCuts (h x) (hleaf x)).mono hab (by have := h x; omega)
  omega

/-- Proof-side choice of original indices on the promised domain only. This
choice never contributes a query or a physical child selector. -/
noncomputable def interval (u : State) (x : {x // Valid S h hleaf u x}) : ℕ × ℕ :=
  ⟨x.property.choose, x.property.choose_spec.choose⟩

/-- The chosen semantic indices describe the retained physical endpoints. -/
theorem interval_spec (u : State) (x : {x // Valid S h hleaf u x}) :
    (interval S h hleaf u x).1 ≤ (interval S h hleaf u x).2 ∧
    (interval S h hleaf u x).2 ≤ hullCount (S x.val) ∧
    (physicalIntegralCuts (h x.val) (hleaf x.val)).cut (interval S h hleaf u x).1 = u.1 ∧
    (physicalIntegralCuts (h x.val) (hleaf x.val)).cut (interval S h hleaf u x).2 = u.2 :=
  x.property.choose_spec.choose_spec

/-- Positive public length gives a genuine retained original host on precisely
the valid-input subtype. Invalid original inputs receive no manufactured host. -/
noncomputable def host (u : State) (hu : 0 < rank u) :
    PaidAuxiliaryCalls.RetainedHost (fun x : {x // Valid S h hleaf u x} => S x.val)
      (fun x => h x.val) u.1 (rank u) where
  cuts x := physicalIntegralCuts (h x.val) (hleaf x.val)
  host x := Host.ofInterval (physicalIntegralCuts (h x.val) (hleaf x.val))
    (a := (interval S h hleaf u x).1) (b := (interval S h hleaf u x).2) (by
      have hs := interval_spec S h hleaf u x
      apply (cut_lt (physicalIntegralCuts (h x.val) (hleaf x.val))
        (by have := h x.val; omega) (by have := h x.val; omega)).mp
      rw [hs.2.2.1, hs.2.2.2]
      unfold rank at hu
      omega) (by have := (interval_spec S h hleaf u x).2.1; have := h x.val; omega)
  left_eq x := (interval_spec S h hleaf u x).2.2.1
  length_eq x := by
    change (physicalIntegralCuts (h x.val) (hleaf x.val)).cut (interval S h hleaf u x).2 -
      (physicalIntegralCuts (h x.val) (hleaf x.val)).cut (interval S h hleaf u x).1 = rank u
    rw [(interval_spec S h hleaf u x).2.2.1, (interval_spec S h hleaf u x).2.2.2]
    rfl

/-- A contained original pivot block preserves validity of both endpoint-defined
children, including either empty child, and strictly decreases physical rank. -/
theorem children_valid_of_labels {u : State} {x : X}
    (hx : Valid S h hleaf u x) (i : ℕ) (hi : i < hullCount (S x))
    (a b : Boundary L)
    (ha : a = physicalBoundary (S x) (h x) i)
    (hb : b = physicalBoundary (S x) (h x) (i + 1))
    (hl : u.1 ≤ a.coordinate / 2) (hr : b.coordinate / 2 ≤ u.2) :
    Valid S h hleaf (children u (a.coordinate / 2, b.coordinate / 2)).1 x ∧
    Valid S h hleaf (children u (a.coordinate / 2, b.coordinate / 2)).2 x ∧
    rank (children u (a.coordinate / 2, b.coordinate / 2)).1 < rank u ∧
    rank (children u (a.coordinate / 2, b.coordinate / 2)).2 < rank u := by
  obtain ⟨j, k, hjk, hk, hj, hke⟩ := hx
  let C := physicalIntegralCuts (h x) (hleaf x)
  have hea : C.cut i = a.coordinate / 2 := by
    rw [ha]; exact PaidRetainedHosts.cut_eq_boundary (h x) C (by omega)
  have heb : C.cut (i + 1) = b.coordinate / 2 := by
    rw [hb]; exact PaidRetainedHosts.cut_eq_boundary (h x) C (by omega)
  have hji : j ≤ i := (cut_le C (by have := h x; omega) (by have := h x; omega)).mp (by
    change C.cut j = u.1 at hj
    omega)
  have hik : i + 1 ≤ k := (cut_le C (by have := h x; omega)
    (by have := h x; omega)).mp (by
      change C.cut k = u.2 at hke
      omega)
  have hstrict : a.coordinate / 2 < b.coordinate / 2 := by
    rw [← hea, ← heb]
    exact (cut_lt C (by have := h x; omega) (by have := h x; omega)).mpr (by omega)
  exact ⟨⟨j, i, hji, by omega, hj, hea⟩,
    ⟨i + 1, k, hik, hk, heb, hke⟩, children_smaller u _ hl hstrict hr⟩

/-- Central selection supplies all containment hypotheses for the genuine paid
pivot labels. The state closure does not assume hidden child ordinals. -/
theorem central_children_valid {N : ℕ} (u : State) (hu : 16 < rank u)
    (hN : rank u ≤ N) (r : Tropical.PublicCellSeeds.Seed N)
    (x : {x // Valid S h hleaf u x}) (a b : Boundary L)
    (ha : a = physicalBoundary (S x.val) (h x.val)
      (PaidCentralDiscovery.index (host S h hleaf u (by omega)) hu hN r x))
    (hb : b = physicalBoundary (S x.val) (h x.val)
      (PaidCentralDiscovery.index (host S h hleaf u (by omega)) hu hN r x + 1)) :
    Valid S h hleaf (children u (a.coordinate / 2, b.coordinate / 2)).1 x.val ∧
    Valid S h hleaf (children u (a.coordinate / 2, b.coordinate / 2)).2 x.val ∧
    rank (children u (a.coordinate / 2, b.coordinate / 2)).1 < rank u ∧
    rank (children u (a.coordinate / 2, b.coordinate / 2)).2 < rank u := by
  let G := host S h hleaf u (by omega)
  let i := PaidCentralDiscovery.index G hu hN r
  have hin := PaidCentralDiscovery.index_mem G hu hN r x
  change (G.host x).left ≤ i x ∧ i x < (G.host x).right at hin
  have hi : i x < hullCount (S x.val) := PaidCentralDiscovery.index_lt G hu hN r x
  have hao : u.1 ≤ a.coordinate / 2 := by
    have he := PaidRetainedHosts.cut_eq_boundary (h x.val) (G.cuts x)
      (show i x ≤ hullCount (S x.val) by
        omega)
    rw [← ha] at he
    have hm := (G.cuts x).mono hin.1 (by
      have := h x.val; omega)
    rw [G.left_eq x, he] at hm
    exact hm
  have hbo : b.coordinate / 2 ≤ u.2 := by
    have he := PaidRetainedHosts.cut_eq_boundary (h x.val) (G.cuts x)
      (show i x + 1 ≤ hullCount (S x.val) by
        omega)
    rw [← hb] at he
    have hm := (G.cuts x).mono (show i x + 1 ≤ (G.host x).right by omega) (G.host x).bounded
    rw [he, PaidRetainedHosts.RetainedHost.right_eq G x] at hm
    have ho := ordered S h hleaf x.property
    change b.coordinate / 2 ≤ u.1 + (u.2 - u.1) at hm
    omega
  exact children_valid_of_labels S h hleaf x.property (i x)
    (PaidCentralDiscovery.index_lt G hu hN r x) a b ha hb hao hbo

/-- Literal paid central-pivot output certifies validity of both selected
children and strict rank descent. The globally last hull is a separate retained
root promise, never recomputed from a child interval. -/
theorem paid_children_valid {N : ℕ} (u : State) (hu : 16 < rank u)
    (hN : rank u ≤ N) (r : Tropical.PublicCellSeeds.Seed N)
    (test : X → DyadicNode L → Bool)
    (hexact : ∀ x v, test x v = true ↔ S x v)
    (hmono : ∀ x, Hereditary (S x))
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (a b : Boundary L)
    (z : PaidNeighborCalls.PivotFiber
      (fun x : {x // Valid S h hleaf u x} => test x.val)
      (PaidCentralDiscovery.pivot (lo := u.1) hu hN r) q a b) :
    Valid S h hleaf (children u (a.coordinate / 2, b.coordinate / 2)).1 z.val.val ∧
    Valid S h hleaf (children u (a.coordinate / 2, b.coordinate / 2)).2 z.val.val ∧
    rank (children u (a.coordinate / 2, b.coordinate / 2)).1 < rank u ∧
    rank (children u (a.coordinate / 2, b.coordinate / 2)).2 < rank u := by
  let G := host S h hleaf u (by omega)
  have he := PaidRetainedHosts.fiber_labels
    (fun x : {x // Valid S h hleaf u x} => S x.val)
    (fun x => test x.val) (fun x => hexact x.val) (fun x => hmono x.val)
    (fun x => hleaf x.val) q (fun x => hq x.val) (fun x => h x.val)
    (PaidCentralDiscovery.pivot (lo := u.1) hu hN r)
    (PaidCentralDiscovery.index G hu hN r) (PaidCentralDiscovery.index_lt G hu hN r)
    (PaidCentralDiscovery.contains G hu hN r) a b z
  exact central_children_valid S h hleaf u hu hN r z.val a b he.1 he.2

/-- Restricting a true globally last root label to any promised state keeps the
same global assertion. Local validity cannot substitute for this root promise. -/
theorem last_on_valid (u : State) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (x : {x // Valid S h hleaf u x}) :
    WindowHullSearch.Last (S x.val) 0 (2 ^ L) q := hq x.val

end MonoidProduct.DyadicNode.PaidStatePromises
