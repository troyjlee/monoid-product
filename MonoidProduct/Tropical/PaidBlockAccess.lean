import MonoidProduct.Tropical.PaidRightContextPayload
import MonoidProduct.Tropical.PaidBlockDoublingSupport

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Paid discovery followed by adaptive containing-block access on literal label fibers. -/
namespace MonoidProduct.DyadicNode.PaidBlockAccess
open QuantumQueryComplexity Tropical.ExactHistory Tropical.LocalQuery
open PaidBlockLocator WindowHullSearch
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ}

/-- Boundary access uses the paid last hull as its cut. With no hull it returns
absent boundaries and does not execute the adaptive locator. -/
noncomputable def boundaries (letter : S → TMat (k + 4)) (τ : ℝ) (c : ℕ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) :=
  match q with
  | none => (none, none)
  | some u => (NodeProgram.run (fun v => saturationBit τ (v.product letter x))
      (doubling L c u.lo)).1

/-- Literal paid context together with the adaptive original boundary labels. -/
noncomputable def access (letter : S → TMat (k + 4)) (τ : ℝ) (c : ℕ)
    (x : Fin (2 ^ L) → S) :=
  (PaidRightContext.discover letter τ x,
    boundaries letter τ c (PaidRightContext.discover letter τ x) x)

/-- Actual physical block mass, extended by zero when no saturated hull exists.
The index is a proof-side accounting parameter, not an input to the locator. -/
noncomputable def blockMass (letter : S → TMat (k + 4)) (τ : ℝ)
    (i : ℕ) (x : Fin (2 ^ L) → S) : ℝ :=
  if h : 0 < hullCount (Saturated letter x τ) then
    (physicalFamily (Saturated letter x τ) h).mass i else 0

/-- Discovery really precedes adaptive access: its `32 K₄ sqrt(N)` charge is
added once to `14336 C₃ sqrt(D(x))`. The last hull need not be fixed on the
input space; it becomes fixed only on its literal discovery fiber. Inputs
without hulls are allowed and have zero continuation mass. -/
theorem supported_access {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, 0 < hullCount (Saturated letter (read x) τ) →
      i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x (h : 0 < hullCount (Saturated letter (read x) τ)),
      (c + 1 : ℝ) ∈ (physicalFamily (Saturated letter (read x) τ) h).logicalBlock (i x)) :
    HasSupportedProfile read (fun x => access letter τ c (read x)) (fun _ => Set.univ)
      (fun x => 32 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ) +
        14336 * Tropical.WidthThree.fullDualConstant *
          Real.sqrt (blockMass letter τ (i x) (read x))) := by
  classical
  have hf := (PaidRightContext.supported_discover hL read τ).descriptorCompose
    (g := fun x => boundaries letter τ c (PaidRightContext.discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun x => 14336 * Tropical.WidthThree.fullDualConstant *
      Real.sqrt (blockMass letter τ (i x) (read x))) ?_
  · exact hf.mono (fun _ => le_rfl) (fun _ => Set.subset_univ _)
  intro q
  let f := fun x => PaidRightContext.discover letter τ (read x)
  cases q with
  | none =>
    apply (HasSupportedProfile.const (fiberRead read f none) _
      (fun x y => by
        have hx : PaidRightContext.discover letter τ (read x.val) = none := x.property
        have hy : PaidRightContext.discover letter τ (read y.val) = none := y.property
        simp only [hx, hy, boundaries]) (fun _ => Set.univ)).mono
    · intro x
      have hn : ¬ 0 < hullCount (Saturated letter (read x.val) τ) := by
        intro h
        have hs := (PaidRightContext.discover_none_iff hL τ (read x.val)).mp x.property
        have : ∃ u, Minimal (Saturated letter (read x.val) τ) u := by
          exact ⟨physicalHull _ h 0, physicalHull_minimal _ h 0⟩
        obtain ⟨u, hu⟩ := this
        exact hs (saturated_hereditary hL (read x.val) τ (below_root u) hu.1)
      simp [blockMass, hn]
    · intro x; exact Set.Subset.refl _
  | some q =>
    have hq (x : Fiber f (some q)) : Last (Saturated letter (read x.val) τ) 0 (2 ^ L) q :=
      PaidRightContext.discover_sound hL τ (read x.val) x.property
    have h (x : Fiber f (some q)) : 0 < hullCount (Saturated letter (read x.val) τ) :=
      hullCount_pos_of_marked (hq x).1.1
    have hd := widthFour_doubling_supported_mass hL (fiberRead read f (some q)) τ q hq h
      c (fun x => i x.val) (fun x => hi x.val (h x)) (fun x => hp x.val (h x))
    have he := hd.ofKer (g := fun x : Fiber f (some q) =>
      boundaries letter τ c (PaidRightContext.discover letter τ (read x.val)) (read x.val))
      (fun x y => by
        have hx : PaidRightContext.discover letter τ (read x.val) = some q := x.property
        have hy : PaidRightContext.discover letter τ (read y.val) = some q := y.property
        simp only [hx, hy, boundaries, fiberRead])
    exact he.mono (fun x => by simp only [blockMass, dite_eq_left (h x)]; exact le_rfl)
      (fun _ => Set.subset_univ _)

/-- The complete access record retains both original boundary labels, the last
hull label, and the capped hull-plus-tail matrix, paid without free boundary
advice. The matrix is not yet a canonical path witness. -/
noncomputable def context (letter : S → TMat (k + 4)) (τ : ℝ) (c : ℕ)
    (x : Fin (2 ^ L) → S) :=
  (access letter τ c x,
    PaidRightContext.payload letter τ (PaidRightContext.discover letter τ x) x)

/-- Adding the exact right-context matrix costs another `40 K₄ sqrt(N)`.
Both labels and matrix remain in the output, giving total root cost
`72 K₄ sqrt(N)` plus the inputwise containing-block locator charge. -/
theorem supported_context {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, 0 < hullCount (Saturated letter (read x) τ) →
      i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x (h : 0 < hullCount (Saturated letter (read x) τ)),
      (c + 1 : ℝ) ∈ (physicalFamily (Saturated letter (read x) τ) h).logicalBlock (i x)) :
    (by
      classical
      exact
        HasSupportedProfile read (fun x => context letter τ c (read x)) (fun _ => Set.univ)
          (fun x => 72 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ) +
            14336 * Tropical.WidthThree.fullDualConstant *
              Real.sqrt (blockMass letter τ (i x) (read x)))) := by
  classical
  let a := fun x => access letter τ c (read x)
  let A := Set.range a
  let : Fintype A := Fintype.ofFinite A
  let : DecidableEq A := Classical.typeDecidableEq A
  let f : X → A := fun x => ⟨a x, x, rfl⟩
  have hf := (supported_access hL read τ c i hi hp).ofKer
    (g := f) (fun x y => by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h)
  have hh := hf.descriptorCompose
    (g := fun x => PaidRightContext.payload letter τ
      (PaidRightContext.discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 40 * widthFourSaturationConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) ?_
  · have he := hh.ofKer (g := fun x => context letter τ c (read x))
      (fun x y => by
        constructor
        · intro h
          exact Prod.ext (congrArg (fun p => (p.1 : A).val) h) (by exact congrArg (fun p => p.2) h)
        · intro h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by exact congrArg (fun p => p.2) h))
    exact he.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)
  intro v
  have hv (z : Fiber f v) : PaidRightContext.discover letter τ (read z.val) = v.val.1 :=
    congrArg (fun w : A => w.val.1) z.property
  exact ((PaidRightContext.supported_payload hL
    (fiberRead read f v) τ v.val.1).supportedProfile).ofKer
    (fun z w => by simp only [hv z, hv w]; rfl)

/-- Successful discovery makes the returned boundaries exactly those of the
physical block containing the public pivot, including public sentinels. -/
theorem access_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (c i : ℕ) (x : Fin (2 ^ L) → S) {q : DyadicNode L}
    (hq : PaidRightContext.discover letter τ x = some q)
    (h : 0 < hullCount (Saturated letter x τ))
    (hi : i < hullCount (Saturated letter x τ))
    (hp : (c + 1 : ℝ) ∈ (physicalFamily (Saturated letter x τ) h).logicalBlock i) :
    access letter τ c x = (some q,
      (some (physicalBoundary (Saturated letter x τ) h i),
       some (physicalBoundary (Saturated letter x τ) h (i + 1)))) := by
  simp only [access, hq, boundaries]
  congr 1
  exact doubling_eq_physical_boundaries _ (saturationBit_product_eq_true letter x τ)
    (saturated_hereditary hL x τ) (not_saturated_leaf hL x τ)
    (PaidRightContext.discover_sound hL τ x hq) h hi hp

/-- The absent-hull access branch retains an exact negative root certificate. -/
theorem access_none {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (c : ℕ) (x : Fin (2 ^ L) → S)
    (hn : PaidRightContext.discover letter τ x = none) :
    access letter τ c x = (none, (none, none)) ∧
      (root L).product letter x 0 (Fin.last (k + 3)) ≤ (τ : Trop) := by
  exact ⟨by simp [access, hn, boundaries], PaidRightContext.root_negative hL τ x hn⟩

/-- The retained matrix is the exact capped original interval from the
actual last hull's left endpoint to the padded root's right endpoint. -/
theorem context_matrix_exact {letter : S → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (c : ℕ)
    (x : Fin (2 ^ L) → S) {q : DyadicNode L}
    (hq : PaidRightContext.discover letter τ x = some q) :
    (context letter τ c x).2 = some (Tropical.CappedProduct.cap τ
      (intervalProduct letter x q.lo (2 ^ L)
        (q.lo_lt_hi.le.trans q.hi_le_length) le_rfl)) :=
  PaidRightContext.payload_interval hL τ x hq

end MonoidProduct.DyadicNode.PaidBlockAccess
