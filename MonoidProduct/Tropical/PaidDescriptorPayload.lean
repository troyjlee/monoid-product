import MonoidProduct.Tropical.PaidPrimaryHistory
import MonoidProduct.Tropical.PaidBlockTables

set_option linter.style.header false

/-! # Paid descriptor decoding and original block tables
The containing-block locator is composed with actual validated canonical
records on its literal boundary-label fibers. The root last hull remains
explicit prior context, and the final sentinel is reserved for its own branch.
-/
namespace MonoidProduct.DyadicNode.PaidDescriptorPayload
open PaidBlockLocator PaidPrimaryHistory PaidBlockValidation PaidValidationMass
open Tropical Tropical.LocalQuery Tropical.ExactHistory
variable {L : ℕ}

/-- Decode only public unknown-block labels. A right left-boundary or either
sentinel on the right is rejected without looking at the input word. -/
def labels : Boundary L × Boundary L → Option (Option (DyadicNode L) × DyadicNode L)
  | (.left, .hull u) => some (none, u)
  | (.hull p, .hull u) => some (some p, u)
  | _ => none

/-- The two true physical boundary labels recover the actual predecessor and
current hull on every nonfinal block; no ordinal is used by the decoder. -/
theorem labels_descriptor (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S - 1) :
    labels (descriptor S h i) = some (predecessor S h i, physicalHull S h i) := by
  cases i with
  | zero => simp [descriptor, physicalBoundary, hi, labels, predecessor]
  | succ i =>
    have hp : i < hullCount S - 1 := by omega
    simp [descriptor, physicalBoundary, hi, hp, labels, predecessor]

/-- A length-tagged original path table accompanies the complete rich validator
transcript, allowing one total output type for every public descriptor. -/
abbrev Output (L : ℕ) := Option (Σ n : ℕ, PaidRichValidation.Output L ×
  CappedProduct.RetainedTable 2 n)

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- Execute the rich block payload only after decoding labels and checking
public geometry. Every malformed descriptor returns rejection before calls. -/
noncomputable def output (letter : σ → TMat 4) (τ : ℝ)
    (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) : Output L := by
  classical
  exact match labels d with
  | none => none
  | some (p, u) => if hg : Geometry p u then
      some ⟨u.hi - cut p, PaidBlockTables.richWithTable letter τ p u hg x⟩
    else none

/-- Malformed public labels are rejected without examining the word. -/
theorem output_bad_labels (letter : σ → TMat 4) (τ : ℝ)
    (d : Boundary L × Boundary L) (hd : labels d = none)
    (x : Fin (2 ^ L) → σ) : output letter τ d x = none := by
  simp [output, hd]

/-- Malformed public geometry is rejected before the paid payload branch. -/
theorem output_bad_geometry (letter : σ → TMat 4) (τ : ℝ)
    (d : Boundary L × Boundary L) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (hd : labels d = some (p, u)) (hg : ¬ Geometry p u)
    (x : Fin (2 ^ L) → σ) : output letter τ d x = none := by
  simp [output, hd, hg]

/-- The exact queried validation support after public decoding. Rejected
labels and geometry have empty support. -/
noncomputable def support (d : Boundary L × Boundary L) : Set (Fin (2 ^ L)) := by
  classical
  exact match labels d with
  | none => ∅
  | some (p, u) => if Geometry p u then PaidBlockValidation.support p u else ∅

open Classical in
/-- On a literal descriptor fiber, the actual decoded rich table pays only
its own logical mass. There is no assumed local profile or free block label. -/
theorem supported_fiber {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (d : Boundary L × Boundary L)
    (hd : ∀ x, descriptor (Saturated letter (read x) τ) (h x) (i x) = d) :
    HasSupportedProfile read (fun x => output letter τ d (read x))
      (fun _ => support d)
      (fun x => 272 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  by_cases hn : Nonempty X
  · obtain ⟨x₀⟩ := hn
    have he := labels_descriptor (Saturated letter (read x₀) τ) (h x₀) (hi x₀)
    rw [hd x₀] at he
    let p := predecessor (Saturated letter (read x₀) τ) (h x₀) (i x₀)
    let u := physicalHull (Saturated letter (read x₀) τ) (h x₀) (i x₀)
    have hlabels : labels d = some (p, u) := he
    have hp (x : X) : predecessor (Saturated letter (read x) τ) (h x) (i x) = p := by
      have hx := labels_descriptor (Saturated letter (read x) τ) (h x) (hi x)
      rw [hd x, hlabels] at hx
      exact (congrArg Prod.fst (Option.some.inj hx)).symm
    have hu (x : X) : physicalHull (Saturated letter (read x) τ) (h x) (i x) = u := by
      have hx := labels_descriptor (Saturated letter (read x) τ) (h x) (hi x)
      rw [hd x, hlabels] at hx
      exact (congrArg Prod.snd (Option.some.inj hx)).symm
    have hg : Geometry p u :=
      (intrinsic_valid hL τ (read x₀) (h x₀) (by have := hi x₀; omega)).1
    have hf := PaidBlockTables.supported_intrinsic_richWithTable hL read τ p u hg h i hi hp hu
    simpa only [output, hlabels, support, dite_true, ite_true, hg] using
      (hf.ofKer (g := fun x => (some (Sigma.mk (u.hi - cut p)
        (PaidBlockTables.richWithTable letter τ p u hg (read x))) : Output L))
        (fun x y => by simp))
  · have : IsEmpty X := ⟨fun x => hn ⟨x⟩⟩
    exact (HasSupportedProfile.const read _ (fun x => isEmptyElim x) (fun _ => support d)).mono
      (fun x => isEmptyElim x) (fun x => isEmptyElim x)

/-- A genuine nonfinal descriptor executes exactly the rich validator and
complete original table for its actual predecessor/current hull pair. -/
theorem output_descriptor {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    {i : ℕ} (hi : i < hullCount (Saturated letter x τ) - 1) :
    let p := predecessor (Saturated letter x τ) h i
    let u := physicalHull (Saturated letter x τ) h i
    let hg := (intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))).1
    output letter τ (descriptor (Saturated letter x τ) h i) x =
      some ⟨u.hi - cut p, PaidBlockTables.richWithTable letter τ p u hg x⟩ := by
  dsimp only
  simp only [output, labels_descriptor _ h hi,
    dite_eq_left (intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))).1]

open Classical in
/-- The actual containing-block doubling call and its decoded canonical table
compose at `14608 C₃ sqrt(D)`, with exactly the union of executed locator and
validation supports. Only the previously paid root context is fixed. -/
theorem supported_locator_payload {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ) - 1)
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    HasSupportedProfile read (fun x => (d x, output letter τ (d x) (read x)))
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo) ∪ support (d x))
      (fun x => 14608 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  dsimp only
  have hib (x : X) : i x < hullCount (Saturated letter (read x) τ) := by
    have := hi x
    omega
  have hex (x : X) := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x)))
    (saturationBit_product_eq_true letter (read x) τ)
    (saturated_hereditary hL (read x) τ) (not_saturated_leaf hL (read x) τ)
    (hq x) (h x) (hib x) (hp x)
  have hf := (widthFour_doubling_supported_mass hL read τ q hq h c i hib hp).ofKer
    (g := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x))
    (fun x y => by rw [hex x, hex y]; simp [descriptor])
  have hc := hf.descriptorCompose (g := fun x =>
    output letter τ (descriptor (Saturated letter (read x) τ) (h x) (i x)) (read x))
    (t := fun x => support (descriptor (Saturated letter (read x) τ) (h x) (i x)))
    (d := fun x => 272 * WidthThree.fullDualConstant *
      Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) (by
      intro a
      have ht := supported_fiber hL
        (fun x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a} => read x.val)
        τ (fun x => h x.val) (fun x => i x.val) (fun x => hi x.val) a
        (fun x => x.property)
      have ha (x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a}) := x.property
      simp only [ha]
      exact ht)
  convert hc using 1 <;> (try rfl)
  funext x
  ring

end MonoidProduct.DyadicNode.PaidDescriptorPayload
