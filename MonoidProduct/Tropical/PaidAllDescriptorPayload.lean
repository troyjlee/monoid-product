import MonoidProduct.Tropical.PaidDescriptorPayload
import MonoidProduct.Tropical.PaidFinalValidation

set_option linter.style.header false

/-! # All-block paid descriptor payloads
The right sentinel selects the actual final validator using retained root
context. All other valid descriptors select the paid unknown-block validator.
-/
namespace MonoidProduct.DyadicNode.PaidAllDescriptorPayload
open PaidBlockLocator PaidPrimaryHistory PaidBlockValidation PaidValidationMass
open Tropical Tropical.LocalQuery Tropical.ExactHistory
variable {L : ℕ}

/-- Decode a public predecessor, rejecting a right sentinel on the left. -/
def predecessorLabel : Boundary L → Option (Option (DyadicNode L))
  | .left => some none
  | .hull u => some (some u)
  | .right => none

/-- Every genuine left boundary decodes to its actual predecessor, including
both the first and final blocks. -/
theorem predecessorLabel_physical (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S) :
    predecessorLabel (physicalBoundary S h i) = some (predecessor S h i) := by
  cases i with
  | zero => rfl
  | succ i =>
    have hp : i < hullCount S - 1 := by omega
    simp [physicalBoundary, hp, predecessorLabel, predecessor]

/-- Complete final canonical data with its length-indexed original table. -/
abbrev FinalData (L n : ℕ) :=
  (PaidCanonical.Context.Record L ×
    Option ((PaidCanonical.Context.Record L × PaidCanonical.Context.Record L) × Option (TMat 4))) ×
    CappedProduct.RetainedTable 2 n

/-- The branch tag distinguishes unknown-block rich records from final-block
rich records. A final rejection remains the actual optional validator result. -/
abbrev Output (L : ℕ) := PaidDescriptorPayload.Output L ⊕ (Σ n : ℕ, Option (FinalData L n))

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- The right sentinel selects full final validation using retained root hull
`q`. Public invalid predecessor labels or geometry reject before input calls. -/
noncomputable def output (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) : Output L := by
  classical
  exact if d.2 = .right then
    match predecessorLabel d.1 with
    | none => .inl none
    | some p => if Geometry p q then
        .inr ⟨2 ^ L - cut p, PaidFinalValidation.validate letter τ p q x⟩
      else .inl none
  else .inl (PaidDescriptorPayload.output letter τ d x)

/-- Declared original support is selected only by public descriptor decoding.
Rejected geometry contributes no support. -/
noncomputable def support (q : DyadicNode L) (d : Boundary L × Boundary L) :
    Set (Fin (2 ^ L)) := by
  classical
  exact if d.2 = .right then
    match predecessorLabel d.1 with
    | none => ∅
    | some p => if Geometry p q then PaidFinalValidation.support p else ∅
  else PaidDescriptorPayload.support d

/-- Invalid right-sentinel predecessor labels reject before any input call. -/
theorem output_right_left (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (x : Fin (2 ^ L) → σ) : output letter τ q (.right, .right) x = .inl none := by
  simp [output, predecessorLabel]

/-- Final public geometry is checked before its actual validator is called. -/
theorem output_final_bad_geometry (letter : σ → TMat 4) (τ : ℝ)
    (q : DyadicNode L) (a : Boundary L) (p : Option (DyadicNode L))
    (ha : predecessorLabel a = some p) (hg : ¬ Geometry p q)
    (x : Fin (2 ^ L) → σ) : output letter τ q (a, .right) x = .inl none := by
  simp [output, ha, hg]

/-- A final descriptor returns exactly the actual final validator result,
retaining all canonical suffix records and its length-indexed path table. -/
theorem output_final (letter : σ → TMat 4) (τ : ℝ)
    (q : DyadicNode L) (a : Boundary L) (p : Option (DyadicNode L))
    (ha : predecessorLabel a = some p) (hg : Geometry p q)
    (x : Fin (2 ^ L) → σ) : output letter τ q (a, .right) x =
      .inr ⟨2 ^ L - cut p, PaidFinalValidation.validate letter τ p q x⟩ := by
  simp [output, ha, hg]

/-- With a single intrinsic hull the two physical descriptor labels are
both sentinels, so the same final branch handles the whole original word. -/
theorem descriptor_single (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (hs : hullCount S = 1) : descriptor S h 0 = (.left, .right) := by
  simp [descriptor, physicalBoundary, hs]

/-- A retained genuine last hull satisfies the full final validator contract.
Discovery exactness discharges acceptance rather than assuming it. -/
theorem final_valid_of_last {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    PaidFinalValidation.Valid letter τ
      (predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) q x := by
  have hd : PaidRightContext.discover letter τ x = some q :=
    (WindowHullSearch.lastViaCover_eq_some_iff _
      (saturationBit_product_eq_true letter x τ) (saturated_hereditary hL x τ)
      (not_saturated_leaf hL x τ) 0 (2 ^ L) q).mpr hq
  exact PaidFinalValidation.intrinsic_valid hL τ x h q hd

/-- The true final descriptor accepts and returns its actual complete suffix
records and table. The table is valid on the original suffix, with no assumed
acceptance or table-correctness premise. -/
theorem final_descriptor_correct {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let p := predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)
    let hv := final_valid_of_last hL τ x h q hq
    output letter τ q
      (descriptor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) x =
        .inr ⟨2 ^ L - cut p, some
          (PaidCanonical.Context.finalWithTable letter τ (cut p) q hv.1.1.1 hv.1.1.2 x)⟩ ∧
      (PaidCanonical.Context.finalTable letter τ (cut p) q hv.1.1.1 hv.1.1.2 x).Valid τ letter
        (intervalWord x (cut p) (2 ^ L - cut p)
          (by
            have hc : cut p ≤ 2 ^ L := hv.1.1.2.trans (q.lo_lt_hi.le.trans q.hi_le_length)
            omega)) := by
  dsimp only
  have hv := final_valid_of_last hL τ x h q hq
  constructor
  · have he : physicalBoundary (Saturated letter x τ) h
        (hullCount (Saturated letter x τ) - 1 + 1) = .right :=
      (physicalBoundary_eq_right_iff _ h (by omega)).mpr (by omega)
    change output letter τ q
      (physicalBoundary (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1),
        physicalBoundary (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1 + 1)) x = _
    rw [he, output_final letter τ q _ _
      (predecessorLabel_physical _ h (by omega)) hv.1.1,
      PaidFinalValidation.validate_eq hL τ _ q x hv]
  · exact PaidFinalValidation.table_valid hL τ _ q x hv

open Classical in
/-- Actual all-block payloads have an own-mass factor on every literal
boundary-descriptor fiber. No free local payload factor is assumed. -/
theorem supported_fiber {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (d : Boundary L × Boundary L)
    (hd : ∀ x, descriptor (Saturated letter (read x) τ) (h x) (i x) = d) :
    HasSupportedProfile read (fun x => output letter τ q d (read x))
      (fun _ => support q d)
      (fun x => 336 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  classical
  by_cases hr : d.2 = .right
  · by_cases hn : Nonempty X
    · obtain ⟨x₀⟩ := hn
      have hend (x : X) : i x = hullCount (Saturated letter (read x) τ) - 1 := by
        have he := congrArg Prod.snd (hd x)
        have hb : physicalBoundary (Saturated letter (read x) τ) (h x) (i x + 1) = .right :=
          he.trans hr
        have hh := (physicalBoundary_eq_right_iff _ (h x) (by have := hi x; omega)).mp hb
        omega
      let p := predecessor (Saturated letter (read x₀) τ) (h x₀) (i x₀)
      have hlabels : predecessorLabel d.1 = some p := by
        rw [← congrArg Prod.fst (hd x₀)]
        exact predecessorLabel_physical _ (h x₀) (hi x₀)
      have hp (x : X) : predecessor (Saturated letter (read x) τ) (h x)
          (hullCount (Saturated letter (read x) τ) - 1) = p := by
        have he := predecessorLabel_physical _ (h x) (hi x)
        rw [show physicalBoundary (Saturated letter (read x) τ) (h x) (i x) = d.1 from
          congrArg Prod.fst (hd x), hlabels, hend x] at he
        exact (Option.some.inj he).symm
      have hu (x : X) : physicalHull (Saturated letter (read x) τ) (h x)
          (hullCount (Saturated letter (read x) τ) - 1) = q :=
        (knownLast_eq_physical_last (h x) (hq x)).symm
      have hg : Geometry p q := by
        have hv := (intrinsic_valid hL τ (read x₀) (h x₀) (hi x₀)).1
        rw [hend x₀, hp x₀, hu x₀] at hv
        exact hv
      have hf := PaidFinalValidation.supported_intrinsic_validate hL read τ p q h hp hu
      have he := hf.ofKer (g := fun x => (Sum.inr
        (Sigma.mk (2 ^ L - cut p) (PaidFinalValidation.validate letter τ p q (read x))) : Output L))
        (fun x y => by simp)
      simpa only [output, support, ite_eq_left hr, hlabels, ite_eq_left hg, hend] using he
    · have : IsEmpty X := ⟨fun x => hn ⟨x⟩⟩
      exact (HasSupportedProfile.const read _ (fun x => isEmptyElim x)
        (fun _ => support q d)).mono (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  · have hunk (x : X) : i x < hullCount (Saturated letter (read x) τ) - 1 := by
      have hn : i x + 1 ≠ hullCount (Saturated letter (read x) τ) := by
        intro he
        apply hr
        rw [← congrArg Prod.snd (hd x)]
        exact (physicalBoundary_eq_right_iff _ (h x) (by omega)).mpr he
      have := hi x
      omega
    have hf := PaidDescriptorPayload.supported_fiber hL read τ h i hunk d hd
    have he := hf.ofKer (g := fun x => (Sum.inl
      (PaidDescriptorPayload.output letter τ d (read x)) : Output L)) (fun x y => by simp)
    apply (show HasSupportedProfile read (fun x => output letter τ q d (read x))
      (fun _ => support q d) _ from by
        simpa only [output, support, ite_eq_right hr] using he).mono ?_ (fun _ => Set.Subset.refl _)
    intro x
    have hc := WidthThree.fullDualConstant_nonneg
    have hs := Real.sqrt_nonneg ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
    nlinarith [mul_nonneg hc hs]

open Classical in
/-- The actual containing-block doubling call and its decoded canonical table
compose at `14672 C₃ sqrt(D)`, with exactly the union of executed locator and
validation supports. Only the previously paid root context is fixed. -/
theorem supported_locator_payload {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    HasSupportedProfile read (fun x => (d x, output letter τ q (d x) (read x)))
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo) ∪ support q (d x))
      (fun x => 14672 * WidthThree.fullDualConstant *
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
    output letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i x)) (read x))
    (t := fun x => support q (descriptor (Saturated letter (read x) τ) (h x) (i x)))
    (d := fun x => 336 * WidthThree.fullDualConstant *
      Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) (by
      intro a
      have ht := supported_fiber hL
        (fun x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a} => read x.val)
        τ q (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val) (fun x => hi x.val) a
        (fun x => x.property)
      have ha (x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a}) := x.property
      simp only [ha]
      exact ht)
  convert hc using 1 <;> (try rfl)
  funext x
  ring


end MonoidProduct.DyadicNode.PaidAllDescriptorPayload
