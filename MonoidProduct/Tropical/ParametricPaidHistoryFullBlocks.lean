import MonoidProduct.Tropical.ParametricDescriptorPayloadRich
import MonoidProduct.Tropical.ParametricDescriptorPayloadFinal
import MonoidProduct.Tropical.ParametricPaidHistory
import MonoidProduct.Tropical.PaidAllDescriptorPayload

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Uniform rich descriptor payloads at every intrinsic block
The actual right sentinel chooses the final validator. Both branches retain
original smaller-width records, including the one-block final host.
-/
namespace MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks
open PaidBlockLocator PaidPrimaryHistory
open PaidAllDescriptorPayload (predecessorLabel predecessorLabel_physical)
open Tropical Tropical.LocalQuery Tropical.ExactHistory
open WidthParametricPayload WidthParametricPayload.Validation
variable {L k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X] [DecidableEq X]
variable (H : SmallerOutput σ k)

/-- Distinct retained rich branches preserve the nonfinal and final original transcripts. -/
abbrev Output (L : ℕ) := Option (ParametricDescriptorPayloadRich.Output H L) ⊕
  Option (List (PackedTile H L) × Option (TMat (k + 4)))

/-- The right sentinel selects full final validation using retained root hull
`q`. Public invalid predecessor labels or geometry reject before input calls. -/
noncomputable def output (letter : σ → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L)
    (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) : Output H L := by
  classical
  exact if d.2 = .right then
    match predecessorLabel d.1 with
    | none => .inl none
    | some p => if Geometry p q then
        .inr (ParametricDescriptorPayloadFinal.validate H letter τ p q x)
      else .inl none
  else .inl (ParametricDescriptorPayloadRich.Descriptor.output H letter τ d x)

/-- Declared original support is selected only by public descriptor decoding.
Rejected geometry contributes no support. -/
noncomputable def support (q : DyadicNode L) (d : Boundary L × Boundary L) :
    Set (Fin (2 ^ L)) := by
  classical
  exact if d.2 = .right then
    match predecessorLabel d.1 with
    | none => ∅
    | some p => if Geometry p q then ParametricDescriptorPayloadFinal.support p else ∅
  else ParametricDescriptorPayloadRich.Descriptor.support d

/-- A nonfinal descriptor retains exactly the actual rich nonfinal output. -/
theorem output_nonfinal (letter : σ → TMat (k + 4)) (τ : ℝ)
    (q : DyadicNode L) (d : Boundary L × Boundary L) (hd : d.2 ≠ .right)
    (x : Fin (2 ^ L) → σ) : output H letter τ q d x =
      .inl (ParametricDescriptorPayloadRich.Descriptor.output H letter τ d x) := by
  simp only [output, ite_eq_right hd]

/-- The actual right sentinel and valid geometry retain the final validator result. -/
theorem output_final (letter : σ → TMat (k + 4)) (τ : ℝ)
    (q : DyadicNode L) (a : Boundary L) (p : Option (DyadicNode L))
    (ha : predecessorLabel a = some p) (hg : Geometry p q)
    (x : Fin (2 ^ L) → σ) : output H letter τ q (a, .right) x =
      .inr (ParametricDescriptorPayloadFinal.validate H letter τ p q x) := by
  simp only [output, ha, ite_eq_left hg, ite_true]

open Classical in
/-- Actual all-block payloads have an own-mass factor on every literal
boundary-descriptor fiber. No free local payload factor is assumed. -/
theorem supported_fiber {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (d : Boundary L × Boundary L)
    (hd : ∀ x, descriptor (Saturated letter (read x) τ) (h x) (i x) = d) :
    HasSupportedProfile read (fun x => output H letter τ q d (read x))
      (fun _ => support q d)
      (fun x => 336 * H.coefficient *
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
      have hf : HasSupportedProfile read
          (fun x => ParametricDescriptorPayloadFinal.validate H letter τ p q (read x))
          (fun _ => ParametricDescriptorPayloadFinal.support p)
          (fun x => 336 * H.coefficient * Real.sqrt
            ((physicalFamily (Saturated letter (read x) τ) (h x)).mass
              (hullCount (Saturated letter (read x) τ) - 1))) :=
        (ParametricDescriptorPayloadFinal.supported_validate H hL read τ p q).supportedProfile.mono
        (fun x => by
          have hc := ParametricDescriptorPayloadFinal.cost_le H _ (h x)
          rw [hp x, hu x] at hc
          exact hc) (fun _ => Set.Subset.refl _)
      have he := hf.ofKer (g := fun x => (Sum.inr
        (ParametricDescriptorPayloadFinal.validate H letter τ p q (read x)) : Output H L))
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
    have hf := ParametricDescriptorPayloadRich.Descriptor.supported_fiber H hL read τ h i hunk d hd
    have he := hf.ofKer (g := fun x => (Sum.inl
      (ParametricDescriptorPayloadRich.Descriptor.output H letter τ d (read x)) : Output H L))
      (fun x y => by simp)
    apply (show HasSupportedProfile read
      (fun x => output H letter τ q d (read x))
      (fun _ => support q d) _ from by
        simpa only [output, support, ite_eq_right hr] using he).mono ?_
          (fun _ => Set.Subset.refl _)
    intro x
    have hc := H.nonneg
    have hs := Real.sqrt_nonneg ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
    nlinarith [mul_nonneg hc hs]

open Classical in
/-- The actual containing-block doubling call and its decoded rich table
compose at `14672 C sqrt(D)`, with exactly the union of executed locator and
validation supports. Only the previously paid root context is fixed. -/
theorem supported_locator_payload {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    HasSupportedProfile read (fun x => (d x, output H letter τ q (d x) (read x)))
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo) ∪ support q (d x))
      (fun x => 14672 * H.coefficient *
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
  have hf := (ParametricPaidHistory.discovery_supported H hL read τ q hq h c i hib hp).ofKer
    (g := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x))
    (fun x y => by rw [hex x, hex y]; simp [descriptor])
  have hc := hf.descriptorCompose (g := fun x =>
    output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i x)) (read x))
    (t := fun x => support q (descriptor (Saturated letter (read x) τ) (h x) (i x)))
    (d := fun x => 336 * H.coefficient *
      Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) (by
      intro a
      have ht := supported_fiber H hL
        (fun x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a} => read x.val)
        τ q (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val) (fun x => hi x.val) a
        (fun x => x.property)
      have ha (x : {x // descriptor (Saturated letter (read x) τ) (h x) (i x) = a}) := x.property
      simp only [ha]
      exact ht)
  convert hc using 1 <;> (try rfl)
  funext x
  ring


end MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks
