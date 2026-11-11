import MonoidProduct.Tropical.PaidAllDescriptorPayload
import MonoidProduct.Tropical.PaidPrimaryAverage

set_option linter.style.header false

/-! # Validated payloads on complete paid primary histories
The three actual boundary calls of `lem:ut-hidden-or` are followed by their
canonical validators. The root hull is retained prior context.
-/
namespace MonoidProduct.DyadicNode.PaidPrimaryPayload
open PaidBlockLocator PaidPrimaryHistory PaidAllDescriptorPayload
open Tropical Tropical.ExactHistory Tropical.LocalQuery
variable {L : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

omit [Fintype σ] in
open Classical in
/-- Composition also applies to infinite record alphabets: only the finite
range of the retained history is used as an orthogonal branch tag. -/
theorem append {A B : Type} [DecidableEq A] [DecidableEq B] (read : X → Fin (2 ^ L) → σ)
    (f : X → A) (g : X → B) (s t : X → Set (Fin (2 ^ L))) (c d : X → ℝ)
    (hf : HasSupportedProfile read f s c)
    (hg : ∀ a, HasSupportedProfile (fun x : {x // f x = a} => read x.val)
      (fun x => g x.val) (fun x => t x.val) (fun x => d x.val)) :
    HasSupportedProfile read (fun x => (f x, g x)) (fun x => s x ∪ t x)
      (fun x => c x + d x) := by
  let f' : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  let : Fintype (Set.range f) := Fintype.ofFinite _
  have hf' := hf.ofKer (g := f') (fun x y =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  have hp := hf'.descriptorCompose (g := g) (t := t) (d := d) (by
    intro a
    exact (hg a.val).comap (fun x : {x // f' x = a} => ⟨x.val, congrArg Subtype.val x.property⟩))
  exact hp.ofKer (fun x y => by simp [f', Prod.ext_iff, Subtype.ext_iff])

omit [Fintype σ] in
open Classical in
/-- Two independently established supported profiles retain both complete
outputs; no masking or extra factor is introduced. -/
theorem pair {A B : Type} [DecidableEq A] [DecidableEq B] (read : X → Fin (2 ^ L) → σ)
    (f : X → A) (g : X → B) (s t : X → Set (Fin (2 ^ L))) (c d : X → ℝ)
    (hf : HasSupportedProfile read f s c) (hg : HasSupportedProfile read g t d) :
    HasSupportedProfile read (fun x => (f x, g x)) (fun x => s x ∪ t x)
      (fun x => c x + d x) :=
  append read f g s t c d hf (fun _ => hg.comap Subtype.val)

open Classical in
/-- Decode only two present boundary labels; an absent neighbor has no
payload at all, rather than a rejected or default block validator. -/
noncomputable def optionalOutput (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (a : Option (Boundary L) × Option (Boundary L)) (x : Fin (2 ^ L) → σ) :
    Option (Output L) :=
  match a with
  | (some l, some r) => some (output letter τ q (l, r) x)
  | _ => none

open Classical in
/-- Only the validator selected by two actual boundary labels contributes
physical support; absent calls contribute the empty set. -/
noncomputable def optionalSupport (q : DyadicNode L)
    (a : Option (Boundary L) × Option (Boundary L)) : Set (Fin (2 ^ L)) :=
  match a with
  | (some l, some r) => support q (l, r)
  | _ => ∅

open Classical in
/-- Exact optional descriptor labels give an actual validation profile,
including zero cost and empty support for a suppressed neighbor. -/
theorem optional_supported {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (enabled : Prop) [Decidable enabled]
    (hi : enabled → ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (a : Option (Boundary L) × Option (Boundary L))
    (ha : ∀ x, a = if enabled then
      (some (physicalBoundary (Saturated letter (read x) τ) (h x) (i x)),
       some (physicalBoundary (Saturated letter (read x) τ) (h x) (i x + 1)))
      else (none, none)) :
    HasSupportedProfile read (fun x => optionalOutput letter τ q a (read x))
      (fun _ => optionalSupport q a)
      (fun x => if enabled then 336 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x)) else 0) := by
  by_cases he : enabled
  · let d := (a.1.getD .left, a.2.getD .right)
    have hd (x : X) : descriptor (Saturated letter (read x) τ) (h x) (i x) = d := by
      simp [d, ha x, he, descriptor]
    have hf := (supported_fiber hL read τ q hq h i (hi he) d hd).ofKer
      (g := fun x => optionalOutput letter τ q a (read x)) (by
        intro x y
        have ha' := ha x
        simp only [ite_eq_left he] at ha'
        simp [optionalOutput, ha', d])
    convert hf using 1
    · funext x
      simp [optionalSupport, ha x, he, d]
    · funext x
      simp [he]
  · have hf := HasSupportedProfile.const read
      (fun x => optionalOutput letter τ q a (read x)) (fun x y => by
        simp [ha x, he, optionalOutput]) (fun _ => optionalSupport q a)
    simpa [he] using hf

open Classical in
/-- The complete actually executed primary boundary history retains pivot,
left call and right call labels, without returning an intrinsic ordinal. -/
noncomputable def history (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (lo hi : ℕ) (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) :=
  ((d, (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
    (PaidNeighborCalls.left lo d.1 q)).1),
    (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
      (PaidNeighborCalls.right hi d.2 q)).1)

open Classical in
/-- Complete canonical pivot and optional neighbor payloads selected by the
retained history; all three validations use the original physical word. -/
noncomputable def payloads (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (a : ((Boundary L × Boundary L) ×
      (Option (Boundary L) × Option (Boundary L))) ×
      (Option (Boundary L) × Option (Boundary L))) (x : Fin (2 ^ L) → σ) :=
  ((output letter τ q a.1.1 x, optionalOutput letter τ q a.1.2 x),
    optionalOutput letter τ q a.2 x)

open Classical in
/-- Union of the three actual canonical validation supports. -/
noncomputable def payloadSupport (q : DyadicNode L)
    (a : ((Boundary L × Boundary L) ×
      (Option (Boundary L) × Option (Boundary L))) ×
      (Option (Boundary L) × Option (Boundary L))) : Set (Fin (2 ^ L)) :=
  (support q a.1.1 ∪ optionalSupport q a.1.2) ∪ optionalSupport q a.2

open Classical in
/-- Actual primary validation load: each present block pays its own mass. -/
noncomputable def validationCost (lo hi : ℕ) (d : Boundary L × Boundary L)
    (m₀ ml mr : ℝ) : ℝ :=
  (336 * WidthThree.fullDualConstant * Real.sqrt m₀ +
    if lo < d.1.coordinate / 2 then 336 * WidthThree.fullDualConstant * Real.sqrt ml else 0) +
    if d.2.coordinate / 2 < hi then 336 * WidthThree.fullDualConstant * Real.sqrt mr else 0

open Classical in
/-- On an exact complete boundary-history fiber, all three validators have
derived factors. Absent neighbors are genuinely omitted, including on the
single-block host; final blocks use the final canonical validator. -/
theorem payloads_supported {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (lo hiHost : ℕ)
    (hl : ∀ x, lo < (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x)).coordinate / 2 → 0 < i x)
    (hr : ∀ x, (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x + 1)).coordinate / 2 < hiHost →
      i x + 1 < hullCount (Saturated letter (read x) τ))
    (a : ((Boundary L × Boundary L) ×
      (Option (Boundary L) × Option (Boundary L))) ×
      (Option (Boundary L) × Option (Boundary L)))
    (ha : ∀ x, history letter τ q lo hiHost
      (descriptor (Saturated letter (read x) τ) (h x) (i x)) (read x) = a) :
    HasSupportedProfile read (fun x => payloads letter τ q a (read x))
      (fun _ => payloadSupport q a)
      (fun x => validationCost lo hiHost a.1.1
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  have hd (x : X) := congrArg (fun z => z.1.1) (ha x)
  have hdl (x : X) : physicalBoundary (Saturated letter (read x) τ) (h x) (i x) =
      a.1.1.1 := congrArg Prod.fst (hd x)
  have hdr (x : X) : physicalBoundary (Saturated letter (read x) τ) (h x) (i x + 1) =
      a.1.1.2 := congrArg Prod.snd (hd x)
  have hp := supported_fiber hL read τ q hq h i hi a.1.1 hd
  have lp := optional_supported hL read τ q hq h (fun x => i x - 1)
    (lo < a.1.1.1.coordinate / 2) (by intro he x; have := hi x; omega) a.1.2 (by
      intro x
      have hx := congrArg (fun z => z.1.2) (ha x)
      change (NodeProgram.run _ (PaidNeighborCalls.left lo _ q)).1 = a.1.2 at hx
      simp only [descriptor] at hx
      rw [hdl x] at hx
      rw [← hx]
      split_ifs with he
      · exact PaidNeighborCalls.left_exact _ (saturationBit_product_eq_true letter (read x) τ)
          (saturated_hereditary hL (read x) τ) (not_saturated_leaf hL (read x) τ)
          q (hq x) (h x) (i x) (hi x) (hl x (by rw [hdl x]; exact he))
          lo a.1.1.1 (hdl x).symm he
      · rw [PaidNeighborCalls.left_absent _ _ _ _ (Nat.le_of_not_gt he)])
  have rp := optional_supported hL read τ q hq h (fun x => i x + 1)
    (a.1.1.2.coordinate / 2 < hiHost)
    (by intro he x; apply hr x; rw [hdr x]; exact he) a.2 (by
      intro x
      have hx := congrArg Prod.snd (ha x)
      change (NodeProgram.run _ (PaidNeighborCalls.right hiHost _ q)).1 = a.2 at hx
      simp only [descriptor] at hx
      rw [hdr x] at hx
      rw [← hx]
      split_ifs with he
      · exact PaidNeighborCalls.right_exact _ (saturationBit_product_eq_true letter (read x) τ)
          (saturated_hereditary hL (read x) τ) (not_saturated_leaf hL (read x) τ)
          q (hq x) (h x) (i x) (hi x) (hr x (by rw [hdr x]; exact he))
          hiHost a.1.1.2 (hdr x).symm he
      · rw [PaidNeighborCalls.right_absent _ _ _ _ (Nat.le_of_not_gt he)])
  have hpl := pair (A := Output L) (B := Option (Output L)) read _ _ _ _ _ _ hp lp
  apply pair (A := Output L × Option (Output L)) (B := Option (Output L)) read _ _ _ _ _ _ ?_ rp
  convert hpl using 1

open Classical in
/-- Total preparation cost, with zero contribution from absent neighbors. -/
noncomputable def preparationCost (lo hi : ℕ) (d : Boundary L × Boundary L)
    (m₀ ml mr : ℝ) : ℝ :=
  (14672 * WidthThree.fullDualConstant * Real.sqrt m₀ +
    if lo < d.1.coordinate / 2 then 14672 * WidthThree.fullDualConstant * Real.sqrt ml else 0) +
    if d.2.coordinate / 2 < hi then 14672 * WidthThree.fullDualConstant * Real.sqrt mr else 0

open Classical in
/-- The actual three boundary calls followed by all three actual canonical
payloads compose on the exact full history fiber. Each present block pays
`14672 C₃ sqrt(D)` at its own mass, with the literal union of executed boundary
and validation supports. Only prior root context and host geometry are assumed. -/
theorem widthFour_supported {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → σ) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (lo hiHost : ℕ)
    (hl : ∀ x, lo < (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x)).coordinate / 2 → 0 < i x)
    (hr : ∀ x, (physicalBoundary (Saturated letter (read x) τ) (h x)
      (i x + 1)).coordinate / 2 < hiHost →
      i x + 1 < hullCount (Saturated letter (read x) τ))
    (c : ℕ)
    (hc : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    let a := fun x => history letter τ q lo hiHost (d x) (read x)
    let test := fun x u => saturationBit τ (u.product letter (read x))
    HasSupportedProfile read (fun x => (a x, payloads letter τ q (a x) (read x)))
      (fun x => ((callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (PaidNeighborCalls.left lo (d x).1 q)) ∪
        callSupport (test x) (PaidNeighborCalls.right hiHost (d x).2 q)) ∪
        payloadSupport q (a x))
      (fun x => preparationCost lo hiHost (d x)
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  dsimp only
  let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
  let a := fun x => history letter τ q lo hiHost (d x) (read x)
  have hf := widthFour_history_supported hL read τ q hq h c i hi hc lo hiHost hl hr
  change HasSupportedProfile read a _ _ at hf
  have hp := hf.descriptorCompose
    (g := fun x => payloads letter τ q (a x) (read x))
    (t := fun x => payloadSupport q (a x))
    (d := fun x => validationCost lo hiHost (d x)
      ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
      ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))
      ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) (by
      intro b
      have H := payloads_supported hL (fun x : {x // a x = b} => read x.val) τ q
        (fun x => hq x.val) (fun x => h x.val) (fun x => i x.val)
        (fun x => hi x.val) lo hiHost (fun x => hl x.val) (fun x => hr x.val)
        b (fun x => x.property)
      change HasSupportedProfile (fun x : {x // a x = b} => read x.val) _ _ _
      convert H using 1 <;> try rfl
      all_goals
        funext x
        rcases x with ⟨x, hx⟩
        subst b
        rfl)
  convert hp using 1
  funext x
  dsimp [preparationCost, validationCost, neighborCost, a, d]
  split_ifs <;> ring

open Tropical.NeighborBlockGeometry Tropical.PaidPrimaryAverage
open scoped BigOperators

open Classical in
/-- The paid preparation profile equals the original within-host three-block
load multiplied by `14672 C₃`; physical endpoint gates suppress missing blocks. -/
theorem preparationCost_eq {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (C : IntegralCuts (physicalFamily S h)) {a b i : ℕ}
    (hai : a ≤ i) (hib : i < b) (hb : b ≤ hullCount S - 1 + 1) :
    preparationCost (C.cut a) (C.cut b) (descriptor S h i)
      ((physicalFamily S h).mass i) ((physicalFamily S h).mass (i - 1))
      ((physicalFamily S h).mass (i + 1)) =
      (14672 * WidthThree.fullDualConstant) * withinHostLoad (physicalFamily S h) a b i := by
  unfold preparationCost descriptor
  rw [← PaidRetainedHosts.cut_eq_boundary h C (by omega : i ≤ hullCount S),
    ← PaidRetainedHosts.cut_eq_boundary h C (by omega : i + 1 ≤ hullCount S)]
  exact physical_gates C hai hib hb _

open Classical in
/-- Central averaging bounds actual discovery plus all three validations by
`24 * 14672 * C₃ * P/M`, on the original whole-block host and original masses.
This does not pay prior root preparation or recursive descendants. -/
theorem expected_preparation {S : DyadicNode L → Prop} (h : 0 < hullCount S)
    (C : IntegralCuts (physicalFamily S h)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ hullCount S - 1 + 1)
    (hm : 16 < C.cut b - C.cut a) :
    (∑ p, MonoidProduct.ColoredInversion.centralPivotWeight (C.cut b - C.cut a) p *
      preparationCost (C.cut a) (C.cut b) (descriptor S h (C.block hab hb p))
        ((physicalFamily S h).mass (C.block hab hb p))
        ((physicalFamily S h).mass ((C.block hab hb p).val - 1))
        ((physicalFamily S h).mass ((C.block hab hb p).val + 1))) ≤
      24 * (14672 * WidthThree.fullDualConstant) *
        potential (physicalFamily S h) a b / (C.cut b - C.cut a : ℕ) := by
  simp_rw [preparationCost_eq h C (C.block_spec hab hb _).1
    (C.block_spec hab hb _).2.1 hb]
  exact central_withinHostLoad C hab hb hm
    (mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)

open Classical in
/-- Actual primary payloads are the pivot's canonical output and exactly its
within-host neighboring canonical outputs. Missing neighbors remain `none`;
this is an executable-history identity, not an assumed semantic decoder. -/
theorem payloads_eq {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    (h : 0 < hullCount (Saturated letter x τ)) (i : ℕ)
    (hi : i < hullCount (Saturated letter x τ)) (lo hiHost : ℕ)
    (hl : lo < (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 → 0 < i)
    (hr : (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 < hiHost →
      i + 1 < hullCount (Saturated letter x τ)) :
    let d := fun j => descriptor (Saturated letter x τ) h j
    payloads letter τ q (history letter τ q lo hiHost (d i) x) x =
      ((output letter τ q (d i) x,
        if lo < (d i).1.coordinate / 2 then some (output letter τ q (d (i - 1)) x) else none),
        if (d i).2.coordinate / 2 < hiHost then
          some (output letter τ q (d (i + 1)) x) else none) := by
  dsimp only
  have hleft : optionalOutput letter τ q
      (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
        (PaidNeighborCalls.left lo (physicalBoundary (Saturated letter x τ) h i) q)).1 x =
      if lo < (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 then
        some (output letter τ q (descriptor (Saturated letter x τ) h (i - 1)) x)
      else none := by
    split_ifs with he
    · rw [PaidNeighborCalls.left_exact _ (saturationBit_product_eq_true letter x τ)
        (saturated_hereditary hL x τ) (not_saturated_leaf hL x τ) q hq h i hi
        (hl he) lo _ rfl he]
      rfl
    · rw [PaidNeighborCalls.left_absent _ _ _ _ (Nat.le_of_not_gt he)]
      rfl
  have hright : optionalOutput letter τ q
      (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
        (PaidNeighborCalls.right hiHost
          (physicalBoundary (Saturated letter x τ) h (i + 1)) q)).1 x =
      if (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 < hiHost then
        some (output letter τ q (descriptor (Saturated letter x τ) h (i + 1)) x)
      else none := by
    split_ifs with he
    · rw [PaidNeighborCalls.right_exact _ (saturationBit_product_eq_true letter x τ)
        (saturated_hereditary hL x τ) (not_saturated_leaf hL x τ) q hq h i hi
        (hr he) hiHost _ rfl he]
      rfl
    · rw [PaidNeighborCalls.right_absent _ _ _ _ (Nat.le_of_not_gt he)]
      rfl
  exact congrArg₂ Prod.mk (congrArg (Prod.mk _) hleft) hright

end MonoidProduct.DyadicNode.PaidPrimaryPayload
