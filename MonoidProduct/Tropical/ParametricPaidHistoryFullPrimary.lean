import MonoidProduct.Tropical.ParametricPaidHistoryFullBlocks
import MonoidProduct.Tropical.ParametricPaidHistory
import MonoidProduct.Tropical.PaidPrimaryPayload
import MonoidProduct.Tropical.PaidPrimaryAverage

set_option linter.style.header false

/-! # Validated payloads on complete paid primary histories
The three actual boundary calls of `lem:ut-hidden-or` are followed by their
rich validators. The root hull is retained prior context.
-/
namespace MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary
open PaidBlockLocator PaidPrimaryHistory ParametricPaidHistoryFullBlocks
open PaidPrimaryPayload (append pair)
open Tropical.LocalQuery.WidthParametricPayload
open Tropical Tropical.ExactHistory Tropical.LocalQuery
variable {L k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]
variable (H : SmallerOutput σ k)

open Classical in
/-- Decode only two present boundary labels; an absent neighbor has no
payload at all, rather than a rejected or default block validator. -/
noncomputable def optionalOutput (letter : σ → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L)
    (a : Option (Boundary L) × Option (Boundary L)) (x : Fin (2 ^ L) → σ) :
    Option (Output H L) :=
  match a with
  | (some l, some r) => some (output H letter τ q (l, r) x)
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
theorem optional_supported {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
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
    HasSupportedProfile read (fun x => optionalOutput H letter τ q a (read x))
      (fun _ => optionalSupport q a)
      (fun x => if enabled then 336 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x)) else 0) := by
  by_cases he : enabled
  · let d := (a.1.getD .left, a.2.getD .right)
    have hd (x : X) : descriptor (Saturated letter (read x) τ) (h x) (i x) = d := by
      simp [d, ha x, he, descriptor]
    have hf := (supported_fiber H hL read τ q hq h i (hi he) d hd).ofKer
      (g := fun x => optionalOutput H letter τ q a (read x)) (by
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
      (fun x => optionalOutput H letter τ q a (read x)) (fun x y => by
        simp [ha x, he, optionalOutput]) (fun _ => optionalSupport q a)
    simpa [he] using hf

open Classical in
/-- The complete actually executed primary boundary history retains pivot,
left call and right call labels, without returning an intrinsic ordinal. -/
noncomputable def history (letter : σ → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L)
    (lo hi : ℕ) (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) :=
  ((d, (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
    (PaidNeighborCalls.left lo d.1 q)).1),
    (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
      (PaidNeighborCalls.right hi d.2 q)).1)

open Classical in
/-- Complete rich pivot and optional neighbor payloads selected by the
retained history; all three validations use the original physical word. -/
noncomputable def payloads (letter : σ → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L)
    (a : ((Boundary L × Boundary L) ×
      (Option (Boundary L) × Option (Boundary L))) ×
      (Option (Boundary L) × Option (Boundary L))) (x : Fin (2 ^ L) → σ) :=
  ((output H letter τ q a.1.1 x, optionalOutput H letter τ q a.1.2 x),
    optionalOutput H letter τ q a.2 x)

open Classical in
/-- Union of the three actual rich validation supports. -/
noncomputable def payloadSupport (q : DyadicNode L)
    (a : ((Boundary L × Boundary L) ×
      (Option (Boundary L) × Option (Boundary L))) ×
      (Option (Boundary L) × Option (Boundary L))) : Set (Fin (2 ^ L)) :=
  (support q a.1.1 ∪ optionalSupport q a.1.2) ∪ optionalSupport q a.2

open Classical in
/-- Actual primary validation load: each present block pays its own mass. -/
noncomputable def validationCost (lo hi : ℕ) (d : Boundary L × Boundary L)
    (m₀ ml mr : ℝ) : ℝ :=
  (336 * H.coefficient * Real.sqrt m₀ +
    if lo < d.1.coordinate / 2 then 336 * H.coefficient * Real.sqrt ml else 0) +
    if d.2.coordinate / 2 < hi then 336 * H.coefficient * Real.sqrt mr else 0

open Classical in
/-- On an exact complete boundary-history fiber, all three validators have
derived factors. Absent neighbors are genuinely omitted, including on the
single-block host; final blocks use the final rich validator. -/
theorem payloads_supported {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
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
    HasSupportedProfile read (fun x => payloads H letter τ q a (read x))
      (fun _ => payloadSupport q a)
      (fun x => validationCost H lo hiHost a.1.1
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  have hd (x : X) := congrArg (fun z => z.1.1) (ha x)
  have hdl (x : X) : physicalBoundary (Saturated letter (read x) τ) (h x) (i x) =
      a.1.1.1 := congrArg Prod.fst (hd x)
  have hdr (x : X) : physicalBoundary (Saturated letter (read x) τ) (h x) (i x + 1) =
      a.1.1.2 := congrArg Prod.snd (hd x)
  have hp := supported_fiber H hL read τ q hq h i hi a.1.1 hd
  have lp := optional_supported H hL read τ q hq h (fun x => i x - 1)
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
  have rp := optional_supported H hL read τ q hq h (fun x => i x + 1)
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
  have hpl := pair (A := Output H L) (B := Option (Output H L)) read _ _ _ _ _ _ hp lp
  apply pair (A := Output H L × Option (Output H L)) (B := Option (Output H L))
    read _ _ _ _ _ _ ?_ rp
  convert hpl using 1

open Classical in
/-- Total preparation cost, with zero contribution from absent neighbors. -/
noncomputable def preparationCost (lo hi : ℕ) (d : Boundary L × Boundary L)
    (m₀ ml mr : ℝ) : ℝ :=
  (14672 * H.coefficient * Real.sqrt m₀ +
    if lo < d.1.coordinate / 2 then 14672 * H.coefficient * Real.sqrt ml else 0) +
    if d.2.coordinate / 2 < hi then 14672 * H.coefficient * Real.sqrt mr else 0

open Classical in
/-- The actual three boundary calls followed by all three actual rich
payloads compose on the exact full history fiber. Each present block pays
`14672 C sqrt(D)` at its own mass, with the literal union of executed boundary
and validation supports. Only prior root context and host geometry are assumed. -/
theorem supported {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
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
    HasSupportedProfile read (fun x => (a x, payloads H letter τ q (a x) (read x)))
      (fun x => ((callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (PaidNeighborCalls.left lo (d x).1 q)) ∪
        callSupport (test x) (PaidNeighborCalls.right hiHost (d x).2 q)) ∪
        payloadSupport q (a x))
      (fun x => preparationCost H lo hiHost (d x)
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))
        ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) := by
  dsimp only
  let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
  let a := fun x => history letter τ q lo hiHost (d x) (read x)
  have hf := ParametricPaidHistory.history_supported H hL read τ q hq h c i hi hc lo hiHost hl hr
  change HasSupportedProfile read a _ _ at hf
  have hp := hf.descriptorCompose
    (g := fun x => payloads H letter τ q (a x) (read x))
    (t := fun x => payloadSupport q (a x))
    (d := fun x => validationCost H lo hiHost (d x)
      ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))
      ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x - 1))
      ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x + 1))) (by
      intro b
      have H := payloads_supported H hL (fun x : {x // a x = b} => read x.val) τ q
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
  dsimp [preparationCost, validationCost, ParametricPaidHistory.neighborCost, a, d]
  split_ifs <;> ring

open Classical in
/-- Actual primary payloads are the pivot's rich output and exactly its
within-host neighboring rich outputs. Missing neighbors remain `none`;
this is an executable-history identity, not an assumed semantic decoder. -/
theorem payloads_eq {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    (h : 0 < hullCount (Saturated letter x τ)) (i : ℕ)
    (hi : i < hullCount (Saturated letter x τ)) (lo hiHost : ℕ)
    (hl : lo < (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 → 0 < i)
    (hr : (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 < hiHost →
      i + 1 < hullCount (Saturated letter x τ)) :
    let d := fun j => descriptor (Saturated letter x τ) h j
    payloads H letter τ q (history letter τ q lo hiHost (d i) x) x =
      ((output H letter τ q (d i) x,
        if lo < (d i).1.coordinate / 2 then some (output H letter τ q (d (i - 1)) x) else none),
        if (d i).2.coordinate / 2 < hiHost then
          some (output H letter τ q (d (i + 1)) x) else none) := by
  dsimp only
  have hleft : optionalOutput H letter τ q
      (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
        (PaidNeighborCalls.left lo (physicalBoundary (Saturated letter x τ) h i) q)).1 x =
      if lo < (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 then
        some (output H letter τ q (descriptor (Saturated letter x τ) h (i - 1)) x)
      else none := by
    split_ifs with he
    · rw [PaidNeighborCalls.left_exact _ (saturationBit_product_eq_true letter x τ)
        (saturated_hereditary hL x τ) (not_saturated_leaf hL x τ) q hq h i hi
        (hl he) lo _ rfl he]
      rfl
    · rw [PaidNeighborCalls.left_absent _ _ _ _ (Nat.le_of_not_gt he)]
      rfl
  have hright : optionalOutput H letter τ q
      (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
        (PaidNeighborCalls.right hiHost
          (physicalBoundary (Saturated letter x τ) h (i + 1)) q)).1 x =
      if (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 < hiHost then
        some (output H letter τ q (descriptor (Saturated letter x τ) h (i + 1)) x)
      else none := by
    split_ifs with he
    · rw [PaidNeighborCalls.right_exact _ (saturationBit_product_eq_true letter x τ)
        (saturated_hereditary hL x τ) (not_saturated_leaf hL x τ) q hq h i hi
        (hr he) hiHost _ rfl he]
      rfl
    · rw [PaidNeighborCalls.right_absent _ _ _ _ (Nat.le_of_not_gt he)]
      rfl
  exact congrArg₂ Prod.mk (congrArg (Prod.mk _) hleft) hright

end MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary
