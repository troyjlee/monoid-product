import MonoidProduct.Tropical.RestrictProduct
import MonoidProduct.Tropical.LocalQueryBase
import MonoidProduct.Tropical.DyadicHulls

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Concrete two-product saturation factors

The saturation test in `constant.tex`, immediately after `lem:ut-switching`,
uses three proper entries. They are obtained from the leading and trailing
previous-width products, proved equal to actual principal restrictions here.
We combine their actual two-family vectors using orthogonal descriptor tags,
then one final Boolean mask. Both loads are at most twice the sum of the two
previous-width costs, and both families retain their original physical support.

Previous-width **full product** duals remain explicit hypotheses. In particular
this does not replace the width-three top entry by the adjacent-entry bases,
and does not assume a saturation dual or the desired width induction theorem.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity
open scoped BigOperators

variable {I S X A B : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A] [DecidableEq B]

/-- Pair supported exact factors using descriptor tags. Both families vanish
outside the same physical support, with additive cost and no output mask.
Only the finite image of the first output is tagged. -/
theorem HasSupportedDual.pair {read : X → I → S} {f : X → A} {g : X → B}
    {support : Set I} {C D : ℝ}
    (hf : HasSupportedDual read f support C)
    (hg : HasSupportedDual read g support D) :
    HasSupportedDual read (fun x => (f x, g x)) support (C + D) := by
  classical
  let F := Set.range f
  let : Fintype F := Fintype.ofFinite _
  let f₀ : X → F := fun x => ⟨f x, x, rfl⟩
  obtain ⟨K, hK, Q, hQ, hQs⟩ := hf
  obtain ⟨L, hL, R, hR, hRs⟩ := hg
  let Q₀ : DualPairOn read K f₀ := Q.ofKer fun x y => by
    constructor
    · intro h; exact Subtype.ext h
    · intro h; exact congrArg Subtype.val h
  let R₀ (a : F) := R.comap (fun z : Fiber f₀ a => z.val)
  let P := Q₀.descriptorCompose R₀
  have hker : ∀ x y, (f₀ x, g x) = (f₀ y, g y) ↔ (f x, g x) = (f y, g y) := by
    intro x y
    simp only [Prod.mk.injEq, f₀, Subtype.ext_iff]
  refine ⟨K ⊕ Σ _a : F, L, inferInstance, P.ofKer hker,
    DualPairOn.descriptorCompose_isCostLe Q₀ R₀ hQ
      (fun _ => ⟨fun z => hR.1 z.val, fun z => hR.2 z.val⟩), ?_⟩
  intro x i p hi
  change P.u x i p = 0 ∧ P.v x i p = 0
  cases p with
  | inl p => exact hQs x i p hi
  | inr p =>
    rcases p with ⟨a, p⟩
    change tagVec f₀ (fun a => (R₀ a).u) x i ⟨a, p⟩ = 0 ∧
      tagVec f₀ (fun a => (R₀ a).v) x i ⟨a, p⟩ = 0
    by_cases hx : f₀ x = a
    · simpa [tagVec, hx, R₀, DualPairOn.comap] using hRs x i p hi
    · simp [tagVec, hx]

/-- A single final Boolean output mask doubles both loads and preserves every
zero physical coordinate. The retained output need only determine the bit. -/
theorem HasSupportedDual.boolOutput {read : X → I → S} {f : X → A}
    {support : Set I} {C : ℝ} (hf : HasSupportedDual read f support C)
    (g : X → Bool) (hdet : ∀ x y, f x = f y → g x = g y) :
    HasSupportedDual read g support (2 * C) := by
  obtain ⟨K, hK, Q, hQ, hQs⟩ := hf
  refine ⟨K × Option Bool, inferInstance, ExactHistory.maskOutput Q g hdet, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [ExactHistory.maskOutput_sum_u_sq]
    exact mul_le_mul_of_nonneg_left (hQ.1 x) (by norm_num)
  · intro x
    rw [ExactHistory.maskOutput_sum_v_sq]
    exact mul_le_mul_of_nonneg_left (hQ.2 x) (by norm_num)
  · intro x i p hi
    obtain ⟨hu, hv⟩ := hQs x i p.1 hi
    simp [ExactHistory.maskOutput, hu, hv]

variable {k : ℕ}

/-- The widest switching value, including the missing-value convention. -/
def widestSwitch (M : TMat (k + 4)) : Trop :=
  switchingBound M 0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩

/-- Strict saturation of a matrix's widest switching value at a finite threshold. -/
noncomputable def saturationBit (τ : ℝ) (M : TMat (k + 4)) : Bool :=
  @decide ((τ : Trop) < widestSwitch M) (Classical.propDecidable _)

/-- The Boolean test is exactly strict saturation, not weak saturation and not
an OR over interior state pairs. -/
@[simp] theorem saturationBit_eq_true (τ : ℝ) (M : TMat (k + 4)) :
    saturationBit τ M = true ↔ (τ : Trop) < widestSwitch M := by
  simp [saturationBit]

/-- Three entries of two previous-width matrices give the widest switch. The
denominator is retained in the leading principal matrix. -/
def previousSwitch (P Q : TMat (k + 3)) : Trop :=
  switchingValue (P 0 (Fin.last (k + 2))) (Q 0 (Fin.last (k + 2)))
    (P 1 (Fin.last (k + 2)))

/-- The switching arithmetic of the actual matrix is exactly the arithmetic
of its two principal restrictions. No finiteness hypothesis is necessary. -/
theorem widestSwitch_eq_previousSwitch (M : TMat (k + 4)) :
    widestSwitch M = previousSwitch (leadingPrincipal M) (trailingPrincipal M) := by
  unfold widestSwitch switchingBound previousSwitch leadingPrincipal trailingPrincipal
  rfl

/-- Actual previous-width ordered products supply the widest switching value
of the original product. This is the algebraic reduction behind saturation. -/
theorem widestSwitch_linProd {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) (x : Fin m → S) :
    widestSwitch (linProd letter m x) = previousSwitch
      (linProd (fun a => leadingPrincipal (letter a)) m x)
      (linProd (fun a => trailingPrincipal (letter a)) m x) := by
  rw [widestSwitch_eq_previousSwitch, leadingPrincipal_linProd hL,
    trailingPrincipal_linProd hL]

/-- Exactly two previous-width full-product factors compute actual saturation
on an arbitrary finite promise and unchanged physical read map. Their zero
support is preserved; only one final output mask is applied. -/
theorem supported_saturation_of_previous {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} (word : X → Fin m → S)
    (read : X → I → S) (τ : ℝ) {support : Set I} {C D : ℝ}
    (hleft : HasSupportedDual read
      (fun x => linProd (fun a => leadingPrincipal (letter a)) m (word x)) support C)
    (hright : HasSupportedDual read
      (fun x => linProd (fun a => trailingPrincipal (letter a)) m (word x)) support D) :
    HasSupportedDual read (fun x => saturationBit τ (linProd letter m (word x)))
      support (2 * (C + D)) := by
  apply (hleft.pair hright).boolOutput
  intro x y hxy
  obtain ⟨hl, hr⟩ := Prod.mk.inj hxy
  simp only [saturationBit, widestSwitch_linProd hL, hl, hr]

/-- Local previous-width factors lift onto any injectively selected original
record addresses. The saturation vectors vanish at every other address. -/
theorem supported_saturation {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) (τ : ℝ) {C D : ℝ}
    (hleft : HasDual (linProd (fun a => leadingPrincipal (letter a)) m) C)
    (hright : HasDual (linProd (fun a => trailingPrincipal (letter a)) m) D) :
    HasSupportedDual read
      (fun x => saturationBit τ (linProd letter m (fun j => read x (e j))))
      (Set.range e) (2 * (C + D)) :=
  supported_saturation_of_previous hL _ read τ
    (supported_of_local he read hleft) (supported_of_local he read hright)

/-- The full-word version has the same exact two-family cost. Both smaller
products read the same full-record alphabet; no reduced-record oracle is used. -/
theorem hasDual_saturation {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) (τ : ℝ) {C D : ℝ}
    (hleft : HasDual (linProd (fun a => leadingPrincipal (letter a)) m) C)
    (hright : HasDual (linProd (fun a => trailingPrincipal (letter a)) m) D) :
    HasDual (fun x => saturationBit τ (linProd letter m x)) (2 * (C + D)) := by
  classical
  exact HasDual.of_hasDualOn_id
    (supported_saturation hL (e := id) Function.injective_id id τ hleft hright).hasDualOn

/-- If each previous-width full product costs `C√m`, strict saturation costs
`4C√m`, uniformly in the number of states and the finite alphabet. -/
theorem supported_saturation_sqrt {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) (τ C : ℝ)
    (hleft : HasDual (linProd (fun a => leadingPrincipal (letter a)) m)
      (C * Real.sqrt m))
    (hright : HasDual (linProd (fun a => trailingPrincipal (letter a)) m)
      (C * Real.sqrt m)) :
    HasSupportedDual read
      (fun x => saturationBit τ (linProd letter m (fun j => read x (e j))))
      (Set.range e) (4 * C * Real.sqrt m) := by
  convert supported_saturation hL he read τ hleft hright using 1; ring

/-- The original dyadic-node saturation predicate is exactly the constructed
Boolean output. This connects the factors to the existing search APIs. -/
theorem saturationBit_product_eq_true {L : ℕ} (letter : S → TMat (k + 4))
    (x : Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    saturationBit τ (u.product letter x) = true ↔ DyadicNode.Saturated letter x τ u :=
  saturationBit_eq_true τ _

/-- The widest switch at an actual original node is computed from its two
previous-width original-node products, not from a rebuilt dyadic tree. -/
theorem widestSwitch_product {L : ℕ} {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (x : Fin (2 ^ L) → S) (u : DyadicNode L) :
    widestSwitch (u.product letter x) = previousSwitch
      (u.product (fun a => leadingPrincipal (letter a)) x)
      (u.product (fun a => trailingPrincipal (letter a)) x) := by
  rw [widestSwitch_eq_previousSwitch]
  unfold DyadicNode.product
  rw [leadingPrincipal_nodeProd hL, trailingPrincipal_nodeProd hL]

/-- Two supported previous-width node-product factors give the exact bit used
by original-tree saturation searches. Both families remain zero outside the
node's original full-record addresses. -/
theorem supported_nodeSaturation {L : ℕ} {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) {C D : ℝ}
    (hleft : HasSupportedDual read
      (fun x => u.product (fun a => leadingPrincipal (letter a)) (read x))
      (u.positions : Set (Fin (2 ^ L))) C)
    (hright : HasSupportedDual read
      (fun x => u.product (fun a => trailingPrincipal (letter a)) (read x))
      (u.positions : Set (Fin (2 ^ L))) D) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L))) (2 * (C + D)) := by
  apply (hleft.pair hright).boolOutput
  intro x y hxy
  obtain ⟨hl, hr⟩ := Prod.mk.inj hxy
  simp only [saturationBit, widestSwitch_product hL, hl, hr]

/-- At an original node of length `2^height`, previous-width bounds `C√m`
produce a saturation bound `4C√m`. This remains conditional on the actual
previous-width full-product duals, including their top entries. -/
theorem supported_nodeSaturation_sqrt {L : ℕ} {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ C : ℝ) (u : DyadicNode L)
    (hleft : HasSupportedDual read
      (fun x => u.product (fun a => leadingPrincipal (letter a)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt (2 ^ u.height)))
    (hright : HasSupportedDual read
      (fun x => u.product (fun a => trailingPrincipal (letter a)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt (2 ^ u.height))) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L))) (4 * C * Real.sqrt (2 ^ u.height)) := by
  convert supported_nodeSaturation hL read τ u hleft hright using 1; ring

end MonoidProduct.Tropical.LocalQuery
