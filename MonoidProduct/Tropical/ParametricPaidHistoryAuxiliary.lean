import MonoidProduct.Tropical.ParametricPaidHistory
import MonoidProduct.Tropical.PaidAuxiliaryHistory

set_option linter.style.header false

/-! # Actual width-parametric auxiliary discovery
Both child hosts are retained before the fresh public seed. The only paid
hypothesis is the smaller-output specification, never a whole-parent profile.
-/
namespace MonoidProduct.DyadicNode.ParametricPaidHistory
open PaidBlockLocator PaidPrimaryHistory PaidAuxiliaryCalls PaidAuxiliaryHistory
open Tropical Tropical.ExactHistory Tropical.LocalQuery WidthParametricPayload
variable {L N k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]
variable (H : SmallerOutput σ k)

/-- On a primary-history fiber the actual public auxiliary call has a
supported profile of `14336 fullDualConstant sqrt(selected block mass)`.
No profile of the auxiliary answer or scalar load is assumed. -/
theorem auxiliary_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (lo m : ℕ) (hm : 0 < m) (hN : m ≤ N)
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (r : PublicCellSeeds.Seed N) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (call lo m hm hN q r)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x)))
        (call lo m hm hN q r)).2, j ∈ u.positions})
      (fun x => 14336 * H.coefficient *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass
          (G.index hm hN r x))) := by
  classical
  exact discovery_supported H hL read τ q hq h (pivot lo m hm hN r)
    (G.index hm hN r) (G.index_lt hm hN r) (G.contains hm hN r)

/-- An optional actual auxiliary call has its proved supported profile.
Missing branches have empty executed support and zero cost. -/
theorem auxiliary_optional_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (child : Option (Child (fun x => Saturated letter (read x) τ) h N))
    (r : PublicCellSeeds.Seed N) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (program child q r)).1)
      (fun x => callSupport (fun u => saturationBit τ (u.product letter (read x)))
        (program child q r))
      (profile child H.coefficient r) := by
  classical
  cases child with
  | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) _
  | some c =>
    exact auxiliary_supported H hL read τ q hq h c.lo c.size c.positive
      c.bounded c.geometry r

/-- Two actual paid auxiliary outputs compose with the union of executed
supports and the pointwise sum of their derived profiles. Both physical child
descriptors and the retained root context are fixed before the auxiliary seed.
No root-discovery or prior-history cost is included in this local theorem. -/
theorem auxiliary_pair_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (left right : Option (Child (fun x => Saturated letter (read x) τ) h N))
    (r : PublicCellSeeds.Seed N) :
    let test := fun x u => saturationBit τ (u.product letter (read x))
    HasSupportedProfile read
      (fun x => ((NodeProgram.run (test x) (program left q r)).1,
        (NodeProgram.run (test x) (program right q r)).1))
      (fun x => callSupport (test x) (program left q r) ∪
        callSupport (test x) (program right q r))
      (fun x => profile left H.coefficient r x +
        profile right H.coefficient r x) := by
  classical
  exact (auxiliary_optional_supported H hL read τ q hq h left r).descriptorCompose
    (fun _ => (auxiliary_optional_supported H hL read τ q hq h right r).comap Subtype.val)

end MonoidProduct.DyadicNode.ParametricPaidHistory
