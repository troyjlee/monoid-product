import MonoidProduct.Tropical.ParametricPaidHistoryFullPrimary
import MonoidProduct.Tropical.ParametricPaidHistoryFullAuxiliary
import MonoidProduct.Tropical.PaidCentralDiscovery

set_option linter.style.header false

/-! # Full width-parametric rich-primary and gated-auxiliary preparation
All smaller records survive the primary boundary fiber before the fresh auxiliary
seed. Only actual calls contribute support or own-mass load.
-/
namespace MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidPrimaryHistory
open PaidDerivedAuxiliary PaidCentralDiscovery Tropical Tropical.ExactHistory Tropical.LocalQuery
open WidthParametricPayload
variable {L N lo m k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]
variable (H : SmallerOutput σ k)
variable {S : X → DyadicNode L → Prop} {h : ∀ x, 0 < hullCount (S x)}

/-- Actual small-erasure-gated child profiles, using a fresh public seed after
all primary answers. These are the same programs as the supported composition. -/
noncomputable def auxiliaryCost (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r t : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  let i := index G hm hN r
  let d := descriptor (S x) (h x) (i x)
  profile (PaidSmallAuxiliary.left G hN i (index_mem G hm hN r)
    (pivot (lo := lo) hm hN r) d) H.coefficient t ⟨x, rfl⟩ +
  profile (PaidSmallAuxiliary.right G hN i (index_mem G hm hN r)
    (pivot (lo := lo) hm hN r) d) H.coefficient t ⟨x, rfl⟩

/-- The complete primary preparation profile includes boundary discovery and
all three rich validations at each present block's own mass. -/
noncomputable def primaryCost (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  let i := index G hm hN r x
  ParametricPaidHistoryFullPrimary.preparationCost H lo (lo + m) (descriptor (S x) (h x) i)
    ((physicalFamily (S x) (h x)).mass i)
    ((physicalFamily (S x) (h x)).mass (i - 1))
    ((physicalFamily (S x) (h x)).mass (i + 1))



private theorem redecide {I S X A : Type} [Fintype I] [DecidableEq S] [Fintype X]
    {d e : DecidableEq A} {read : X → I → S} {f : X → A}
    {support : X → Set I} {cost : X → ℝ}
    (h : @HasSupportedProfile I S X A _ _ _ d read f support cost) :
    @HasSupportedProfile I S X A _ _ _ e read f support cost := by
  cases Subsingleton.elim d e
  exact h

open Classical in
set_option synthInstance.maxSize 256 in
/-- Actual central discovery and all three validated rich payloads compose
with the two actual gated auxiliary programs, on fibers fixing the complete rich
primary history. Charges are the actual primary and gated auxiliary profiles.
Only the genuine retained root and original whole-block host are prior promises. -/
theorem supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r t : PublicCellSeeds.Seed N) :
    let i := index G hm hN r
    let c := pivot (lo := lo) hm hN r
    let test := fun x u => saturationBit τ (u.product letter (read x))
    let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
    let lp := fun x => PaidNeighborCalls.left lo (d x).1 q
    let rp := fun x => PaidNeighborCalls.right (lo + m) (d x).2 q
    let boundary := fun x =>
    ParametricPaidHistoryFullPrimary.history letter τ q lo (lo + m) (d x) (read x)
    let primary := fun x => (boundary x,
      ParametricPaidHistoryFullPrimary.payloads H letter τ q (boundary x) (read x))
    let lc := fun x => PaidSmallAuxiliary.left G hN i (index_mem G hm hN r) c (d x)
    let rc := fun x => PaidSmallAuxiliary.right G hN i (index_mem G hm hN r) c (d x)
    HasSupportedProfile read
      (fun x => (primary x, ((NodeProgram.run (test x) (program (lc x) q t)).1,
        (NodeProgram.run (test x) (program (rc x) q t)).1)))
      (fun x => (((callSupport (test x) (doubling L c q.lo) ∪
        callSupport (test x) (lp x)) ∪ callSupport (test x) (rp x)) ∪
        ParametricPaidHistoryFullPrimary.payloadSupport q (boundary x)) ∪
        (callSupport (test x) (program (lc x) q t) ∪
          callSupport (test x) (program (rc x) q t)))
      (fun x => primaryCost H G hm hN r x + auxiliaryCost H G hm hN r t x) := by
  dsimp only
  let i := index G hm hN r
  let c := pivot (lo := lo) hm hN r
  let d := fun x => descriptor (Saturated letter (read x) τ) (h x) (i x)
  let boundary := fun x =>
    ParametricPaidHistoryFullPrimary.history letter τ q lo (lo + m) (d x) (read x)
  let primary := fun x => (boundary x,
    ParametricPaidHistoryFullPrimary.payloads H letter τ q (boundary x) (read x))
  have hp := ParametricPaidHistoryFullPrimary.supported H hL read τ q hq h i
    (index_lt G hm hN r) lo (lo + m)
    (fun x => (neighbor_promises G hm hN r x).1)
    (fun x => (neighbor_promises G hm hN r x).2) c (contains G hm hN r)
  have hp := redecide (e := inferInstance) hp
  dsimp only at hp
  change HasSupportedProfile read primary _ (fun x => primaryCost H G hm hN r x) at hp
  refine redecide (PaidPrimaryPayload.append read primary _ _ _ _ _ hp ?_)
  intro a
  let e : {x // primary x = a} →
      Fiber (fun x => Saturated letter (read x) τ) h i a.1.1.1 :=
    fun x => ⟨x.val, congrArg (fun z => z.1.1.1) x.property⟩
  have H := (ParametricPaidHistory.gated_auxiliary_supported H hL read τ q hq h G hN i
    (index_mem G hm hN r) c a.1.1.1 t).comap e
  convert H using 1 <;> try rfl
  all_goals
    funext x
    rcases x with ⟨x, hx⟩
    subst a
    rfl

end MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation
