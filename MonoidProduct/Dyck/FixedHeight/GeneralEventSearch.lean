import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCachedCorrect
import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCachedCost
import MonoidProduct.Dyck.FixedHeight.EventTwoSearchSpec
import MonoidProduct.Dyck.M2.EligibleSeparatorDefs

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual canonical level-two physical hull finder

A whole-window M₂ product detects absence. Otherwise the first zero prefix is
found by cached shrinking-block queries, and a right-to-left cached search
recovers its last zero suffix. One final physical read supplies the hull sign.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped

/-- Authenticate the source endpoint of a candidate closed hull in one query. -/
noncomputable def generalEventReadHull {n : ℕ} (a b : Fin (n+1)) :
    Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)) :=
  if h : a.val < b.val then
    let i : Fin n := ⟨a.val,by have := b.isLt; omega⟩
    let j : Fin n := ⟨b.val-1,by have := b.isLt; omega⟩
    (M2.readPhysical i).relabel (fun letter => letter.map fun s => (i,j,s))
  else Preparation.pure none

/-- Search backward only after a valid public first-zero-prefix boundary. -/
noncomputable def generalEventFinish {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (b : Fin (n+1)) : Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)) :=
  if h : J.lo < b.val ∧ b.val ≤ J.hi then
    (generalEventCached F true depth J.lo b.val h.1 (h.2.trans hhi) 1).bind fun a =>
      generalEventReadHull a b
  else Preparation.pure none

/-- Actual finite canonical first level-two search, using only unconditional M₂
products, depth-dependent amplification, and the original physical input oracle. -/
noncomputable def generalEventSearch {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ) :
    Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)) :=
  if hJ : J.lo < J.hi then
    (F.block J hhi (depth+2)).bind fun p =>
      if p = DyckNF.zero then
        (generalEventCached F false depth J.lo J.hi hJ hhi 1).bind
          (generalEventFinish F J hhi depth)
      else Preparation.pure none
  else Preparation.pure none

end MonoidProduct.FixedHeight
