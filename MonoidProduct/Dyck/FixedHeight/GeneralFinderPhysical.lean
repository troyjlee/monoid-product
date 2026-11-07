import MonoidProduct.Dyck.FixedHeight.GeneralFinderPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-! # Actual nested physical extremal event finder

Physical recursion halves window length. Crossing recursion decreases event
level at the same public spacing scale, and examines all lower-level rightmost
complete sources. The only oracle coordinates are the original physical ones.
-/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- Finish an optional measured crossing start with a fresh authenticated pivot. -/
noncomputable def finishCandidate {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) :
    Option (SourceHull n) → Preparation (Fin n) LazyLetter (Option (SourceHull n))
  | none => Preparation.pure none
  | some e => pivot B J S hhi W t e.1

/-- Canonical finish for the same optional crossing start. -/
noncomputable def finishCandidateSpec (q : ℕ) {n : ℕ}
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) :
    Option (SourceHull n) → Option (SourceHull n)
  | none => none
  | some e => pivotSpec q J S hhi W e.1 x

/-- Execute the finite list of lower-level source searches, freshly authenticate
all present starts at the target level, and retain the requested extremum. -/
noncomputable def crossingList {q n : ℕ} (B : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) :
    List (Preparation (Fin n) LazyLetter (Option (SourceHull n))) →
      Preparation (Fin n) LazyLetter (Option (SourceHull n))
  | [] => Preparation.pure none
  | P::Ps => P.bind fun source =>
      (finishCandidate B J S hhi W t source).bind fun a =>
        (crossingList B right J S hhi W t Ps).relabel (chooseHull right a)

/-- Canonical crossing-list computation in the same public level order. -/
noncomputable def crossingListSpec (q : ℕ) {n : ℕ} (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) :
    List (Option (SourceHull n)) → Option (SourceHull n)
  | [] => none
  | e::es => chooseHull right (finishCandidateSpec q J S hhi W x e)
      (crossingListSpec q right J S hhi W x es)

/-- Height-parametric finite measured finder. A physical split keeps the same
spacing scale; a crossing call lowers height, searching the rightmost complete
source at each lower height. No hidden input-dependent rank is queried. -/
noncomputable def extremal {Q G D n : ℕ}
    (B : ∀ q, q ≤ Q → NativeBlockFamily q)
    (F : ∀ q, q ≤ Q → GeneralNativeDetector q G D)
    (q : ℕ) (hq : q ≤ Q) (right : Bool) (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G D b J S) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  if hk : carrierSize J S = 0 then Preparation.pure none
  else if hn : J.length ≤ b then scan (B q hq) right J S hhi W t (cappedBaseList J S hhi)
  else
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    let left := extremal B F q hq right b W J.firstHalf S (firstHalf_ordered J)
      (hL.2.trans hhi) (hD.restrict hL) (t+1)
    let rightChild := extremal B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
      (hR.2.trans hhi) (hD.restrict hR) (t+1)
    let cross := crossingList (B q hq) right J S hhi W t (List.ofFn fun r : Fin q =>
      extremal B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1))
    let first := if right then rightChild else left
    let last := if right then left else rightChild
    let detect := if right then
      (F q hq).decision J.secondHalf S (hR.2.trans hhi) (hD.restrict hR) W t
      else (F q hq).decision J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t
    detect.bind fun yes => if yes then first else cross.bind fun found =>
      match found with
      | some e => Preparation.pure (some e)
      | none => last
termination_by (q, J.length)
decreasing_by
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).1
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).2.1
  · exact Prod.Lex.left _ _ r.isLt

/-- The canonical specification follows the exact same finite routing and
public caps as the measured finder, including malformed off-promise labels. -/
noncomputable def extremalSpec {G D n : ℕ}
    (q : ℕ) (right : Bool) (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G D b J S)
    (x : Word n) : Option (SourceHull n) :=
  if hk : carrierSize J S = 0 then none
  else if hn : J.length ≤ b then scanSpec q right J S hhi W x (cappedBaseList J S hhi)
  else
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    let left := extremalSpec q right b W J.firstHalf S (firstHalf_ordered J)
      (hL.2.trans hhi) (hD.restrict hL) x
    let rightChild := extremalSpec q right b W J.secondHalf S (secondHalf_ordered J hJ)
      (hR.2.trans hhi) (hD.restrict hR) x
    let cross := crossingListSpec q right J S hhi W x (List.ofFn fun r : Fin q =>
      extremalSpec r.val true b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x)
    let first := if right then rightChild else left
    let last := if right then left else rightChild
    let detected := if right then eventPredicate q J.secondHalf S x
      else eventPredicate q J.firstHalf S x
    if detected then first else cross.or last
termination_by (q, J.length)
decreasing_by
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).1
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).2.1
  · exact Prod.Lex.left _ _ r.isLt

end MonoidProduct.FixedHeight.GeneralFinder
