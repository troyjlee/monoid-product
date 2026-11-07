import MonoidProduct.Dyck.FixedHeight.GeneralFinderSemanticSound

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase

/-- Lower-level recursive results have their true local eligible semantics. -/
def SourceSound {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : Word n)
    (R : Fin q → Option (SourceHull n)) : Prop :=
  ∀ r z, R r = some z → EligibleHull r.val J S x z.event

/-- Lower-level recursive results dominate every eligible local source. -/
def SourceCovers {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : Word n)
    (R : Fin q → Option (SourceHull n)) : Prop :=
  ∀ r h, EligibleHull r.val J S x h → ∃ z, R r = some z ∧ h.start ≤ z.event.start

/-- Every crossing target is covered by an authenticated lower-level extremal source. -/
theorem crossing_covers {n : ℕ} (q : ℕ) (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W) (hKW : carrierSize J S ≤ W)
    (R : Fin q → Option (SourceHull n))
    (hs : SourceSound q J.firstHalf S x R) (hc : SourceCovers q J.firstHalf S x R)
    (h : SignedEvent) (hh : EligibleHull q J S x h)
    (hstart : h.start < J.midpoint) (hfinish : J.midpoint ≤ h.finish) :
    ∃ z, crossingListSpec q right J S hhi W x (List.ofFn R) = some z ∧
      Before right z.event.start h.start := by
  obtain ⟨r,hr,e,he,heh⟩ := general_crossing_rightmost_anchor hh.1 hh.2.1 hh.2.2 hstart hfinish
  let rr : Fin q := ⟨r,hr⟩
  obtain ⟨a,ha,hea⟩ := hc rr e ⟨he.1,he.2.1,he.2.2.1⟩
  have hav := hs rr a ha
  have hae := he.2.2.2 a.event hav.1 hav.2.1 hav.2.2
  have hstarta : h.start = a.1.val := by dsimp [SourceHull.event] at hea hae; omega
  obtain ⟨u,hu,huh⟩ := pivotSpec_complete q J S hhi W a.1 x hV hKW h hh hstarta
  have hm : some a ∈ List.ofFn R := List.mem_ofFn.mpr ⟨rr,ha⟩
  simpa only [huh] using crossingListSpec_covers q right J S hhi W x _ a hm u hu

/-- Crossing candidate starts are always physically left of the split. -/
theorem crossing_start_left {n : ℕ} (q : ℕ) (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) (R : Fin q → Option (SourceHull n))
    (hs : SourceSound q J.firstHalf S x R) (z : SourceHull n)
    (hz : crossingListSpec q right J S hhi W x (List.ofFn R) = some z) :
    z.event.start < J.midpoint := by
  obtain ⟨a,ha,hp⟩ := crossingListSpec_some q right J S hhi W x _ z hz
  obtain ⟨r,hr⟩ := List.mem_ofFn.mp ha
  have hv := hs r a hr
  have he := (pivotSpec_some_valid q J S hhi W a.1 x z hp).2
  have hm := (event_start_le_finish hv.1).trans_lt hv.2.1.2
  rw [he]
  exact hm

/-- A rightmost-source pivot dominates every complete target wholly in the left
half, since each such target has a lower-level source at its own start. -/
theorem crossing_right_dominates_left {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) (R : Fin q → Option (SourceHull n))
    (hc : SourceCovers q J.firstHalf S x R) (z : SourceHull n)
    (hz : crossingListSpec q true J S hhi W x (List.ofFn R) = some z)
    (h : SignedEvent) (hh : EligibleHull q J.firstHalf S x h) : h.start ≤ z.event.start := by
  obtain ⟨a,ha,hp⟩ := crossingListSpec_some q true J S hhi W x _ z hz
  obtain ⟨r,hr⟩ := List.mem_ofFn.mp ha
  obtain ⟨e,he,hes,hef⟩ := event_lower_at_start hh.1 r.isLt.le
  have heJ : e.Within J.firstHalf := ⟨hes ▸ hh.2.1.1,hef.trans_lt hh.2.1.2⟩
  obtain ⟨u,hu,heu⟩ := hc r e ⟨he,heJ,hes ▸ hh.2.2⟩
  have hua : u = a := Option.some.inj (hu.symm.trans hr)
  have hez := (pivotSpec_some_valid q J S hhi W a.1 x z hp).2
  rw [hez]
  simpa only [hua,hes,SourceHull.event] using heu

end MonoidProduct.FixedHeight.GeneralFinder
