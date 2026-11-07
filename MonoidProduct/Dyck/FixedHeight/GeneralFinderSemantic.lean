import MonoidProduct.Dyck.FixedHeight.GeneralFinderSemanticRoute

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase

/-- Public carrier count decreases when only the physical host is restricted. -/
theorem carrierSize_host_mono {H J : Window} (S : PublicMask) (hH : H.Within J) :
    carrierSize H S ≤ carrierSize J S := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiS,hiH⟩ := Finset.mem_inter.mp hi
  obtain ⟨hlo,hhi⟩ := mem_positions.mp hiH
  exact Finset.mem_inter.mpr ⟨hiS,mem_positions.mpr ⟨hH.1.trans hlo,hhi.trans_le hH.2⟩⟩

/-- Cumulative lower-event volume is monotone in the target level. -/
theorem lowerEventVolume_level_mono (x : ℕ → LazyLetter) (J : Window) (E : Finset ℕ)
    {r q : ℕ} (hr : r ≤ q) : lowerEventVolume x J E r ≤ lowerEventVolume x J E q :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hr)

/-- Every actual eligible target is dominated by the canonical physical finder.
The simultaneous level/length induction covers all lower-level crossing calls. -/
theorem extremalSpec_covers {G D n : ℕ} (q : ℕ) (right : Bool) (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W)
    (hKW : carrierSize J S ≤ W) :
    Covers q right J S x (extremalSpec q right b W J S hJ hhi hD x) := by
  intro h hh
  have hk : carrierSize J S ≠ 0 := Nat.ne_of_gt hh.carrier_pos
  by_cases hn : J.length ≤ b
  · rw [extremalSpec,dite_eq_right hk,dite_eq_left hn]
    exact scanSpec_complete q right J S hhi W x hV hKW h hh
  · have hL := firstHalf_within J hJ
    have hR := secondHalf_within J hJ
    have vl : lowerEventVolume (extendWord x) J.firstHalf S.starts q ≤ W :=
      (lowerEventVolume_restrict hL (Finset.Subset.refl _) q).trans hV
    have vr : lowerEventVolume (extendWord x) J.secondHalf S.starts q ≤ W :=
      (lowerEventVolume_restrict hR (Finset.Subset.refl _) q).trans hV
    have kl := (carrierSize_host_mono S hL).trans hKW
    have kr := (carrierSize_host_mono S hR).trans hKW
    have lc := extremalSpec_covers q right b W J.firstHalf S (firstHalf_ordered J)
      (hL.2.trans hhi) (hD.restrict hL) x vl kl
    have rc := extremalSpec_covers q right b W J.secondHalf S (secondHalf_ordered J hJ)
      (hR.2.trans hhi) (hD.restrict hR) x vr kr
    let R : Fin q → Option (SourceHull n) := fun r =>
      extremalSpec r.val true b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
    have rs : SourceSound q J.firstHalf S x R := fun r z hz =>
      extremalSpec_some_valid r.val true b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x z hz
    have rr : SourceCovers q J.firstHalf S x R := by
      intro r a ha
      exact extremalSpec_covers r.val true b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
        ((lowerEventVolume_level_mono _ _ _ r.isLt.le).trans vl) kl a ha
    have route := route_covers q right J S hhi W x hV hKW R rs rr _ _
      (fun z hz => extremalSpec_some_valid q right b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x z hz)
      (fun z hz => extremalSpec_some_valid q right b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x z hz) lc rc h hh
    rw [extremalSpec,dite_eq_right hk,dite_eq_right hn]
    exact route
termination_by (q,J.length)
decreasing_by
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).1
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).2.1
  · exact Prod.Lex.left _ _ r.isLt

/-- Under the physical volume and carrier cap, NONE means exactly that no
complete eligible event of the requested level exists in the host. -/
theorem extremalSpec_none_iff {G D n : ℕ} (q : ℕ) (right : Bool) (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W) (hKW : carrierSize J S ≤ W) :
    extremalSpec q right b W J S hJ hhi hD x = none ↔ ¬∃ h, EligibleHull q J S x h := by
  constructor
  · intro hn ⟨h,hh⟩
    obtain ⟨z,hz,_⟩ := extremalSpec_covers q right b W J S hJ hhi hD x hV hKW h hh
    rw [hn] at hz
    cases hz
  · intro hn
    cases hz : extremalSpec q right b W J S hJ hhi hD x with
    | none => rfl
    | some z => exact (hn ⟨z.event,extremalSpec_some_valid q right b W J S hJ hhi hD x z hz⟩).elim

/-- A present canonical output is exactly the requested eligible first/last
physical event, with genuine signed hull endpoints. -/
theorem extremalSpec_some_extremal {G D n : ℕ} (q : ℕ) (right : Bool) (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W) (hKW : carrierSize J S ≤ W)
    (z : SourceHull n) (hz : extremalSpec q right b W J S hJ hhi hD x = some z) :
    EligibleHull q J S x z.event ∧ ∀ h, EligibleHull q J S x h → Before right z.event.start h.start := by
  refine ⟨extremalSpec_some_valid q right b W J S hJ hhi hD x z hz,?_⟩
  intro h hh
  obtain ⟨u,hu,hle⟩ := extremalSpec_covers q right b W J S hJ hhi hD x hV hKW h hh
  have he : z = u := Option.some.inj (hz.symm.trans hu)
  exact he ▸ hle

end MonoidProduct.FixedHeight.GeneralFinder
