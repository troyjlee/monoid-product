import MonoidProduct.Dyck.FixedHeight.GeneralFinderSemanticCrossing

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase

/-- A physical half result covers all of that half's eligible events in the
requested start order. -/
def Covers {n : ℕ} (q : ℕ) (right : Bool) (J : Window) (S : PublicMask) (x : Word n)
    (out : Option (SourceHull n)) : Prop :=
  ∀ h, EligibleHull q J S x h → ∃ z, out = some z ∧ Before right z.event.start h.start

/-- Deterministic split routing preserves extremality, using actual lower-level
crossing sources, not a hypothetical event-order oracle. -/
theorem route_covers {n : ℕ} (q : ℕ) (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W) (hKW : carrierSize J S ≤ W)
    (R : Fin q → Option (SourceHull n))
    (hs : SourceSound q J.firstHalf S x R) (hc : SourceCovers q J.firstHalf S x R)
    (l r : Option (SourceHull n))
    (ls : ∀ z, l = some z → EligibleHull q J.firstHalf S x z.event)
    (rs : ∀ z, r = some z → EligibleHull q J.secondHalf S x z.event)
    (lc : Covers q right J.firstHalf S x l) (rc : Covers q right J.secondHalf S x r) :
    Covers q right J S x
      (if (if right then eventPredicate q J.secondHalf S x else eventPredicate q J.firstHalf S x)
      then (if right then r else l)
      else (crossingListSpec q right J S hhi W x (List.ofFn R)).or (if right then l else r)) := by
  intro h hh
  have classify : h.Within J.firstHalf ∨ h.Within J.secondHalf ∨
      (h.start < J.midpoint ∧ J.midpoint ≤ h.finish) := by
    by_cases ha : h.start < J.midpoint
    · by_cases hb : h.finish < J.midpoint
      · exact Or.inl ⟨hh.2.1.1,hb⟩
      · exact Or.inr (Or.inr ⟨ha,by simp only [Window.firstHalf, Window.secondHalf] at *; omega⟩)
    · exact Or.inr (Or.inl ⟨by simp only [Window.firstHalf, Window.secondHalf] at *; omega,hh.2.1.2⟩)
  cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at lc rc ⊢
  · by_cases hd : eventPredicate q J.firstHalf S x = true
    · simp only [hd,↓reduceIte]
      rcases classify with hL | hR | hcross
      · exact lc h ⟨hh.1,hL,hh.2.2⟩
      · obtain ⟨a,ha⟩ := (eventPredicate_iff q _ _ _).mp hd
        obtain ⟨z,hz,_⟩ := lc a ha
        have hv := ls z hz
        exact ⟨z,hz,by dsimp [Before]; have := (event_start_le_finish hv.1).trans_lt hv.2.1.2; have := hR.1; simp only [Window.firstHalf, Window.secondHalf] at *; omega⟩
      · obtain ⟨a,ha⟩ := (eventPredicate_iff q _ _ _).mp hd
        obtain ⟨z,hz,_⟩ := lc a ha
        have hv := ls z hz
        refine ⟨z,hz,?_⟩
        dsimp [Before]
        by_contra hn
        have hf := event_finish_strictMono hh.1 hv.1 (by simp only [Window.firstHalf, Window.secondHalf] at *; omega)
        have := hv.2.1.2
        dsimp [Window.firstHalf] at this
        simp only [Window.firstHalf, Window.secondHalf] at *; omega
    · simp only [hd,↓reduceIte]
      have notL : ¬h.Within J.firstHalf := fun hL => hd
        ((eventPredicate_iff q _ _ _).mpr ⟨h,hh.1,hL,hh.2.2⟩)
      cases hz : crossingListSpec q false J S hhi W x (List.ofFn R) with
      | none =>
        simp only [Option.or]
        rcases classify with hL | hR | hcross
        · exact (notL hL).elim
        · exact rc h ⟨hh.1,hR,hh.2.2⟩
        · obtain ⟨z,hz',_⟩ := crossing_covers q false J S hhi W x hV hKW R hs hc h hh hcross.1 hcross.2
          rw [hz] at hz'; cases hz'
      | some z =>
        simp only [Option.or]
        rcases classify with hL | hR | hcross
        · exact (notL hL).elim
        · exact ⟨z,rfl,by dsimp [Before]; have := crossing_start_left q false J S hhi W x R hs z hz; have := hR.1; simp only [Window.firstHalf, Window.secondHalf] at *; omega⟩
        · obtain ⟨u,hu,hle⟩ := crossing_covers q false J S hhi W x hV hKW R hs hc h hh hcross.1 hcross.2
          have he : z = u := Option.some.inj (hz.symm.trans hu)
          exact ⟨z,rfl,he ▸ hle⟩
  · by_cases hd : eventPredicate q J.secondHalf S x = true
    · simp only [hd,↓reduceIte]
      rcases classify with hL | hR | hcross
      · obtain ⟨a,ha⟩ := (eventPredicate_iff q _ _ _).mp hd
        obtain ⟨z,hz,_⟩ := rc a ha
        have hv := rs z hz
        exact ⟨z,hz,by dsimp [Before]; have := (event_start_le_finish hh.1).trans_lt hL.2; have := hv.2.1.1; simp only [Window.firstHalf, Window.secondHalf] at *; omega⟩
      · exact rc h ⟨hh.1,hR,hh.2.2⟩
      · obtain ⟨a,ha⟩ := (eventPredicate_iff q _ _ _).mp hd
        obtain ⟨z,hz,_⟩ := rc a ha
        have hv := rs z hz
        exact ⟨z,hz,by dsimp [Before]; have := hv.2.1.1; simp only [Window.firstHalf, Window.secondHalf] at *; omega⟩
    · simp only [hd,↓reduceIte]
      have notR : ¬h.Within J.secondHalf := fun hR => hd
        ((eventPredicate_iff q _ _ _).mpr ⟨h,hh.1,hR,hh.2.2⟩)
      cases hz : crossingListSpec q true J S hhi W x (List.ofFn R) with
      | none =>
        simp only [Option.or]
        rcases classify with hL | hR | hcross
        · exact lc h ⟨hh.1,hL,hh.2.2⟩
        · exact (notR hR).elim
        · obtain ⟨z,hz',_⟩ := crossing_covers q true J S hhi W x hV hKW R hs hc h hh hcross.1 hcross.2
          rw [hz] at hz'; cases hz'
      | some z =>
        simp only [Option.or]
        rcases classify with hL | hR | hcross
        · exact ⟨z,rfl,crossing_right_dominates_left q J S hhi W x R hc z hz h ⟨hh.1,hL,hh.2.2⟩⟩
        · exact (notR hR).elim
        · obtain ⟨u,hu,hle⟩ := crossing_covers q true J S hhi W x hV hKW R hs hc h hh hcross.1 hcross.2
          have he : z = u := Option.some.inj (hz.symm.trans hu)
          exact ⟨z,rfl,he ▸ hle⟩

end MonoidProduct.FixedHeight.GeneralFinder
