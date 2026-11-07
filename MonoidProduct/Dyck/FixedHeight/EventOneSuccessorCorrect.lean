import MonoidProduct.Dyck.FixedHeight.EventOneSuccessor

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # True capped successor semantics and explicit host-END certification -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.propDecidable

/-- A true eligible source passes the public range guard on the single U₂ volume event. -/
theorem eventOneSuccessorGuard_of_source {n : ℕ} {J : Window} {S : PublicMask} {W : ℕ}
    {e : SourceHull n} {x : M2Word n} (he : IsEvent (extendWord x) 1 e.event)
    (heJ : e.event.Within J) (heE : e.event.start ∈ S.starts)
    (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) :
    eventOneSuccessorGuard J S W e := by
  have horder := event_start_le_finish he
  have hspan := (event_hull_span_le_volume he heJ heE).trans
    ((eventVolume_le_lower_succ (extendWord x) J S.starts 1).trans hV)
  exact ⟨mem_eligible.mpr ⟨heE,heJ.1,horder.trans_lt heJ.2⟩,horder,
    lt_min heJ.2 (by omega), by omega⟩

/-- If the capped successor search has no complete event, the volume allowance
forces its endpoint to be the actual host endpoint. No truncated NONE becomes END. -/
theorem capped_no_event_reaches_host {x : ℕ → LazyLetter} {J : Window} {E : Finset ℕ}
    {q W : ℕ} {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J)
    (heE : e.start ∈ E) (hV : lowerEventVolume x J E (q + 1) ≤ W)
    (hnone : ∀ f, IsEvent x q f → ¬f.Within (cappedSuccessorWindow J W e.start)) :
    (cappedSuccessorWindow J W e.start).hi = J.hi := by
  let H := cappedSuccessorWindow J W e.start
  have hle : H.hi ≤ J.hi := Nat.min_le_left _ _
  by_contra hne
  change H.hi ≠ J.hi at hne
  have hlt : H.hi < J.hi := by omega
  have hcap : H.hi = e.start + W := by dsimp [H,cappedSuccessorWindow] at *; omega
  have hsub : Finset.Icc e.start H.hi ⊆ eventOutgoingCells x J q e.start := by
    intro z hz
    obtain ⟨hez,hzH⟩ := Finset.mem_Icc.mp hz
    refine mem_eventOutgoingCells.mpr ⟨hez,hzH.trans_lt hlt,?_⟩
    intro f hf hef
    have hfinish : H.hi ≤ f.finish := by
      by_contra hn
      apply hnone f hf
      change H.lo ≤ f.start ∧ f.finish < H.hi
      exact ⟨by dsimp [H,cappedSuccessorWindow]; omega, by omega⟩
    exact hzH.trans hfinish
  have hc := (Finset.card_le_card hsub).trans (eventOutgoingCells_card_le_volume he heJ heE)
  have hvol := (eventVolume_le_lower_succ x J E q).trans hV
  rw [Nat.card_Icc,hcap] at hc
  omega

/-- A canonical whole-window search produces only NONE or a genuine signed pair. -/
theorem eventOneSearchSpec_cases {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (x : M2Word n) :
    eventOneSearchSpec J hJ hhi x = .zero ∨
      ∃ i j b, eventOneSearchSpec J hJ hhi x = .pair i j b := by
  have h := cappedFinderSpec_sound 1 (2 * J.length) J (denseMask J) hJ hhi
    (denseMask_density J) x
  change eventOneSearchSpec J hJ hhi x = .zero ∨
    ((eventOneSearchSpec J hJ hhi x).isPair = true ∧ _) at h
  rcases h with h | ⟨h,_⟩
  · exact Or.inl h
  · right
    cases ho : eventOneSearchSpec J hJ hhi x with
    | pair i j b => exact ⟨i,j,b,rfl⟩
    | split i j => simp [ho,EligibleLabel.isPair] at h
    | zero => simp [ho,EligibleLabel.isPair] at h
    | fail => simp [ho,EligibleLabel.isPair] at h

/-- A first complete event after the source start is its genuine consecutive
source-event successor, even when their closed hulls overlap. -/
theorem eventOneSearchSpec_successor {n : ℕ} {J : Window} {S : PublicMask} {W : ℕ}
    {e : SourceHull n} {x : M2Word n} (hhi : J.hi ≤ n)
    (hg : eventOneSuccessorGuard J S W e) (he : IsEvent (extendWord x) 1 e.event)
    (i j : Fin n) (b : Bool)
    (hp : eventOneSearchSpec (cappedSuccessorWindow J W e.event.start)
      (eventOneSuccessor_ordered hg) (cappedSuccessorWindow_hi J hhi W e.event.start) x =
        .pair i j b) :
    SourcePairValid 1 J S x e (i,j,b) := by
  obtain ⟨hf,hfH,hfirst⟩ := eventOneSearchSpec_pair _ _ _ x i j b hp
  have heJ : e.event.Within J :=
    ⟨(mem_eligible.mp hg.1).2.1,(lt_min_iff.mp hg.2.2.1).1⟩
  have hstart : e.event.start < i.val := by
    have hh := hfH.1
    dsimp [cappedSuccessorWindow] at hh
    omega
  refine ⟨(mem_eligible.mp hg.1).1,heJ,?_,he,hf,hstart,?_⟩
  · exact ⟨heJ.1.trans hstart.le, hfH.2.trans_le (Nat.min_le_left _ _)⟩
  · intro g hge heg hgf
    have hfinish := event_finish_strictMono hge hf hgf
    have hwithin : g.Within (cappedSuccessorWindow J W e.event.start) :=
      ⟨by dsimp [cappedSuccessorWindow]; omega, hfinish.trans hfH.2⟩
    have hh := hfirst g hge hwithin
    change g.start < i.val at hgf
    omega

/-- A true eligible source and the one U₂ allowance make the canonical classified
output exactly valid. A capped absence is upgraded only after proving the actual END. -/
theorem eventOneSuccessorSpec_valid {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : M2Word n)
    (he : IsEvent (extendWord x) 1 e.event) (heJ : e.event.Within J)
    (heE : e.event.start ∈ S.starts) (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) :
    (eventOneSuccessorSpec J S hhi W e x).Valid 1 J S x := by
  have hg := eventOneSuccessorGuard_of_source he heJ heE hV
  let H := cappedSuccessorWindow J W e.event.start
  let hH := eventOneSuccessor_ordered hg
  let hn := cappedSuccessorWindow_hi J hhi W e.event.start
  rw [eventOneSuccessorSpec,dite_eq_left hg]
  rcases eventOneSearchSpec_cases H hH hn x with hz | ⟨i,j,b,hp⟩
  · have hnone := (eventOneSearchSpec_zero H hH hn x).mp hz
    have hfull := capped_no_event_reaches_host he heJ heE hV hnone
    have hlast : IsLastEvent (extendWord x) J 1 e.event := by
      refine ⟨he,heJ,?_⟩
      intro f hf hfJ hef
      exact hnone f hf ⟨by dsimp [H,cappedSuccessorWindow]; omega, by rw [hfull]; exact hfJ.2⟩
    change (classifyEventOneSuccessor J S W e (eventOneSearchSpec H hH hn x)).Valid 1 J S x
    rw [hz]
    simpa only [classifyEventOneSuccessor,ite_eq_left hg,ite_eq_left hfull]
      using (show (EligibleLiftOutput.endEvent e).Valid 1 J S x from ⟨heE,hlast⟩)
  · have hv := eventOneSearchSpec_successor hhi hg he i j b hp
    have hh := eventOneSearchSpec_pair H hH hn x i j b hp
    have hguard : (SourceHull.event (i,j,b)).start ≤ (SourceHull.event (i,j,b)).finish ∧
        (SourceHull.event (i,j,b)).Within H := ⟨event_start_le_finish hh.1,hh.2.1⟩
    change (classifyEventOneSuccessor J S W e (eventOneSearchSpec H hH hn x)).Valid 1 J S x
    rw [hp]
    simp only [classifyEventOneSuccessor,ite_eq_left hg]
    rw [ite_eq_left hguard]
    split_ifs with hs
    · exact ⟨hv,hs⟩
    · exact ⟨hv,hs⟩

/-- The actual finite preparation outputs a valid lift label with the single
whole-window search's accuracy on the promised true-source volume event. -/
theorem eventOneSuccessor_valid_probability {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n)
    (he : IsEvent (extendWord x) 1 e.event) (heJ : e.event.Within J)
    (heE : e.event.start ∈ S.starts) (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) :
    1 - 6 * (1 / 4 : ℝ)^t ≤
      ∑ p, if p.Valid 1 J S x then (eventOneSuccessor J S hhi W t e).prob x p else 0 := by
  apply (eventOneSuccessor_correct J S hhi W t e x).trans
  apply le_trans _ (Finset.single_le_sum (f := fun p =>
    if p.Valid 1 J S x then (eventOneSuccessor J S hhi W t e).prob x p else 0)
    (fun p _ => by
      split_ifs
      · exact Preparation.prob_nonneg _ _ _
      · exact le_refl _)
    (Finset.mem_univ (eventOneSuccessorSpec J S hhi W e x)))
  rw [ite_eq_left (eventOneSuccessorSpec_valid J S hhi W e x he heJ heE hV)]

/-- Public classification retains the exact supplied source on every nonfailure path. -/
theorem classifyEventOneSuccessor_source {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (e : SourceHull n) (o : EligibleLabel n) :
    classifyEventOneSuccessor J S W e o = .fail ∨
    classifyEventOneSuccessor J S W e o = .endEvent e ∨
    ∃ f, classifyEventOneSuccessor J S W e o = .pair e f ∨
      classifyEventOneSuccessor J S W e o = .split e f := by
  unfold classifyEventOneSuccessor
  by_cases hg : eventOneSuccessorGuard J S W e
  · rw [ite_eq_left hg]
    cases o <;> dsimp only
    · split_ifs <;> simp
    · simp
    · split_ifs <;> simp
    · simp
  · simp [hg]

/-- Canonical successor labels retain the exact source, rather than just its sign. -/
theorem eventOneSuccessorSpec_source {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : M2Word n) :
    eventOneSuccessorSpec J S hhi W e x = .fail ∨
    eventOneSuccessorSpec J S hhi W e x = .endEvent e ∨
    ∃ f, eventOneSuccessorSpec J S hhi W e x = .pair e f ∨
      eventOneSuccessorSpec J S hhi W e x = .split e f := by
  unfold eventOneSuccessorSpec
  split_ifs
  · exact classifyEventOneSuccessor_source J S W e _
  · exact Or.inl rfl

/-- Nonempty valid lift labels remain valid when eligible starts are enlarged.
In particular, thinning never changes a valid successor's physical adjacency. -/
theorem EligibleLiftOutput.Valid.mono_starts {n q : ℕ} {J : Window}
    {S T : PublicMask} {x : M2Word n} {p : EligibleLiftOutput n}
    (hST : S.starts ⊆ T.starts) (hne : p ≠ .empty) (hv : p.Valid q J S x) :
    p.Valid q J T x := by
  cases p with
  | fail => exact hv.elim
  | empty => exact (hne rfl).elim
  | pair e f => exact ⟨⟨hST hv.1.1,hv.1.2⟩,hv.2⟩
  | split e f => exact ⟨⟨hST hv.1.1,hv.1.2⟩,hv.2⟩
  | endEvent e => exact ⟨hST hv.1,hv.2⟩

/-- The successor never asserts EMPTY, including on erroneous preparation paths. -/
theorem classifyEventOneSuccessor_ne_empty {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (e : SourceHull n) (o : EligibleLabel n) :
    classifyEventOneSuccessor J S W e o ≠ .empty := by
  rcases classifyEventOneSuccessor_source J S W e o with h | h | ⟨f,h | h⟩ <;> rw [h] <;> simp

/-- The canonical output is valid for the original starts after a selected-mask search. -/
theorem eventOneSuccessorSpec_valid_original {n : ℕ} (J : Window) (S T : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : M2Word n)
    (hST : S.starts ⊆ T.starts) (he : IsEvent (extendWord x) 1 e.event)
    (heJ : e.event.Within J) (heE : e.event.start ∈ S.starts)
    (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) :
    (eventOneSuccessorSpec J S hhi W e x).Valid 1 J T x := by
  apply (eventOneSuccessorSpec_valid J S hhi W e x he heJ heE hV).mono_starts hST
  rcases eventOneSuccessorSpec_source J S hhi W e x with h | h | ⟨f,h | h⟩ <;> rw [h] <;> simp

end MonoidProduct.FixedHeight
