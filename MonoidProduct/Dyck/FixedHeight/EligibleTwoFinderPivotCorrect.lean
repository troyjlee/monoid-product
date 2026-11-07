import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact eligible E₂ semantics of the capped physical pivot -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Consecutive successors are unique by physical start order at every level. -/
theorem consecutive_next_unique {x : ℕ → LazyLetter} {q : ℕ} {e f g : SignedEvent}
    (hf : ConsecutiveEvent x q e f) (hg : ConsecutiveEvent x q e g) : f = g := by
  apply event_start_injective hf.2.1 hg.2.1
  exact le_antisymm (hf.no_between hg.2.1 hg.2.2.1)
    (hg.no_between hf.2.1 hf.2.2.1)

/-- Interpreting a valid equal-sign source pair gives a true eligible target
hull on the original physical input. No source interval is flattened. -/
theorem targetHull_valid {n : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {o : EligibleLiftOutput n} {h : SourceHull n} (hv : o.Valid 1 J S x)
    (hh : targetHull o = some h) :
    IsEvent (extendWord x) 2 h.event ∧ h.event.Within J ∧ h.event.start ∈ S.starts := by
  cases o with
  | fail | empty | split e f | endEvent e => simp [targetHull] at hh
  | pair e f =>
      cases hh
      exact ⟨⟨e.event, f.event, hv.1.2.2.2, hv.2, rfl⟩,
        ⟨hv.1.2.1.1, hv.1.2.2.1.2⟩, hv.1.1⟩

/-- The canonical first source hull has exactly the queried physical start
and remains a genuine level-one event independently of the volume allowance. -/
theorem sourceSpec_valid {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (i : Fin n) (x : M2Word n) (a b : Fin n) (sign : Bool)
    (hp : cappedAfterPivotSpec J S hhi W i x = .pair a b sign) :
    IsEvent (extendWord x) 1 (SourceHull.event (a,b,sign)) ∧
      (SourceHull.event (a,b,sign)).Within J ∧ a.val ∈ S.starts ∧ a = i := by
  have hv := cappedAfterPivotSpec_pair_valid J S hhi W i x
    (by rw [hp]; rfl)
  rw [hp] at hv
  exact ⟨isEvent_one_iff.mpr ⟨hv.2.2.1,
      by simpa only [SourceHull.event, extendWord_fin] using hv.2.2.2.1,
      by simpa only [SourceHull.event, extendWord_fin] using hv.2.2.2.2⟩,
    ⟨(mem_eligible.mp hv.1).2.1, (mem_positions.mp hv.2.1).2⟩,
    (mem_eligible.mp hv.1).1, cappedAfterPivotSpec_pair_start J S hhi W i a b sign x hp⟩

/-- On the one public U₂ promise every canonical returned target is a true
eligible level-two hull starting at the explicitly supplied address. -/
theorem pivotSpec_some_valid {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (i : Fin n) (x : M2Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) (h : SourceHull n)
    (hp : pivotSpec J S hhi W i x = some h) :
    IsEvent (extendWord x) 2 h.event ∧ h.event.Within J ∧
      h.event.start ∈ S.starts ∧ h.event.start = i.val := by
  cases ho : cappedAfterPivotSpec J S hhi W i x with
  | split a b | zero | fail => simp [pivotSpec, ho, afterSourceSpec] at hp
  | pair a b sign =>
      obtain ⟨he, heJ, heE, hai⟩ := sourceSpec_valid J S hhi W i x a b sign ho
      have hv := eventOneSuccessorSpec_valid J S hhi W (a,b,sign) x he heJ heE hV
      simp only [pivotSpec, ho, afterSourceSpec] at hp
      obtain ⟨hh, hhJ, hhE⟩ := targetHull_valid hv hp
      refine ⟨hh, hhJ, hhE, ?_⟩
      rcases eventOneSuccessorSpec_source J S hhi W (a,b,sign) x with
        hf | hend | ⟨f, hpair | hsplit⟩
      · rw [hf] at hp; simp [targetHull] at hp
      · rw [hend] at hp; simp [targetHull] at hp
      · rw [hpair] at hp
        cases hp
        simpa only [SourceHull.event] using congrArg Fin.val hai
      · rw [hsplit] at hp; simp [targetHull] at hp

/-- A genuine equal-sign next source forces the canonical successor routine
to return a pair, rather than a truncated NONE, opposite split, or END. -/
theorem successorSpec_pair_of_next {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (e : SourceHull n) (f : SignedEvent)
    (hef : ConsecutiveEvent (extendWord x) 1 e.event f) (heJ : e.event.Within J)
    (hfJ : f.Within J) (heE : e.event.start ∈ S.starts) (hs : e.event.sign = f.sign)
    (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) :
    ∃ g, eventOneSuccessorSpec J S hhi W e x = .pair e g := by
  have hv := eventOneSuccessorSpec_valid J S hhi W e x hef.1 heJ heE hV
  rcases eventOneSuccessorSpec_source J S hhi W e x with h | h | ⟨g, h | h⟩
  · rw [h] at hv; exact hv.elim
  · rw [h] at hv
    exact (hv.2.2.2 f hef.2.1 hfJ hef.2.2.1).elim
  · exact ⟨g, h⟩
  · rw [h] at hv
    have heq := consecutive_next_unique hef hv.1.2.2.2
    exact (hv.2 (hs.trans (congrArg SignedEvent.sign heq))).elim

/-- The first source of a true eligible level-two hull is found by the lower
physical pivot, and its actual same-sign successor supplies the target hull. -/
theorem pivotSpec_complete {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (i : Fin n) (x : M2Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts 2 ≤ W) (h : SignedEvent)
    (hh : IsEvent (extendWord x) 2 h) (hhJ : h.Within J)
    (hhE : h.start ∈ S.starts) (hhi' : h.start = i.val) :
    ∃ z, pivotSpec J S hhi W i x = some z ∧ z.event = h := by
  obtain ⟨e, f, hef, hs, rfl⟩ := hh
  have heJ : e.Within J := ⟨hhJ.1, (event_finish_strictMono hef.1 hef.2.1 hef.2.2.1).trans hhJ.2⟩
  have hfJ : f.Within J := ⟨hhJ.1.trans hef.2.2.1.le, hhJ.2⟩
  have hei : e.start = i.val := hhi'
  let j : Fin n := ⟨e.finish, heJ.2.trans_le hhi⟩
  have h0 : localClosedVolume x J S ≤ W := by
    change closedVolume (extendWord x) J S.starts ≤ W
    rw [← eventVolume_zero]
    have hsum : eventVolume (extendWord x) J S.starts 0 +
        eventVolume (extendWord x) J S.starts 1 ≤ W := by
      simpa only [lowerEventVolume, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add] using hV
    omega
  have he1 := isEvent_one_iff.mp hef.1
  have hiE : i.val ∈ eligible J S.starts := mem_eligible.mpr
    ⟨by simpa only [SignedEvent.hull, hei] using hhE,
      by simpa only [hei] using heJ.1,
      by simpa only [hei] using (event_start_le_finish hef.1).trans_lt heJ.2⟩
  have hreset := cappedAfterPivotSpec_of_reset J S hhi W x i j hiE
    (mem_positions.mpr ⟨heJ.1.trans (event_start_le_finish hef.1), heJ.2⟩)
    (by simpa only [j, ← hei] using he1.1)
    (by have hsign := he1.2.1.trans he1.2.2.symm
        simpa only [hei, ← extendWord_fin x i, ← extendWord_fin x j, j] using hsign) h0
  cases ho : cappedAfterPivotSpec J S hhi W i x with
  | split a b | zero | fail => simp [ho, EligibleLabel.isPair] at hreset
  | pair a b sign =>
      obtain ⟨ha, haJ, haE, hai⟩ := sourceSpec_valid J S hhi W i x a b sign ho
      have hea : (SourceHull.event (a,b,sign)) = e :=
        event_start_injective ha hef.1 (by simp only [SourceHull.event, hai, hei])
      obtain ⟨g, hg⟩ := successorSpec_pair_of_next J S hhi W x (a,b,sign) f
        (by simpa only [hea] using hef) haJ hfJ haE (by simpa only [hea] using hs) hV
      let z : SourceHull n := (a,g.2.1,sign)
      have hz : pivotSpec J S hhi W i x = some z := by
        simp only [pivotSpec, ho, afterSourceSpec, hg, targetHull, z]
      have hzv := pivotSpec_some_valid J S hhi W i x hV z hz
      refine ⟨z, hz, event_start_injective hzv.1 ⟨e, f, hef, hs, rfl⟩ ?_⟩
      exact hzv.2.2.2.trans hei.symm

end MonoidProduct.FixedHeight.EligibleTwoFinder
