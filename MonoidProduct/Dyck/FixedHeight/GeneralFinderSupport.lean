import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysical

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-! # Public all-history support invariants of the general physical finder -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- Public range, eligibility, ordering, and span facts, even on incorrect paths. -/
def PublicHull {n : ℕ} (J : Window) (S : PublicMask) (W : ℕ) (e : SourceHull n) : Prop :=
  e.event.Within J ∧ e.event.start ∈ S.starts ∧ e.event.start ≤ e.event.finish ∧
    e.event.finish+1-e.event.start ≤ W

/-- An authenticated hull always satisfies all public caps. -/
theorem authenticate_public {n : ℕ} (J : Window) (S : PublicMask) (W : ℕ)
    (i : Fin n) (o : Option (SourceHull n)) (e : SourceHull n)
    (he : authenticate J S W i o = some e) : PublicHull J S W e := by
  cases o with
  | none => cases he
  | some f =>
    dsimp only [authenticate] at he
    split_ifs at he with h
    · cases he
      have hi := mem_eligible.mp h.2.2.2
      have hlo := h.2.1.1
      have hhi := h.2.1.2
      have heq : e.event.start = i.val := congrArg Fin.val h.1
      dsimp [pivotWindow] at hlo hhi
      refine ⟨⟨?_, hhi.trans_le (Nat.min_le_left _ _)⟩, ?_, h.2.2.1, ?_⟩
      · omega
      · rw [heq]; exact hi.1
      · omega

/-- A measured pivot inherits the public filter's support invariants. -/
theorem pivot_public {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n)
    (x : Word n) (e : SourceHull n)
    (he : 0 < (pivot B J S hhi W t i).prob x (some e)) : PublicHull J S W e := by
  unfold pivot at he
  split_ifs at he
  · obtain ⟨o, _, ho⟩ := relabel_support _ _ x (some e) he
    exact authenticate_public J S W i o e ho
  · have h := pure_support none (some e) x he
    cases h

/-- Selecting an extremal optional hull retains one of the two actual labels. -/
theorem chooseHull_some {n : ℕ} (right : Bool) (a b : Option (SourceHull n))
    (e : SourceHull n) (he : chooseHull right a b = some e) : a = some e ∨ b = some e := by
  cases a <;> cases b <;> simp only [chooseHull] at he
  · cases he
  · exact Or.inr he
  · exact Or.inl he
  · split_ifs at he <;> first | exact Or.inl he | exact Or.inr he

/-- All measured base-scan hulls satisfy the same public host and span caps. -/
theorem scan_public {q n : ℕ} (B : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (xs : List (Fin n)) (x : Word n) (e : SourceHull n)
    (he : 0 < (scan B right J S hhi W t xs).prob x (some e)) : PublicHull J S W e := by
  induction xs with
  | nil => have h := pure_support none (some e) x he; cases h
  | cons i xs ih =>
    obtain ⟨a, ha, hb⟩ := bind_support _ _ x (some e) he
    obtain ⟨b, hb, hc⟩ := relabel_support _ _ x (some e) hb
    rcases chooseHull_some right a b e hc with h | h
    · rw [h] at ha
      exact pivot_public B J S hhi W t i x e ha
    · rw [h] at hb
      exact ih hb

/-- Every finished crossing candidate satisfies the pivot's public invariants. -/
theorem finishCandidate_public {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (o : Option (SourceHull n)) (x : Word n) (e : SourceHull n)
    (he : 0 < (finishCandidate B J S hhi W t o).prob x (some e)) : PublicHull J S W e := by
  cases o with
  | none => have h := pure_support none (some e) x he; cases h
  | some f => exact pivot_public B J S hhi W t f.1 x e he

/-- The crossing list has public support even for wholly erroneous source searches. -/
theorem crossingList_public {q n : ℕ} (B : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (Ps : List (Preparation (Fin n) LazyLetter (Option (SourceHull n))))
    (x : Word n) (e : SourceHull n)
    (he : 0 < (crossingList B right J S hhi W t Ps).prob x (some e)) : PublicHull J S W e := by
  induction Ps with
  | nil => have h := pure_support none (some e) x he; cases h
  | cons P Ps ih =>
    obtain ⟨source, _, hc⟩ := bind_support _ _ x (some e) he
    obtain ⟨a, ha, hb⟩ := bind_support _ _ x (some e) hc
    obtain ⟨b, hb, hc⟩ := relabel_support _ _ x (some e) hb
    rcases chooseHull_some right a b e hc with h | h
    · rw [h] at ha
      exact finishCandidate_public B J S hhi W t source x e ha
    · rw [h] at hb
      exact ih hb

/-- Enlarging the physical host preserves range while retaining every other cap. -/
theorem PublicHull.mono {n : ℕ} {J H : Window} {S : PublicMask} {W : ℕ}
    {e : SourceHull n} (h : PublicHull H S W e) (hH : H.Within J) : PublicHull J S W e :=
  ⟨⟨hH.1.trans h.1.1, h.1.2.trans_le hH.2⟩, h.2⟩

/-- Every measured finder output remains within the original host, eligible,
ordered and of span at most W, with no volume or correctness assumption. -/
theorem extremal_supported_span {Q G D n : ℕ}
    (B : ∀ q, q ≤ Q → NativeBlockFamily q)
    (F : ∀ q, q ≤ Q → GeneralNativeDetector q G D)
    (q : ℕ) (hq : q ≤ Q) (right : Bool) (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G D b J S)
    (t : ℕ) (x : Word n) (e : SourceHull n)
    (he : 0 < (extremal B F q hq right b W J S hJ hhi hD t).prob x (some e)) :
    PublicHull J S W e := by
  by_cases hk : carrierSize J S = 0
  · rw [extremal, dite_eq_left hk] at he
    have h := pure_support none (some e) x he; cases h
  by_cases hn : J.length ≤ b
  · rw [extremal, dite_eq_right hk, dite_eq_left hn] at he
    exact scan_public (B q hq) right J S hhi W t _ x e he
  · rw [extremal, dite_eq_right hk, dite_eq_right hn] at he
    have hL := firstHalf_within J hJ
    have hR := secondHalf_within J hJ
    obtain ⟨yes, _, hy⟩ := bind_support _ _ x (some e) he
    have hl (h : 0 < (extremal B F q hq right b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1)).prob x (some e)) : PublicHull J S W e :=
      (extremal_supported_span B F q hq right b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1) x e h).mono hL
    have hr (h : 0 < (extremal B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) (t+1)).prob x (some e)) : PublicHull J S W e :=
      (extremal_supported_span B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) (t+1) x e h).mono hR
    cases yes with
    | true => cases right <;> first | exact hl hy | exact hr hy
    | false =>
      obtain ⟨found, hf, ha⟩ := bind_support _ _ x (some e) hy
      cases found with
      | none => cases right <;> first | exact hl ha | exact hr ha
      | some f =>
        have h := pure_support (some f) (some e) x ha
        cases h
        exact crossingList_public (B q hq) right J S hhi W t _ x e hf
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.scale_pos hn).1
  · exact (finderHalf_bounds J hD.scale_pos hn).2.1

end MonoidProduct.FixedHeight.GeneralFinder
