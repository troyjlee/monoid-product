import MonoidProduct.Dyck.FixedHeight.GeneralFinderSemanticPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase

/-- A canonical scan result is one of its authenticated physical pivots. -/
theorem scanSpec_some (q : ℕ) {n : ℕ} (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) (xs : List (Fin n)) (z : SourceHull n)
    (hz : scanSpec q right J S hhi W x xs = some z) :
    ∃ i ∈ xs, pivotSpec q J S hhi W i x = some z := by
  induction xs with
  | nil => cases hz
  | cons i xs ih =>
    rcases chooseHull_some right hz with hi | hx
    · exact ⟨i,List.mem_cons_self,hi⟩
    · obtain ⟨j,hj,hp⟩ := ih hx
      exact ⟨j,List.mem_cons_of_mem _ hj,hp⟩

/-- Every successful physical pivot is dominated by the canonical scan extremum. -/
theorem scanSpec_covers (q : ℕ) {n : ℕ} (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) (xs : List (Fin n)) (i : Fin n)
    (hi : i ∈ xs) (a : SourceHull n) (ha : pivotSpec q J S hhi W i x = some a) :
    ∃ z, scanSpec q right J S hhi W x xs = some z ∧ Before right z.event.start a.event.start := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa only [scanSpec,ha] using chooseHull_left right a (scanSpec q right J S hhi W x xs)
    · obtain ⟨u,hu,hle⟩ := ih hi
      obtain ⟨z,hz,hzu⟩ := chooseHull_right right (pivotSpec q J S hhi W j x) u
      exact ⟨z,by simpa only [scanSpec,hu] using hz,hzu.trans hle⟩

/-- A crossing-list result came from an actual listed source and target pivot. -/
theorem crossingListSpec_some (q : ℕ) {n : ℕ} (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) (xs : List (Option (SourceHull n))) (z : SourceHull n)
    (hz : crossingListSpec q right J S hhi W x xs = some z) :
    ∃ a, some a ∈ xs ∧ pivotSpec q J S hhi W a.1 x = some z := by
  induction xs with
  | nil => cases hz
  | cons a xs ih =>
    rcases chooseHull_some right hz with ha | hx
    · cases a with
      | none => cases ha
      | some a => exact ⟨a,List.mem_cons_self,ha⟩
    · obtain ⟨a,ha,hp⟩ := ih hx
      exact ⟨a,List.mem_cons_of_mem _ ha,hp⟩

/-- Each authenticated source in the list is dominated by its selected extremum. -/
theorem crossingListSpec_covers (q : ℕ) {n : ℕ} (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) (xs : List (Option (SourceHull n)))
    (a : SourceHull n) (ha : some a ∈ xs) (u : SourceHull n)
    (hu : pivotSpec q J S hhi W a.1 x = some u) :
    ∃ z, crossingListSpec q right J S hhi W x xs = some z ∧ Before right z.event.start u.event.start := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with hb | ha
    · subst b
      simpa only [crossingListSpec,finishCandidateSpec,hu] using
        chooseHull_left right u (crossingListSpec q right J S hhi W x xs)
    · obtain ⟨v,hv,hvu⟩ := ih ha
      obtain ⟨z,hz,hzv⟩ := chooseHull_right right (finishCandidateSpec q J S hhi W x b) v
      exact ⟨z,by simpa only [crossingListSpec,hv] using hz,hzv.trans hvu⟩

/-- A complete eligible event supplies a physical source point in the base scan. -/
theorem scanSpec_complete (q : ℕ) {n : ℕ} (right : Bool) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W)
    (hKW : carrierSize J S ≤ W) (h : SignedEvent) (hh : EligibleHull q J S x h) :
    ∃ z, scanSpec q right J S hhi W x (cappedBaseList J S hhi) = some z ∧
      Before right z.event.start h.start := by
  let i : Fin n := ⟨h.start,(event_start_le_finish hh.1).trans_lt hh.2.1.2 |>.trans_le hhi⟩
  obtain ⟨a,ha,he⟩ := pivotSpec_complete q J S hhi W i x hV hKW h hh rfl
  have hi := mem_cappedBaseList J S hhi i (mem_eligible.mpr
    ⟨hh.2.2,hh.2.1.1,(event_start_le_finish hh.1).trans_lt hh.2.1.2⟩)
  simpa only [he] using scanSpec_covers q right J S hhi W x _ i hi a ha

/-- Event positivity is exactly existence of a complete eligible hull. -/
theorem eventPredicate_iff (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask) (x : Word n) :
    eventPredicate q J S x = true ↔ ∃ h, EligibleHull q J S x h := by
  rw [eventPredicate_true]
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
    obtain ⟨hi,h,hh,he,hhJ⟩ := mem_eligibleEventStarts.mp hi
    exact ⟨h,hh,hhJ,he ▸ hi⟩
  · rintro ⟨h,hh,hhJ,hhE⟩
    exact Finset.card_pos.mpr ⟨h.start,mem_eligibleEventStarts.mpr ⟨hhE,h,hh,rfl,hhJ⟩⟩

/-- An eligible hull guarantees at least one physical carrier position. -/
theorem EligibleHull.carrier_pos {q n : ℕ} {J : Window} {S : PublicMask} {x : Word n}
    {h : SignedEvent} (hh : EligibleHull q J S x h) : 0 < carrierSize J S :=
  Finset.card_pos.mpr ⟨h.start,Finset.mem_inter.mpr ⟨S.subset hh.2.2,
    mem_positions.mpr ⟨hh.2.1.1,(event_start_le_finish hh.1).trans_lt hh.2.1.2⟩⟩⟩

/-- Enlarging only the host preserves eligible physical hull semantics. -/
theorem EligibleHull.host_mono {q n : ℕ} {H J : Window} {S : PublicMask} {x : Word n}
    {h : SignedEvent} (hh : EligibleHull q H S x h) (hH : H.Within J) :
    EligibleHull q J S x h := ⟨hh.1,⟨hH.1.trans hh.2.1.1,hh.2.1.2.trans_le hH.2⟩,hh.2.2⟩

/-- Every higher-level hull contains a lower-level source at exactly its start. -/
theorem event_lower_at_start {x : ℕ → LazyLetter} {q r : ℕ} {h : SignedEvent}
    (hh : IsEvent x q h) (hr : r ≤ q) :
    ∃ e, IsEvent x r e ∧ e.start = h.start ∧ e.finish ≤ h.finish := by
  induction q generalizing h with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact ⟨h,hh,rfl,le_rfl⟩
  | succ q ih =>
    by_cases heq : r = q+1
    · subst r; exact ⟨h,hh,rfl,le_rfl⟩
    · obtain ⟨a,b,hab,_,rfl⟩ := hh
      obtain ⟨e,he,hs,hf⟩ := ih hab.1 (by omega)
      exact ⟨e,he,hs,hf.trans (event_finish_strictMono hab.1 hab.2.1 hab.2.2.1).le⟩

end MonoidProduct.FixedHeight.GeneralFinder
