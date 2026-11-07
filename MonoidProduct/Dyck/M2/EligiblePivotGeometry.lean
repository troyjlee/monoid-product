import MonoidProduct.Dyck.M2.EligibleRecursion
import MonoidProduct.Dyck.M2.EligibleListGeometry
import MonoidProduct.Dyck.M2.EligibleLowPair
import MonoidProduct.Infix.SeparatorRanks

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Central eligible-list pivots give valid, balanced physical separators

The canonical source successor may be ineligible. All active source blockers
are retained; the order-preserving eligible list is used only to count pivots.
-/
namespace MonoidProduct.M2
open MonoidProduct.Infix
open MonoidProduct.Infix.SeparatorRanks

/-- Host-label validity agrees exactly with the window-relative validity used by the recursion. -/
theorem EligibleLabel.valid_iff_local_host {n : ℕ} (S : Finset ℕ) (M : ℕ)
    (x : M2Word n) (p : EligibleLabel n) :
    p.Valid S M x ↔ p.LocalValid (hostWindow n) S M x := by
  cases p with
  | pair i j b =>
      constructor
      · rintro ⟨hiS, hij, hi, hj, hg⟩
        refine ⟨mem_eligible.mpr ⟨hiS, Nat.zero_le _, i.isLt⟩,
          mem_positions.mpr ⟨Nat.zero_le _, j.isLt⟩,
          ⟨hij, by simp [hi], by simp [hj], ?_⟩, hi, hj⟩
        intro t hit htj
        have htn : t < n := htj.trans j.isLt
        have h := hg ⟨t, htn⟩ hit htj
        simpa only [extendWord, dite_eq_left htn] using h
      · rintro ⟨hi, hj, hp, hi', hj'⟩
        refine ⟨(mem_eligible.mp hi).1, hp.1, hi', hj', ?_⟩
        intro t hit htj
        simpa using hp.2.2.2 t.val hit htj
  | split i j =>
      change (i.val ∈ S ∧ ConsecutiveActive (extendWord x) i.val j.val ∧ x i ≠ x j) ↔ _
      constructor
      · rintro ⟨hi, hp, he⟩
        exact ⟨mem_eligible.mpr ⟨hi, Nat.zero_le _, i.isLt⟩,
          mem_positions.mpr ⟨Nat.zero_le _, j.isLt⟩, hp, he⟩
      · intro h
        exact ⟨(mem_eligible.mp h.1).1, h.2.2⟩
  | zero => rfl
  | fail => rfl

/-- An active pivot and its genuine physical successor form a consecutive-active pair. -/
theorem consecutiveActive_next {n : ℕ} (x : M2Word n) (i : Fin n)
    (hi : x i ≠ none) (hn : nextCoordinate x i < n) :
    ConsecutiveActive (extendWord x) i.val (nextCoordinate x i) := by
  exact ⟨(nextCoordinate_spec x i).1, by simpa using hi,
    (nextCoordinate_spec x i).2.2 hn, fun t hit htj => nextCoordinate_gap x i t hit htj⟩

/-- Ordered eligible prefixes have exactly their corresponding physical eligible-active coordinates. -/
theorem activeList_prefix_image {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) (q : Fin k) :
    ((activeListSet e x).filter fun a => a ≤ q).image (fun a => (e a).val) =
      eligibleActive (extendWord x) ((hostWindow n).leftChild (e q).val) (listMask e) := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha, haq⟩ := Finset.mem_filter.mp ha
    have ha' := (Finset.mem_filter.mp ha).2
    have heq : (e a).val ≤ (e q).val := he.monotone haq
    exact mem_eligibleActive.mpr ⟨mem_eligible.mpr
      ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, Nat.zero_le _, by
        dsimp [Window.leftChild]; omega⟩, by simpa using ha'⟩
  · intro ht
    obtain ⟨ht, ha⟩ := mem_eligibleActive.mp ht
    obtain ⟨htS, _, htq⟩ := mem_eligible.mp ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htS
    have haq : a ≤ q := he.le_iff_le.mp (by
      change (e a).val ≤ (e q).val
      dsimp [Window.leftChild] at htq
      omega)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, haq⟩, rfl⟩

/-- Retaining a marked eligible pivot in the left child gives precisely rank plus one active positions. -/
theorem activeEligible_prefix_rank {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) (q : Fin k) (hq : activeWord e x q = 2) :
    localActiveCount x ((hostWindow n).leftChild (e q).val) (listMask e) =
      rank (activeWord e x) q + 1 := by
  have hqa : x (e q) ≠ none := (activeCode_mark _).mp hq
  have hset : (activeListSet e x).filter (fun a => a ≤ q) =
      insert q ((marks (activeWord e x)).filter fun a => a < q) := by
    ext a
    simp only [Finset.mem_filter, activeListSet, marks, Finset.mem_univ, true_and,
      activeWord, activeCode_mark, Finset.mem_insert]
    constructor
    · rintro ⟨ha, haq⟩
      rcases lt_or_eq_of_le haq with h | h
      · exact Or.inr ⟨ha, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨ha, haq⟩)
      · exact ⟨hqa, le_rfl⟩
      · exact ⟨ha, haq.le⟩
  change (eligibleActive (extendWord x) _ _).card = _
  rw [← activeList_prefix_image e he x q,
    Finset.card_image_of_injective _ (fun a b h => he.injective (Fin.ext h)), hset,
    Finset.card_insert_of_notMem (by simp)]
  rfl

/-- Every central active eligible pivot has a genuine physical source successor,
which need not itself be eligible. -/
theorem central_eligible_next_lt {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) {q : Fin k} (hs : 128 ≤ activeListCount e x)
    (hq : q ∈ centralMarks (activeWord e x)) : nextCoordinate x (e q) < n := by
  let r : Fin k := ⟨successor (activeWord e x) q, central_successor_lt (by dsimp [activeListCount] at hs; omega) hq⟩
  have hqr : q < r := (successor_spec (activeWord e x) q).1
  have hr : x (e r) ≠ none := by
    intro hz
    have hnz := (successor_spec (activeWord e x) q).2.2 r.isLt
    have hh : activeWord e x r = 0 := by simp [activeWord, activeCode, hz]
    exact hnz hh
  have hnext : nextCoordinate x (e q) ≤ (e r).val :=
    Nat.find_min' (exists_next x (e q))
      ⟨he hqr, Or.inr ⟨(e r).isLt, by simpa using hr⟩⟩
  exact hnext.trans_lt (e r).isLt

/-- Central eligible rank implies balanced physical active counts across the genuine source gap. -/
theorem central_eligible_counts {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) {q : Fin k} (hs : 128 ≤ activeListCount e x)
    (hq : q ∈ centralMarks (activeWord e x)) :
    localActiveCount x ((hostWindow n).leftChild (e q).val) (listMask e) ≤
      9 * localActiveCount x (hostWindow n) (listMask e) / 10 ∧
    localActiveCount x ((hostWindow n).rightChild (nextCoordinate x (e q))) (listMask e) ≤
      9 * localActiveCount x (hostWindow n) (listMask e) / 10 := by
  have hspec := centralMarks_spec hq
  have hn := central_eligible_next_lt e he x hs hq
  have hp := consecutiveActive_next x (e q) ((activeCode_mark _).mp hspec.1) hn
  have hsum := activeEligibleCount_split (S := listMask e)
    (mem_positions.mpr ⟨Nat.zero_le _, (e q).isLt⟩ : (e q).val ∈ (hostWindow n).positions)
    (mem_positions.mpr ⟨Nat.zero_le _, hn⟩) hp
  have hl := activeEligible_prefix_rank e he x q hspec.1
  have ht := activeListCount_eq_geometry e he.injective x
  change activeListCount e x = localActiveCount x (hostWindow n) (listMask e) at ht
  change localActiveCount x ((hostWindow n).leftChild (e q).val) (listMask e) +
    localActiveCount x ((hostWindow n).rightChild (nextCoordinate x (e q))) (listMask e) =
      localActiveCount x (hostWindow n) (listMask e) at hsum
  change activeWord e x q = 2 ∧ activeListCount e x / 4 ≤ rank (activeWord e x) q ∧
    rank (activeWord e x) q < activeListCount e x - activeListCount e x / 4 at hspec
  omega

/-- Central pivots produce canonically valid labels and balanced physical progress.
The theorem does not assume that any noncanonical successor-search output is valid. -/
theorem central_canonical_eligible_good {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) {q : Fin k} (hs : 128 ≤ activeListCount e x)
    (hq : q ∈ centralMarks (activeWord e x)) :
    (canonicalEligibleLabel x (e q)).LocalValid (hostWindow n) (listMask e) 128 x ∧
      EligibleProgress (hostWindow n) (listMask e) x (canonicalEligibleLabel x (e q)) := by
  have hn := central_eligible_next_lt e he x hs hq
  let j : Fin n := ⟨nextCoordinate x (e q), hn⟩
  have ha : x (e q) ≠ none := (activeCode_mark _).mp (centralMarks_spec hq).1
  have hp := consecutiveActive_next x (e q) ha hn
  have hj : x j ≠ none := by
    simpa only [extendWord, dite_eq_left hn, j] using hp.2.2.1
  have hcounts := central_eligible_counts e he x hs hq
  have hiS : (e q).val ∈ eligible (hostWindow n) (listMask e) :=
    mem_eligible.mpr ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩,
      Nat.zero_le _, (e q).isLt⟩
  have hjJ : j.val ∈ (hostWindow n).positions := mem_positions.mpr ⟨Nat.zero_le _, hn⟩
  obtain ⟨a, hxa⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨b, hxb⟩ := Option.ne_none_iff_exists'.mp hj
  have hij : e q < j := hp.1
  simp only [canonicalEligibleLabel, dite_eq_left hn, classifyEligible, ite_eq_left hij]
  change (classifyEligible (e q) j (x (e q)) (x j)).LocalValid _ _ _ _ ∧
    EligibleProgress _ _ _ (classifyEligible (e q) j (x (e q)) (x j))
  simp only [classifyEligible, ite_eq_left hij, hxa, hxb]
  by_cases hab : a = b
  · subst b
    simp only [ite_true, EligibleLabel.LocalValid, EligibleProgress, and_true]
    exact ⟨hiS, hjJ, hp, hxa, hxb⟩
  · simp only [ite_eq_right hab, EligibleLabel.LocalValid, EligibleProgress]
    refine ⟨⟨hiS, hjJ, hp, ?_⟩, hcounts⟩
    simpa only [hxa, hxb, ne_eq, Option.some.injEq] using hab

end MonoidProduct.M2
