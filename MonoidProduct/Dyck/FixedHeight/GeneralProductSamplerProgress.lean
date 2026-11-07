import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerTerminal
import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolation

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleOneIsolation
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable
variable {q : ℕ}

/-- A finite rank cut immediately after a present address includes that address once. -/
theorem product_cut_succ {R : Finset ℕ} {i : ℕ} (hi : i ∈ R) :
    cut R (i+1) = rank R i+1 := by
  have he : R.filter (fun j => j < i+1) = insert i (R.filter fun j => j < i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hj,hji⟩
      by_cases he : j=i
      · exact Or.inl he
      · exact Or.inr ⟨hj,by omega⟩
    · rintro (rfl|⟨hj,hji⟩)
      · exact ⟨hi,by omega⟩
      · exact ⟨hj,by omega⟩
  unfold cut
  rw [he,Finset.card_insert_of_notMem (by simp)]
  exact congrArg (·+1) (cut_eq_rank hi)

/-- Strict physical prefix and suffix event counts are bounded by the original
start rank and complementary start rank, without deleting overlapping events. -/
theorem productHull_child_rank_bounds {n : ℕ} (x : Word n) (e : SourceHull n)
    (he : IsEvent (extendWord x) q e.event) :
    let R := eventStarts (extendWord x) (hostWindow n) q
    finiteEventCount q (GeneralBoundary.hullLeftWord x e.1) ≤ rank R e.1.val ∧
      finiteEventCount q (GeneralBoundary.hullRightWord x e.2.1)+rank R e.1.val+1 ≤ R.card := by
  let R := eventStarts (extendWord x) (hostWindow n) q
  have heJ : e.event.Within (hostWindow n) := ⟨Nat.zero_le _,e.2.1.isLt⟩
  have heR : e.1.val ∈ R := mem_eventStarts.mpr ⟨e.event,he,rfl,heJ⟩
  have ho := event_start_le_finish he
  change e.1.val ≤ e.2.1.val at ho
  rw [finiteEventCount_hullLeftWord,finiteEventCount_hullRightWord]
  have hl : eventStarts (extendWord x) ⟨0,e.1.val⟩ q ⊆ R.filter (fun j => j<e.1.val) := by
    intro i hi
    obtain ⟨f,hf,hs,hfJ⟩ := mem_eventStarts.mp hi
    have hf' := event_start_le_finish hf
    refine Finset.mem_filter.mpr ⟨mem_eventStarts.mpr ⟨f,hf,hs,Nat.zero_le _,?_⟩,?_⟩
    · have := hfJ.2; have := e.1.isLt; dsimp [hostWindow] at *; omega
    · have := hfJ.2; dsimp at this; omega
  have hr : eventStarts (extendWord x) ⟨e.2.1.val+1,n⟩ q ⊆ R.filter (fun j => ¬j<e.1.val+1) := by
    intro i hi
    obtain ⟨f,hf,hs,hfJ⟩ := mem_eventStarts.mp hi
    refine Finset.mem_filter.mpr ⟨mem_eventStarts.mpr ⟨f,hf,hs,Nat.zero_le _,hfJ.2⟩,?_⟩
    have := hfJ.1
    dsimp at this
    omega
  have hlc := Finset.card_le_card hl
  have hrc := Finset.card_le_card hr
  have hsum := Finset.card_filter_add_card_filter_not (s:=R) (fun j => j<e.1.val+1)
  have hcut := product_cut_succ heR
  change (R.filter fun j => j<e.1.val+1).card = rank R e.1.val+1 at hcut
  have hleft := cut_eq_rank heR
  change (R.filter fun j => j<e.1.val).card = rank R e.1.val at hleft
  dsimp only [R] at *
  constructor <;> omega

/-- Every true centrally ranked physical level-q hull is valid and makes
recursive M_(q+1) progress for every public cutoff. -/
theorem productHull_central_good {n : ℕ} (M : ℕ) (x : Word n) (e : SourceHull n)
    (he : IsEvent (extendWord x) q e.event)
    (hc : e.1.val ∈ centralStarts (eventStarts (extendWord x) (hostWindow n) q)) :
    productGood M x (some (.inl (finalHullLabel q e))) := by
  have hv := finalHullLabel_outputValid M e x he
  refine ⟨?_,?_⟩
  · change finalHullValidity q (finalHullLabel q e) x = true
    rw [finalHullValidity_label]
    exact decide_eq_true he
  · by_cases hs : finiteEventCount q x < M
    · exact GeneralBoundary.hullProgress_small x _ hs hv
    · have hr := centralStarts_rank hc
      have hb := productHull_child_rank_bounds x e he
      dsimp only at hb
      have hL : 4*finiteEventCount q (GeneralBoundary.hullLeftWord x e.1) ≤ 3*finiteEventCount q x := by
        change 4*finiteEventCount q _ ≤ 3*(eventStarts (extendWord x) (hostWindow n) q).card
        omega
      have hR : 4*finiteEventCount q (GeneralBoundary.hullRightWord x e.2.1) ≤ 3*finiteEventCount q x := by
        change 4*finiteEventCount q _ ≤ 3*(eventStarts (extendWord x) (hostWindow n) q).card
        omega
      exact GeneralBoundary.hullProgress_large x (finalHullLabel q e) (by omega) hL hR


end MonoidProduct.FixedHeight.GeneralTerminal
