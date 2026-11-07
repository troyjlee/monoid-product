import MonoidProduct.Dyck.M2.EligibleRecursion
import MonoidProduct.Dyck.M2.ResetGeometryReindex
import MonoidProduct.Dyck.M2.EligibleListGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact physical-window translation for eligible separator data -/
namespace MonoidProduct.M2

/-- Translate both physical endpoints by the same public offset. -/
def Window.shift (a : ℕ) (H : Window) : Window := ⟨a + H.lo, a + H.hi⟩

/-- Translation preserves physical membership. -/
@[simp] theorem mem_shift_positions {a i : ℕ} {H : Window} :
    a + i ∈ (H.shift a).positions ↔ i ∈ H.positions := by
  simp [Window.shift]

/-- The translated public mask on a finite physical window. -/
def windowMask (J : Window) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range J.length).filter fun i => J.lo + i ∈ S

/-- A local mask contains exactly the source's eligible shifted coordinates. -/
@[simp] theorem mem_windowMask {J : Window} {S : Finset ℕ} {i : ℕ} :
    i ∈ windowMask J S ↔ i < J.length ∧ J.lo + i ∈ S := by
  simp [windowMask]

/-- Consecutive-active pairs depend only on oracle values inside their endpoints. -/
theorem consecutiveActive_interval_congr {x y : ℕ → LazyLetter} {i j : ℕ}
    (h : ∀ t, i ≤ t → t ≤ j → x t = y t) :
    ConsecutiveActive x i j ↔ ConsecutiveActive y i j := by
  constructor <;> rintro ⟨hij, hi, hj, hg⟩
  · exact ⟨hij, by simpa only [h i le_rfl hij.le] using hi,
      by simpa only [h j hij.le le_rfl] using hj,
      fun t hit htj => by simpa only [h t hit.le htj.le] using hg t hit htj⟩
  · exact ⟨hij, by simpa only [h i le_rfl hij.le] using hi,
      by simpa only [h j hij.le le_rfl] using hj,
      fun t hit htj => by simpa only [h t hit.le htj.le] using hg t hit htj⟩

/-- Oracle translation preserves physical consecutive pairs wholly inside a window. -/
theorem consecutiveActive_translate {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    (hy : ∀ t ∈ H.positions, y t = x (a + t)) {i j : ℕ}
    (hi : i ∈ H.positions) (hj : j ∈ H.positions) :
    ConsecutiveActive y i j ↔ ConsecutiveActive x (a + i) (a + j) := by
  rw [← consecutiveActive_shift x a i j]
  exact consecutiveActive_interval_congr fun t hit htj =>
    hy t (mem_positions.mpr ⟨(mem_positions.mp hi).1.trans hit,
      lt_of_le_of_lt htj (mem_positions.mp hj).2⟩)

/-- Public eligible coordinates translate without changing their cardinality. -/
theorem eligibleSize_translate {a : ℕ} {H : Window} {S T : Finset ℕ}
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) :
    eligibleSize H T = eligibleSize (H.shift a) S := by
  apply Finset.card_bij (fun i _ => a + i)
  · exact fun i hi => (hmask i).mp hi
  · intro i _ j _ hij
    omega
  · intro j hj
    have hj' := (mem_eligible.mp hj).2.1
    dsimp [Window.shift] at hj'
    have he : a + (j - a) = j := by omega
    exact ⟨j - a, (hmask _).mpr (by simpa only [he] using hj), he⟩

/-- Exact translation of active eligible membership. -/
theorem eligibleActive_translate_iff {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    {S T : Finset ℕ} (hy : ∀ t ∈ H.positions, y t = x (a + t))
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) (i : ℕ) :
    i ∈ eligibleActive y H T ↔ a + i ∈ eligibleActive x (H.shift a) S := by
  simp only [mem_eligibleActive]
  constructor
  · rintro ⟨hi, ha⟩
    exact ⟨(hmask i).mp hi, by simpa only [hy i (Finset.mem_inter.mp hi).2] using ha⟩
  · rintro ⟨hi, ha⟩
    have hi' := (hmask i).mpr hi
    exact ⟨hi', by simpa only [hy i (Finset.mem_inter.mp hi').2] using ha⟩

/-- Exact active-eligible count under physical translation. -/
theorem activeEligibleCount_translate {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    {S T : Finset ℕ} (hy : ∀ t ∈ H.positions, y t = x (a + t))
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) :
    activeEligibleCount y H T = activeEligibleCount x (H.shift a) S := by
  apply Finset.card_bij (fun i _ => a + i)
  · exact fun i hi => (eligibleActive_translate_iff hy hmask i).mp hi
  · intro i _ j _ hij
    omega
  · intro j hj
    have hj' := (mem_eligible.mp (mem_eligibleActive.mp hj).1).2.1
    dsimp [Window.shift] at hj'
    have he : a + (j - a) = j := by omega
    exact ⟨j - a, (eligibleActive_translate_iff hy hmask _).mpr
      (by simpa only [he] using hj), he⟩

/-- Exact reset-start membership under physical translation, including ineligible blockers. -/
theorem eligibleResets_translate_iff {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    {S T : Finset ℕ} (hy : ∀ t ∈ H.positions, y t = x (a + t))
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) (i : ℕ) :
    i ∈ eligibleResets y H T ↔ a + i ∈ eligibleResets x (H.shift a) S := by
  simp only [mem_eligibleResets, IsEligibleReset]
  constructor
  · rintro ⟨hi, j, hj, hp, he⟩
    have hip := (Finset.mem_inter.mp hi).2
    exact ⟨(hmask i).mp hi, a + j, mem_shift_positions.mpr hj,
      (consecutiveActive_translate hy hip hj).mp hp,
      by simpa only [hy i hip, hy j hj] using he⟩
  · rintro ⟨hi, j, hj, hp, he⟩
    have hi' := (hmask i).mpr hi
    have hip := (Finset.mem_inter.mp hi').2
    have hj' := mem_positions.mp hj
    dsimp [Window.shift] at hj'
    have hej : a + (j - a) = j := by omega
    have hjH : j - a ∈ H.positions := by
      apply (mem_shift_positions (a := a)).mp
      simpa only [hej] using hj
    refine ⟨hi', j - a, hjH, ?_, ?_⟩
    · apply (consecutiveActive_translate hy hip hjH).mpr
      simpa only [hej] using hp
    · simpa only [hy i hip, hy (j - a) hjH, hej] using he

/-- Exact eligible-reset count under physical translation. -/
theorem eligibleResetCount_translate {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    {S T : Finset ℕ} (hy : ∀ t ∈ H.positions, y t = x (a + t))
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) :
    eligibleResetCount y H T = eligibleResetCount x (H.shift a) S := by
  apply Finset.card_bij (fun i _ => a + i)
  · exact fun i hi => (eligibleResets_translate_iff hy hmask i).mp hi
  · intro i _ j _ hij
    omega
  · intro j hj
    have hj' := (mem_eligible.mp (mem_eligibleResets.mp hj).1).2.1
    dsimp [Window.shift] at hj'
    have he : a + (j - a) = j := by omega
    exact ⟨j - a, (eligibleResets_translate_iff hy hmask _).mpr
      (by simpa only [he] using hj), he⟩

/-- Every sentinel outgoing cell translates exactly, not just its length. -/
theorem outgoingCells_translate_iff {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    (hy : ∀ t ∈ H.positions, y t = x (a + t)) {i : ℕ} (hi : i ∈ H.positions) (t : ℕ) :
    t ∈ outgoingCells y H i ↔ a + t ∈ outgoingCells x (H.shift a) (a + i) := by
  simp only [mem_outgoingCells, Window.shift, Nat.add_le_add_iff_left,
    Nat.add_lt_add_iff_left]
  constructor
  · rintro ⟨hit, ht, hg⟩
    refine ⟨hit, ht, fun q hiq hqt => ?_⟩
    have hq : q - a ∈ H.positions := mem_positions.mpr
      ⟨by have := (mem_positions.mp hi).1; omega, by omega⟩
    have he : a + (q - a) = q := by omega
    have hz := hg (q - a) (by omega) (by omega)
    simpa only [hy _ hq, he] using hz
  · rintro ⟨hit, ht, hg⟩
    refine ⟨hit, ht, fun q hiq hqt => ?_⟩
    rw [hy q (mem_positions.mpr ⟨(mem_positions.mp hi).1.trans hiq.le,
      lt_of_le_of_lt hqt ht⟩)]
    exact hg (a + q) (by omega) (by omega)

/-- The union of charged outgoing cells translates exactly. -/
theorem eligibleCells_translate_iff {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    {S T : Finset ℕ} (hy : ∀ t ∈ H.positions, y t = x (a + t))
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) (t : ℕ) :
    t ∈ eligibleCells y H T ↔ a + t ∈ eligibleCells x (H.shift a) S := by
  classical
  constructor
  · intro ht
    obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨a + i, (eligibleActive_translate_iff hy hmask i).mp hi,
      (outgoingCells_translate_iff hy (Finset.mem_inter.mp (mem_eligibleActive.mp hi).1).2 t).mp hit⟩
  · intro ht
    obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp ht
    have hi' := (mem_eligible.mp (mem_eligibleActive.mp hi).1).2.1
    dsimp [Window.shift] at hi'
    have he : a + (i - a) = i := by omega
    have hiH := (eligibleActive_translate_iff hy hmask (i - a)).mpr
      (by simpa only [he] using hi)
    refine Finset.mem_biUnion.mpr ⟨i - a, hiH, ?_⟩
    apply (outgoingCells_translate_iff hy
      (Finset.mem_inter.mp (mem_eligibleActive.mp hiH).1).2 t).mpr
    simpa only [he] using hit

/-- Exact sentinel outgoing-gap volume under physical translation. -/
theorem eligibleVolume_translate {x y : ℕ → LazyLetter} {a : ℕ} {H : Window}
    {S T : Finset ℕ} (hy : ∀ t ∈ H.positions, y t = x (a + t))
    (hmask : ∀ i, i ∈ eligible H T ↔ a + i ∈ eligible (H.shift a) S) :
    eligibleVolume y H T = eligibleVolume x (H.shift a) S := by
  apply Finset.card_bij (fun i _ => a + i)
  · exact fun i hi => (eligibleCells_translate_iff hy hmask i).mp hi
  · intro i _ j _ hij
    omega
  · intro j hj
    have hj' := (mem_positions.mp (eligibleCells_subset_positions _ _ _ hj)).1
    dsimp [Window.shift] at hj'
    have he : a + (j - a) = j := by omega
    exact ⟨j - a, (eligibleCells_translate_iff hy hmask _).mpr
      (by simpa only [he] using hj), he⟩

/-- The translated finite mask agrees on every local physical subwindow. -/
theorem windowMask_eligible_iff (J : Window) (S : Finset ℕ) {H : Window}
    (hH : H.Within (hostWindow J.length)) (i : ℕ) :
    i ∈ eligible H (windowMask J S) ↔ J.lo + i ∈ eligible (H.shift J.lo) S := by
  simp only [mem_eligible, mem_windowMask, Window.shift,
    Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left]
  have hh := hH.2
  change H.hi ≤ J.length at hh
  constructor
  · rintro ⟨⟨hi, hiS⟩, hlo, hhi⟩
    exact ⟨hiS, hlo, hhi⟩
  · rintro ⟨hiS, hlo, hhi⟩
    exact ⟨⟨hhi.trans_le hh, hiS⟩, hlo, hhi⟩

/-- All four geometric statistics survive restriction to a physical window and translation. -/
theorem physicalWindowWord_geometry (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ)
    {H : Window} (hH : H.Within (hostWindow J.length)) :
    eligibleSize H (windowMask J S) = eligibleSize (H.shift J.lo) S ∧
    localActiveCount (physicalWindowWord x J) H (windowMask J S) =
      activeEligibleCount x (H.shift J.lo) S ∧
    localResetCount (physicalWindowWord x J) H (windowMask J S) =
      eligibleResetCount x (H.shift J.lo) S ∧
    localVolume (physicalWindowWord x J) H (windowMask J S) =
      eligibleVolume x (H.shift J.lo) S := by
  have hy : ∀ t ∈ H.positions,
      extendWord (physicalWindowWord x J) t = x (J.lo + t) := by
    intro t ht
    exact extend_physicalWindowWord ((mem_positions.mp ht).2.trans_le hH.2)
  have hm := windowMask_eligible_iff J S hH
  exact ⟨eligibleSize_translate hm, activeEligibleCount_translate hy hm,
    eligibleResetCount_translate hy hm, eligibleVolume_translate hy hm⟩

/-- Translating the whole finite interval recovers the original nonreversed window. -/
@[simp] theorem hostWindow_shift (J : Window) (hJ : J.lo ≤ J.hi) :
    (hostWindow J.length).shift J.lo = J := by
  cases J
  simp_all [hostWindow, Window.shift, Window.length]

/-- Host statistics of a reindexed window are the original physical-window statistics. -/
theorem physicalWindowWord_host_geometry (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ)
    (hJ : J.lo ≤ J.hi) :
    eligibleSize (hostWindow J.length) (windowMask J S) = eligibleSize J S ∧
    localActiveCount (physicalWindowWord x J) (hostWindow J.length) (windowMask J S) =
      activeEligibleCount x J S ∧
    localResetCount (physicalWindowWord x J) (hostWindow J.length) (windowMask J S) =
      eligibleResetCount x J S ∧
    localVolume (physicalWindowWord x J) (hostWindow J.length) (windowMask J S) =
      eligibleVolume x J S := by
  simpa only [hostWindow_shift J hJ] using
    physicalWindowWord_geometry x J S (H := hostWindow J.length) ⟨le_rfl, le_rfl⟩

end MonoidProduct.M2
