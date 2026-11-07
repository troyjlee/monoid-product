import MonoidProduct.Dyck.M2.BoundaryFamily
import MonoidProduct.Dyck.M2.EligibleCodeWindow

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact physical reset counts under finite subword reindexing -/
namespace MonoidProduct.M2
open MonoidProduct.Infix

/-- The actual number of physical reset starts in a finite lazy word. -/
noncomputable def resetCount {n : ℕ} (x : M2Word n) : ℕ :=
  eligibleResetCount (extendWord x) (hostWindow n) (Finset.range n)

/-- A finite word obtained by translating every physical coordinate of a window. -/
def physicalWindowWord (x : ℕ → LazyLetter) (J : Window) : M2Word J.length :=
  fun i => x (J.lo + i.val)

/-- The finite translated oracle agrees with the source at every local physical coordinate. -/
theorem extend_physicalWindowWord {x : ℕ → LazyLetter} {J : Window} {i : ℕ}
    (hi : i < J.length) : extendWord (physicalWindowWord x J) i = x (J.lo + i) := by
  simp [extendWord, physicalWindowWord, hi]

private theorem consecutiveActive_congr {x y : ℕ → LazyLetter} {i j : ℕ}
    (h : ∀ t, i ≤ t → t ≤ j → x t = y t) :
    ConsecutiveActive x i j ↔ ConsecutiveActive y i j := by
  constructor
  · rintro ⟨hij, hi, hj, hg⟩
    refine ⟨hij, ?_, ?_, fun t hit htj => ?_⟩
    · simpa only [h i le_rfl hij.le] using hi
    · simpa only [h j hij.le le_rfl] using hj
    · simpa only [h t hit.le htj.le] using hg t hit htj
  · rintro ⟨hij, hi, hj, hg⟩
    refine ⟨hij, ?_, ?_, fun t hit htj => ?_⟩
    · simpa only [h i le_rfl hij.le] using hi
    · simpa only [h j hij.le le_rfl] using hj
    · simpa only [h t hit.le htj.le] using hg t hit htj

/-- Reset starts correspond bijectively to their translated physical coordinates. -/
theorem physicalWindowWord_reset_iff (x : ℕ → LazyLetter) (J : Window) (i : ℕ) :
    i ∈ eligibleResets (extendWord (physicalWindowWord x J))
      (hostWindow J.length) (Finset.range J.length) ↔
    J.lo + i ∈ eligibleResets x J J.positions := by
  simp only [mem_eligibleResets, IsEligibleReset]
  constructor
  · rintro ⟨hi, j, hj, hp, he⟩
    have hi' : i < J.length := (mem_eligible.mp hi).1 |> Finset.mem_range.mp
    have hj' : j < J.length := (mem_positions.mp hj).2
    have hiJ : J.lo + i ∈ J.positions := by
      simp only [mem_positions, Window.length] at *
      omega
    have hjJ : J.lo + j ∈ J.positions := by
      simp only [mem_positions, Window.length] at *
      omega
    refine ⟨Finset.mem_inter.mpr ⟨hiJ, hiJ⟩, J.lo + j, hjJ, ?_, ?_⟩
    · apply (consecutiveActive_shift x J.lo i j).mp
      exact (consecutiveActive_congr (fun t _ ht =>
        extend_physicalWindowWord (lt_of_le_of_lt ht hj'))).mp hp
    · simpa only [extend_physicalWindowWord hi', extend_physicalWindowWord hj'] using he
  · rintro ⟨hi, j, hj, hp, he⟩
    have hiJ := (mem_eligible.mp hi).2
    have hjJ := mem_positions.mp hj
    have hi' : i < J.length := by dsimp [Window.length]; omega
    have hj' : j - J.lo < J.length := by dsimp [Window.length]; omega
    have hej : J.lo + (j - J.lo) = j := by omega
    refine ⟨mem_eligible.mpr ⟨Finset.mem_range.mpr hi', Nat.zero_le _, hi'⟩,
      j - J.lo, mem_positions.mpr ⟨Nat.zero_le _, hj'⟩, ?_, ?_⟩
    · apply (consecutiveActive_congr (fun t _ ht =>
        extend_physicalWindowWord (lt_of_le_of_lt ht hj'))).mpr
      apply (consecutiveActive_shift x J.lo i (j - J.lo)).mpr
      simpa only [hej] using hp
    · simpa only [extend_physicalWindowWord hi', extend_physicalWindowWord hj', hej] using he

/-- Reindexing a physical interval preserves its complete reset count exactly. -/
theorem resetCount_physicalWindowWord (x : ℕ → LazyLetter) (J : Window) :
    resetCount (physicalWindowWord x J) = eligibleResetCount x J J.positions := by
  classical
  unfold resetCount eligibleResetCount
  apply Finset.card_bij (fun i _ => J.lo + i)
  · intro i hi
    exact (physicalWindowWord_reset_iff x J i).mp hi
  · intro i hi j hj hij
    omega
  · intro j hj
    have hj' := (mem_eligible.mp (mem_eligibleResets.mp hj).1).2
    have he : J.lo + (j - J.lo) = j := by omega
    exact ⟨j - J.lo, (physicalWindowWord_reset_iff x J _).mpr (by simpa only [he] using hj), he⟩

/-- A host mask may be used for a subwindow without changing eligible coordinates. -/
theorem eligibleResets_mask_eq {x : ℕ → LazyLetter} {J : Window} {S T : Finset ℕ}
    (h : eligible J S = eligible J T) : eligibleResets x J S = eligibleResets x J T := by
  ext i
  simp only [mem_eligibleResets, IsEligibleReset, h]

/-- The full host mask and the local window mask agree inside any genuine subwindow. -/
theorem resetCount_physicalWindowWord_host {n : ℕ} (x : M2Word n) (J : Window)
    (hhi : J.hi ≤ n) :
    resetCount (physicalWindowWord (extendWord x) J) =
      eligibleResetCount (extendWord x) J (Finset.range n) := by
  rw [resetCount_physicalWindowWord]
  unfold eligibleResetCount
  congr 1
  apply eligibleResets_mask_eq
  ext i
  simp only [mem_eligible, mem_positions, Finset.mem_range]
  constructor <;> intro h
  · exact ⟨h.2.2.trans_le hhi, h.2⟩
  · exact ⟨h.2, h.2⟩

/-- The strict prefix's reindexed reset count equals its physical-window count. -/
theorem resetCount_leftWord {n : ℕ} (x : M2Word n) (i : Fin n) :
    resetCount (resetLeftWord x i) =
      eligibleResetCount (extendWord x) ((hostWindow n).beforeReset i.val) (Finset.range n) := by
  have he : resetLeftWord x i =
      physicalWindowWord (extendWord x) ((hostWindow n).beforeReset i.val) := by
    funext a
    simpa [resetLeftWord, physicalWindowWord, Window.beforeReset, hostWindow, leftEmb]
      using (extendWord_fin x (leftEmb i a)).symm
  rw [he]
  exact resetCount_physicalWindowWord_host _ _ i.isLt.le

/-- The strict suffix's reindexed reset count equals its physical-window count. -/
theorem resetCount_rightWord {n : ℕ} (x : M2Word n) (j : Fin n) :
    resetCount (resetRightWord x j) =
      eligibleResetCount (extendWord x) ((hostWindow n).afterReset j.val) (Finset.range n) := by
  have he : resetRightWord x j =
      physicalWindowWord (extendWord x) ((hostWindow n).afterReset j.val) := by
    funext a
    exact (extendWord_fin x (rightEmb j a)).symm
  rw [he]
  exact resetCount_physicalWindowWord_host _ _ le_rfl

/-- A valid signed reset strictly decreases both actual finite-child reset counts. -/
theorem resetCount_children_lt {n : ℕ} (x : M2Word n) (p : ResetLabel n)
    (hv : resetLabelValid x p) :
    resetCount (resetLeftWord x p.1) < resetCount x ∧
      resetCount (resetRightWord x p.2.1) < resetCount x := by
  rw [resetCount_leftWord, resetCount_rightWord]
  apply reset_children_strict_decrease (by simp [hostWindow]) (by simp [hostWindow]) hv.1.1
  exact signed_pair_mem_resets (by simp [hostWindow]) (by simp [hostWindow])
    (Finset.mem_range.mpr p.1.isLt) hv.1 (by simpa using hv.2.1) (by simpa using hv.2.2)

/-- A valid reset implies strictly positive parent reset count. -/
theorem resetCount_pos_of_valid {n : ℕ} (x : M2Word n) (p : ResetLabel n)
    (hv : resetLabelValid x p) : 0 < resetCount x :=
  Nat.zero_lt_of_lt (resetCount_children_lt x p hv).1

end MonoidProduct.M2
