import MonoidProduct.Dyck.M2.EligibleFinderPotential

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public mask-count invariants through physical finder recursion -/
namespace MonoidProduct.M2

/-- Large-window public count bound supplied deterministically by stratified masks. -/
def FinderLinearCount (b : ℕ) (J : Window) (S : Finset ℕ) : Prop :=
  ∀ H, H.Within J → b ≤ H.length → b * eligibleSize H S ≤ 3 * H.length

/-- Public linear counts restrict to physical subwindows. -/
theorem FinderLinearCount.restrict {b : ℕ} {J H : Window} {S : Finset ℕ}
    (hc : FinderLinearCount b J S) (hH : H.Within J) : FinderLinearCount b H S := by
  intro K hK hk
  exact hc K ⟨hH.1.trans hK.1, hK.2.trans hH.2⟩ hk

/-- Physical translation preserves the public large-window count bound. -/
theorem FinderLinearCount.window_reindex {b : ℕ} {J : Window} {S : Finset ℕ}
    (hc : FinderLinearCount b J S) (hJ : J.lo ≤ J.hi) :
    FinderLinearCount b (hostWindow J.length) (windowMask J S) := by
  intro H hH hlen
  have hwithin : (H.shift J.lo).Within J := by
    have := hH.2
    dsimp [Window.Within, Window.shift, hostWindow, Window.length] at *
    omega
  have he : (H.shift J.lo).length = H.length := by dsimp [Window.shift, Window.length]; omega
  have hsize := eligibleSize_translate (windowMask_eligible_iff J S hH)
  rw [hsize]
  simpa only [he] using hc (H.shift J.lo) hwithin (by rwa [he])

/-- Every stratified mask satisfies the public linear count invariant. -/
theorem stratifiedPhysicalMask_linearCount {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b) :
    FinderLinearCount b (hostWindow (k * b)) (stratifiedPhysicalMask σ) :=
  fun H _ hlen => stratified_local_count_large hb σ H hlen

/-- Moving physical interval boundaries inward cannot increase its public eligible count. -/
theorem eligibleSize_restrict {J H : Window} {S : Finset ℕ} (hH : H.Within J) :
    eligibleSize H S ≤ eligibleSize J S := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiS, hlo, hhi⟩ := mem_eligible.mp hi
  exact mem_eligible.mpr ⟨hiS, hH.1.trans hlo, hhi.trans_le hH.2⟩

/-- Whether the left half is above or below block length, its public count fits the parent length. -/
theorem finder_left_count {n b : ℕ} {S : Finset ℕ} (hn : b < n)
    (hs : FinderSparsity b (hostWindow n) S) (hc : FinderLinearCount b (hostWindow n) S) :
    b * eligibleSize (hostWindow n).firstHalf S ≤ 3 * n := by
  have hw := finder_left_within n
  have hlen : (hostWindow n).firstHalf.length ≤ n := by
    have := (midpoint_host_bounds n).2.1
    dsimp [Window.length]
    omega
  by_cases hb : b ≤ (hostWindow n).firstHalf.length
  · exact (hc _ hw hb).trans (Nat.mul_le_mul_left 3 hlen)
  · have hk := hs _ hw (by omega)
    nlinarith

/-- Every recursive translated child retains at most the same public mask budget. -/
theorem finder_child_size {n : ℕ} (J : Window) (S : Finset ℕ)
    (hJ : J.lo ≤ J.hi) (hwithin : J.Within (hostWindow n)) :
    eligibleSize (hostWindow J.length) (windowMask J S) ≤ eligibleSize (hostWindow n) S := by
  rw [(physicalWindowWord_host_geometry (fun _ => none) J S hJ).1]
  exact eligibleSize_restrict hwithin

end MonoidProduct.M2
