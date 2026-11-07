import MonoidProduct.Dyck.M2.EligibleFinderChecks
import MonoidProduct.Dyck.M2.EligibleFinderDetector

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public physical lists and child-window transport for the shrinking finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- The increasing eligible list in a subwindow, expressed in original source coordinates. -/
noncomputable def finderList {n : ℕ} (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n) :
    Fin (windowMask J S).card → Fin n :=
  fun i => windowEmb J hhi (windowEnumeration J S i)

/-- Every public list endpoint lies in the source window and mask. -/
theorem finderList_mem {n : ℕ} (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n)
    (i : Fin (windowMask J S).card) : (finderList J S hhi i).val ∈ eligible J S := by
  have hi := (windowMask J S).orderEmbOfFin_mem rfl i
  have hh := mem_windowMask.mp hi
  apply mem_eligible.mpr
  refine ⟨hh.2, ?_, ?_⟩
  · change J.lo ≤ J.lo + _
    omega
  · change J.lo + (windowMask J S).orderEmbOfFin rfl i < J.hi
    dsimp [Window.length] at hh
    omega

/-- The physical eligible list is strictly increasing. -/
theorem finderList_strictMono {n : ℕ} (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n) :
    StrictMono (finderList J S hhi) := by
  intro i j hij
  have hh := windowEnumeration_strictMono J S hij
  change J.lo + (windowEnumeration J S i).val < J.lo + (windowEnumeration J S j).val
  omega

/-- The list's public physical mask is exactly the eligible portion of the window. -/
theorem finderList_mask {n : ℕ} (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n) :
    listMask (finderList J S hhi) = eligible J S := by
  ext i
  constructor
  · intro hi
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
    exact finderList_mem J S hhi q
  · intro hi
    have hm := mem_eligible.mp hi
    have hj : J.lo ≤ J.hi := by omega
    have hlocal : i - J.lo ∈ windowMask J S := mem_windowMask.mpr
      ⟨by dsimp [Window.length]; omega, by simpa only [Nat.add_sub_of_le hm.2.1] using hm.1⟩
    have hs : i - J.lo ∈ Set.range ((windowMask J S).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hlocal
    obtain ⟨q, hq⟩ := hs
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_univ _, ?_⟩
    change J.lo + (windowMask J S).orderEmbOfFin rfl q = i
    rw [hq]
    omega

/-- Restricting the host mask to a physical subwindow preserves exactly its active set. -/
theorem eligibleActive_host_eligible {n : ℕ} (x : M2Word n) (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) :
    eligibleActive (extendWord x) (hostWindow n) (eligible J S) =
      eligibleActive (extendWord x) J S := by
  ext i
  simp only [mem_eligibleActive, mem_eligible, hostWindow]
  constructor
  · rintro ⟨⟨⟨hiS, hlo, hlt⟩, _, _⟩, ha⟩
    exact ⟨⟨hiS, hlo, hlt⟩, ha⟩
  · rintro ⟨⟨hiS, hlo, hlt⟩, ha⟩
    exact ⟨⟨⟨hiS, hlo, hlt⟩, Nat.zero_le _, hlt.trans_le hhi⟩, ha⟩

/-- The canonical public-list output is the physically rightmost active eligible start. -/
theorem finderList_rightmost_spec {n : ℕ} (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n)
    (x : M2Word n) (i : Fin n) (hi : canonicalRightmost (finderList J S hhi) x = some i) :
    RightmostEligible (extendWord x) J S i.val := by
  have h := canonicalRightmost_spec (finderList J S hhi)
    (finderList_strictMono J S hhi) x i hi
  unfold RightmostEligible at h ⊢
  rwa [finderList_mask, eligibleActive_host_eligible] at h

/-- A canonical absent eligible-list maximum certifies an empty local active set. -/
theorem finderList_rightmost_none {n : ℕ} (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n)
    (x : M2Word n) (hi : canonicalRightmost (finderList J S hhi) x = none) :
    eligibleActive (extendWord x) J S = ∅ := by
  have h := canonicalRightmost_none (finderList J S hhi) x hi
  rwa [finderList_mask, eligibleActive_host_eligible] at h

/-- Reindexed density is inherited by every physical child window. -/
theorem EligibleDensity.window_reindex {b : ℕ} {J : Window} {S : Finset ℕ}
    (hD : EligibleDensity b J S) (hJ : J.lo ≤ J.hi) :
    EligibleDensity b (hostWindow J.length) (windowMask J S) := by
  refine ⟨hD.1, ?_⟩
  intro H hH hk
  have hshift : (H.shift J.lo).Within J := by
    have := hH.2
    dsimp [Window.Within, Window.shift, hostWindow, Window.length] at *
    omega
  have hsize := eligibleSize_translate (windowMask_eligible_iff J S hH)
  have hh := hD.2 (H.shift J.lo) hshift (by rwa [← hsize])
  have hlen : (H.shift J.lo).length = H.length := by
    dsimp [Window.shift, Window.length]
    omega
  simpa only [hlen, ← hsize] using hh

/-- Midpoint children are nonreversed, and their physical endpoint bounds are public. -/
theorem midpoint_host_bounds (n : ℕ) :
    (hostWindow n).firstHalf.lo ≤ (hostWindow n).firstHalf.hi ∧
    (hostWindow n).firstHalf.hi ≤ n ∧
    (hostWindow n).secondHalf.lo ≤ (hostWindow n).secondHalf.hi ∧
    (hostWindow n).secondHalf.hi ≤ n := by
  dsimp [hostWindow, Window.firstHalf, Window.secondHalf, Window.midpoint, Window.length]
  omega

/-- A concrete preparation on the smaller physical word is lifted without query overhead. -/
def finderLift {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (P : Preparation (Fin J.length) LazyLetter (EligibleLabel J.length)) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (P.pullback (windowEmb J hhi)).relabel (EligibleLabel.map (windowEmb J hhi))

/-- Every local output probability is preserved by the injective endpoint lift. -/
theorem finderLift_prob {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (P : Preparation (Fin J.length) LazyLetter (EligibleLabel J.length))
    (x : M2Word n) (p : EligibleLabel J.length) :
    (finderLift J hhi P).prob x (p.map (windowEmb J hhi)) =
      P.prob (physicalWindowWord (extendWord x) J) p := by
  rw [finderLift, relabel_prob_of_injective _ _ (EligibleLabel.map_injective _),
    pullback_prob, ← physicalWindowWord_comp]

/-- Lifting the smaller physical query algorithm has exactly its original expected cost. -/
theorem finderLift_cost {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (P : Preparation (Fin J.length) LazyLetter (EligibleLabel J.length)) (x : M2Word n) :
    (finderLift J hhi P).cost x = P.cost (physicalWindowWord (extendWord x) J) := by
  change P.cost (x ∘ windowEmb J hhi) = _
  rw [← physicalWindowWord_comp]

end MonoidProduct.M2
