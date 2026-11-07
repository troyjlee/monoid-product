import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderFirst
import MonoidProduct.Dyck.FixedHeight.EligibleLiftLabels

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # A real whole-window first-event procedure at level one

The dense physical finder has unconditional root cost. Its canonical first
reset is the source-event successor after a given physical start. No compressed
ordinal event access or noisy expanding event windows are assumed.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Dense physical carrier and eligibility on a public window. -/
def denseMask (J : Window) : PublicMask := ⟨J.positions, J.positions, fun _ h => h⟩

/-- Every subwindow address is present in the dense public carrier. -/
theorem eligible_denseMask {H J : Window} (hH : H.Within J) :
    eligible H (denseMask J).carrier = H.positions := by
  ext i
  simp only [eligible, denseMask, Finset.mem_inter]
  constructor
  · exact And.right
  · intro hi
    have h := mem_positions.mp hi
    exact ⟨mem_positions.mpr ⟨hH.1.trans h.1, h.2.trans_le hH.2⟩, hi⟩

/-- Dense carrier size is exactly physical length on each public subwindow. -/
theorem carrierSize_denseMask {H J : Window} (hH : H.Within J) :
    carrierSize H (denseMask J) = H.length := by
  change (eligible H (denseMask J).carrier).card = H.length
  rw [eligible_denseMask hH]
  simp [Window.positions, Window.length]

/-- Dense carriers have the lower-spacing property at physical scale one. -/
theorem denseMask_density (J : Window) : CarrierBase.EligibleDensity 1 J (denseMask J) := by
  refine ⟨by norm_num, fun H hH _ => ?_⟩
  rw [carrierSize_denseMask hH]
  omega

/-- Dense carriers have upper-spacing constant one. -/
theorem denseMask_upper (J : Window) : FinderUpperDensity 1 1 J (denseMask J) := by
  refine ⟨by norm_num, fun H hH => ?_⟩
  rw [carrierSize_denseMask hH]
  simp

/-- Closed outgoing volume on any input is at most twice the physical length. -/
theorem localClosedVolume_le_twice_length {n : ℕ} (J : Window) (S : PublicMask)
    (x : M2Word n) : localClosedVolume x J S ≤ 2 * J.length := by
  exact (closedVolume_le_twice_volume (extendWord x) J S.starts).trans
    (Nat.mul_le_mul_left 2 (eligibleVolume_le_length (extendWord x) J S.starts))

/-- Actual finite first-reset search on the entire requested physical window. -/
noncomputable def eventOneSearch {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (t : ℕ) : Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  cappedFinder 1 (2 * J.length) J (denseMask J) hJ hhi (denseMask_density J) t

/-- Canonical first signed level-one event, or NONE on an event-free window. -/
noncomputable def eventOneSearchSpec {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (x : M2Word n) : EligibleLabel n :=
  cappedFinderSpec 1 (2 * J.length) J (denseMask J) hJ hhi (denseMask_density J) x

/-- Whole-window first-event accuracy has no volume promise. -/
theorem eventOneSearch_correct {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (t : ℕ) (x : M2Word n) :
    1 - 6 * (1 / 4 : ℝ)^t ≤
      (eventOneSearch J hJ hhi t).prob x (eventOneSearchSpec J hJ hhi x) := by
  simpa only [eventOneSearch, eventOneSearchSpec, cappedFinderError, show (2:ℝ)*1+4=6 by norm_num]
    using cappedFinder_correct 1 (2 * J.length) J (denseMask J) hJ hhi
      (denseMask_density J) 1 (denseMask_upper J) t x
      (localClosedVolume_le_twice_length J (denseMask J) x)

/-- Doubling a physical volume allowance changes a root-length bound by at most two. -/
theorem finderRoot_twice_length (L : ℕ) :
    finderRoot (L : ℝ) (2 * L) ≤ 2 * Real.sqrt (L : ℝ) := by
  have h := finderRoot_two (Nat.cast_nonneg L) (by positivity : (0:ℝ) ≤ 2*L)
    (Nat.cast_nonneg L) (Nat.cast_nonneg L) (by nlinarith [sq_nonneg (L:ℝ)])
  simpa only [finderRoot, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg L)] using h

/-- All input paths have the uniform root-length expected physical-query bound. -/
theorem eventOneSearch_cost {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (t : ℕ) (x : M2Word n) :
    (eventOneSearch J hJ hhi t).cost x ≤
      32 * cappedFinderLocalConstant 1 * ((t : ℝ)+32) * Real.sqrt (J.length : ℝ) := by
  have hc := cappedFinder_cost 1 (2 * J.length) J (denseMask J) hJ hhi
    (denseMask_density J) 1 (denseMask_upper J)
    (by rw [carrierSize_denseMask (show J.Within J from ⟨le_rfl, le_rfl⟩)]; omega)
    t x
  have hb := finderRoot_twice_length J.length
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hc
  have hk := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
  change _ ≤ _ at hc
  exact hc.trans (by nlinarith [mul_nonneg hk (show (0:ℝ) ≤ t+32 by positivity)])

/-- A reported canonical signed pair is a genuine source event inside the window,
and it precedes every other source event in that window. -/
theorem eventOneSearchSpec_pair {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (x : M2Word n) (i j : Fin n) (b : Bool)
    (hp : eventOneSearchSpec J hJ hhi x = .pair i j b) :
    IsEvent (extendWord x) 1 ⟨i.val,j.val,b⟩ ∧
      (SignedEvent.mk i.val j.val b).Within J ∧
      ∀ f, IsEvent (extendWord x) 1 f → f.Within J → i.val ≤ f.start := by
  have hv := cappedFinderSpec_pair_valid 1 (2*J.length) J (denseMask J)
    hJ hhi (denseMask_density J) x i j b hp
  refine ⟨isEvent_one_iff.mpr ⟨hv.2.2.1, ?_, ?_⟩,
    ⟨(mem_eligible.mp hv.1).2.1, (mem_positions.mp hv.2.1).2⟩, ?_⟩
  · simpa only [extendWord_fin] using hv.2.2.2.1
  · simpa only [extendWord_fin] using hv.2.2.2.2
  · intro f hf hfJ
    have hf' := isEvent_one_iff.mp hf
    apply cappedFinderSpec_first (2*J.length) J (denseMask J) hJ hhi
      (denseMask_density J) x (localClosedVolume_le_twice_length J (denseMask J) x) i j b hp
    refine ⟨?_, f.finish, ?_, hf'.1, hf'.2.1.trans hf'.2.2.symm⟩
    · have hi : f.start ∈ J.positions := mem_positions.mpr
        ⟨hfJ.1, (event_start_le_finish hf).trans_lt hfJ.2⟩
      exact Finset.mem_inter.mpr ⟨hi, hi⟩
    · exact mem_positions.mpr ⟨hfJ.1.trans (event_start_le_finish hf), hfJ.2⟩

/-- NONE means genuinely no source event in the whole requested window. -/
theorem eventOneSearchSpec_zero {n : ℕ} (J : Window) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (x : M2Word n) :
    eventOneSearchSpec J hJ hhi x = .zero ↔
      ∀ f, IsEvent (extendWord x) 1 f → ¬f.Within J := by
  rw [eventOneSearchSpec, cappedFinderSpec_zero_iff _ _ _ _ _ _ _ _
    (localClosedVolume_le_twice_length J (denseMask J) x)]
  constructor
  · intro hz f hf hfJ
    have hf' := isEvent_one_iff.mp hf
    have hpos : 0 < CarrierBase.localResetCount x J (denseMask J) := by
      apply Finset.card_pos.mpr
      refine ⟨f.start, mem_eligibleResets.mpr ⟨?_, f.finish, ?_, hf'.1,
        hf'.2.1.trans hf'.2.2.symm⟩⟩
      · have hi := mem_positions.mpr ⟨hfJ.1, (event_start_le_finish hf).trans_lt hfJ.2⟩
        exact Finset.mem_inter.mpr ⟨hi, hi⟩
      · exact mem_positions.mpr ⟨hfJ.1.trans (event_start_le_finish hf), hfJ.2⟩
    omega
  · intro h
    by_contra hn
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hi, j, hj, hp, hs⟩ := mem_eligibleResets.mp hi
    cases hx : (extendWord x) i with
    | none => exact hp.2.1 hx
    | some b =>
        apply h ⟨i,j,b⟩ (isEvent_one_iff.mpr ⟨hp, hx, hs.symm.trans hx⟩)
        exact ⟨(mem_eligible.mp hi).2.1, (mem_positions.mp hj).2⟩

end MonoidProduct.FixedHeight
