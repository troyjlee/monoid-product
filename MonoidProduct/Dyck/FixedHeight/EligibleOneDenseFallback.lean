import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbabilityProgress

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Dense public carrier with unchanged physical eligibility

Only the public carrier is enlarged. The eligible starts are clipped to the
host, and every physical letter remains available to the same query oracle.
-/
namespace MonoidProduct.FixedHeight.EligibleOneDenseFallback
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- Dense fallback carrier containing every host position, with exactly the
original host-eligible starts. No input letter or event rank enters this mask. -/
def mask (J : Window) (S : PublicMask) : PublicMask :=
  ⟨J.positions, S.starts ∩ J.positions, Finset.inter_subset_right⟩

/-- Dense eligibility is a subset of the original eligibility. -/
theorem mask_starts_subset (J : Window) (S : PublicMask) : (mask J S).starts ⊆ S.starts :=
  Finset.inter_subset_left

/-- Every subwindow has exactly its physical length as dense carrier size. -/
theorem carrierSize_mask {H J : Window} (S : PublicMask) (hH : H.Within J) :
    carrierSize H (mask J S) = H.length := by
  have hsub : H.positions ⊆ J.positions := by
    intro i hi
    obtain ⟨hl, hr⟩ := mem_positions.mp hi
    exact mem_positions.mpr ⟨hH.1.trans hl, hr.trans_le hH.2⟩
  change (J.positions ∩ H.positions).card = H.length
  rw [Finset.inter_eq_right.mpr hsub]
  exact Nat.card_Ico _ _

/-- The dense carrier satisfies both inherited spacing bounds at scale one,
regardless of how sparse the remaining eligible starts are. -/
theorem density (J : Window) (S : PublicMask) : CarrierDensity 1 J (mask J S) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro H hH _
    rw [carrierSize_mask S hH]
    omega
  · intro H hH
    rw [carrierSize_mask S hH]
    simp only [Nat.cast_one, div_one]
    have := Nat.cast_nonneg (α := ℝ) H.length
    linarith

/-- Clipping public eligibility to an outer host preserves the exact event
starts in every contained physical subwindow, at every event level. -/
theorem eventStarts_clip (x : ℕ → LazyLetter) {H J : Window} (E : Finset ℕ)
    (q : ℕ) (hH : H.Within J) :
    eligibleEventStarts x H (E ∩ J.positions) q = eligibleEventStarts x H E q := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiE, e, he, hei, heH⟩ := mem_eligibleEventStarts.mp hi
    exact mem_eligibleEventStarts.mpr ⟨(Finset.mem_inter.mp hiE).1, e, he, hei, heH⟩
  · intro hi
    obtain ⟨hiE, e, he, hei, heH⟩ := mem_eligibleEventStarts.mp hi
    have hiJ : i ∈ J.positions := mem_positions.mpr
      ⟨by have := hH.1.trans heH.1; omega,
        by have := (event_start_le_finish he).trans_lt (heH.2.trans_le hH.2); omega⟩
    exact mem_eligibleEventStarts.mpr ⟨Finset.mem_inter.mpr ⟨hiE, hiJ⟩, e, he, hei, heH⟩

/-- All exact event counts in contained windows are unchanged by clipping. -/
theorem eventCount_clip (x : ℕ → LazyLetter) {H J : Window} (E : Finset ℕ)
    (q : ℕ) (hH : H.Within J) :
    eventCount x H (E ∩ J.positions) q = eventCount x H E q := by
  unfold eventCount
  rw [eventStarts_clip x E q hH]

/-- Dense replacement preserves source and target counts in the actual host. -/
theorem eventCount_mask (x : ℕ → LazyLetter) (J : Window) (S : PublicMask) (q : ℕ) :
    eventCount x J (mask J S).starts q = eventCount x J S.starts q :=
  eventCount_clip x S.starts q ⟨le_rfl, le_rfl⟩

/-- Dense replacement preserves each exact outgoing-span volume in the host. -/
theorem eventVolume_mask (x : ℕ → LazyLetter) (J : Window) (S : PublicMask) (q : ℕ) :
    eventVolume x J (mask J S).starts q = eventVolume x J S.starts q := by
  unfold eventVolume
  rw [show (mask J S).starts = S.starts ∩ J.positions from rfl,
    eventStarts_clip x S.starts q ⟨le_rfl, le_rfl⟩]

/-- The entire lower-event volume is unchanged, not merely bounded. -/
theorem lowerEventVolume_mask (x : ℕ → LazyLetter) (J : Window) (S : PublicMask) (q : ℕ) :
    lowerEventVolume x J (mask J S).starts q = lowerEventVolume x J S.starts q := by
  unfold lowerEventVolume
  exact Finset.sum_congr rfl (fun i _ => eventVolume_mask x J S i)

/-- The base source-reset count used in scale preparation is unchanged. -/
theorem localResetCount_mask {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask) :
    CarrierBase.localResetCount x J (mask J S) = CarrierBase.localResetCount x J S := by
  simpa only [eventCount_one] using eventCount_mask (extendWord x) J S 1

/-- Every valid dense output, including EMPTY, is valid for the original
carrier and eligibility. The final verifier may therefore remain original. -/
theorem valid_original {n q : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {o : EligibleLiftOutput n} (h : o.Valid q J (mask J S) x) : o.Valid q J S x := by
  by_cases ho : o = .empty
  · subst o
    exact (eventCount_mask (extendWord x) J S q).symm.trans h
  · exact h.mono_starts (mask_starts_subset J S) ho

/-- Retained children commute exactly with host clipping of eligibility,
including deletion of the source start from the left child only. -/
theorem child_starts_mask {n : ℕ} (J : Window) (S : PublicMask)
    (o : EligibleLiftOutput n) (a : Fin (eligibleLiftArity o)) :
    (liftChildMask (mask J S) o a).starts = (liftChildMask S o a).starts ∩ J.positions := by
  cases o with
  | fail => exact Fin.elim0 a
  | empty => exact Fin.elim0 a
  | pair e f => exact Fin.elim0 a
  | split e f =>
      dsimp [liftChildMask]
      split_ifs
      · ext i
        simp only [deleteSourceStart, PublicMask.restrictStarts, mask,
          Finset.mem_erase, Finset.mem_inter]
        tauto
      · rfl
  | endEvent e =>
      ext i
      simp only [liftChildMask, deleteSourceStart, PublicMask.restrictStarts, mask,
        Finset.mem_erase, Finset.mem_inter]
      tauto

/-- Every valid dense child's source count equals the corresponding original
child count, so the actual recursive progress predicate transports unchanged. -/
theorem child_count_mask {n q : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {o : EligibleLiftOutput n} (h : o.Valid q J (mask J S) x)
    (a : Fin (eligibleLiftArity o)) :
    liftCount q (liftChildWindow J o a) (liftChildMask (mask J S) o a) x =
      liftCount q (liftChildWindow J o a) (liftChildMask S o a) x := by
  change eventCount _ _ _ _ = eventCount _ _ _ _
  rw [child_starts_mask]
  exact eventCount_clip (extendWord x) _ q (lift_child_within h a)

/-- Valid measured progress for the dense fallback is progress for the
original arbitrary carrier, including eligible starts outside the host. -/
theorem progress_original {n q M : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {o : EligibleLiftOutput n} (hv : o.Valid q J (mask J S) x)
    (hp : EligibleLiftProgress q M J (mask J S) x o) : EligibleLiftProgress q M J S x o := by
  have hc : liftCount q J (mask J S) x = liftCount q J S x :=
    eventCount_mask (extendWord x) J S q
  intro a hm
  rw [← child_count_mask hv a, ← hc]
  exact hp a (by rwa [hc])

/-- The two lower-level volumes have the unconditional physical bound `5L`. -/
theorem volume_two_le (x : ℕ → LazyLetter) (J : Window) (E : Finset ℕ) :
    lowerEventVolume x J E 2 ≤ 5 * J.length := by
  have h0 := eventVolume_le_length x J E 0
  have h1 := eventVolume_le_length x J E 1
  simp only [lowerEventVolume, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] 
  omega

end MonoidProduct.FixedHeight.EligibleOneDenseFallback
