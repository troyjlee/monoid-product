import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPivotCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual canonical search over a public list of physical eligible starts

This intermediate bridge pays an explicit logarithmic number of native E₂
tests. It does not claim the sharper physical-halving finder cost. The public
list is independent of the word; lower-level blockers are never removed.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- Restrict eligibility to a public list, preserving the original carrier and
physical host literally. Lists contain original query coordinates, not event ranks. -/
def publicMask {n : ℕ} (S : PublicMask) (xs : List (Fin n)) : PublicMask :=
  S.restrictStarts (S.starts ∩ (xs.map Fin.val).toFinset) Finset.inter_subset_left

/-- Both density bounds are unchanged when only public eligibility is restricted. -/
theorem publicMask_density {n b : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierDensity b J S) (xs : List (Fin n)) : CarrierDensity b J (publicMask S xs) :=
  ⟨hD.lower, hD.upper⟩

/-- Public-list restriction preserves every local carrier count. -/
@[simp] theorem publicMask_carrierSize {n : ℕ} (J : Window) (S : PublicMask)
    (xs : List (Fin n)) : carrierSize J (publicMask S xs) = carrierSize J S := rfl

/-- Restricting the public list decreases the same unconditioned U₂ volume. -/
theorem publicMask_volume {n : ℕ} (J : Window) (S : PublicMask) (xs : List (Fin n))
    (x : M2Word n) : liftVolume 2 J (publicMask S xs) x ≤ liftVolume 2 J S x := by
  unfold liftVolume lowerEventVolume
  exact Finset.sum_le_sum (fun q _ => eventVolume_mono_eligible Finset.inter_subset_left q)

/-- Mathematical point specification. It is used only to analyze the native
physical detector and never as a query oracle supplied to the preparation. -/
noncomputable def atStart {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (i : Fin n) : Bool :=
  decide (i.val ∈ S.starts ∧ ∃ h, IsEvent (extendWord x) 2 h ∧ h.Within J ∧ h.start = i.val)

/-- The native predicate on a restricted public list is exactly the disjunction
of its physical hull-at-start predicates. -/
theorem publicMask_predicate {n : ℕ} (J : Window) (S : PublicMask) (xs : List (Fin n))
    (x : M2Word n) : eventPredicate 2 J (publicMask S xs) x = xs.any (atStart J S x) := by
  apply Bool.eq_iff_iff.mpr
  rw [eventPredicate_true, List.any_eq_true]
  simp only [atStart, decide_eq_true_eq]
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
    obtain ⟨hiE, h, hh, hhi, hhJ⟩ := mem_eligibleEventStarts.mp hi
    obtain ⟨hiS, hiL⟩ := Finset.mem_inter.mp hiE
    obtain ⟨j, hj, hji⟩ := List.mem_map.mp (List.mem_toFinset.mp hiL)
    exact ⟨j, hj, by simpa only [hji] using hiS, h, hh, hhJ, hhi.trans hji.symm⟩
  · rintro ⟨i, hi, hiS, h, hh, hhJ, hhi⟩
    apply Finset.card_pos.mpr
    refine ⟨i.val, mem_eligibleEventStarts.mpr ⟨?_, h, hh, hhi, hhJ⟩⟩
    exact Finset.mem_inter.mpr ⟨hiS, List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)⟩

/-- A balanced public-list selector. At the last level it checks the remaining
singleton, and an empty list still yields NONE regardless of detector error. -/
noncomputable def publicSearchFuel (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ) :
    ℕ → List (Fin n) → Preparation (Fin n) LazyLetter (Option (Fin n))
  | 0, xs => (detector F J (publicMask S xs) hhi (publicMask_density hD xs) W t).relabel
      (fun yes => if yes then xs.head? else none)
  | fuel + 1, xs =>
      if xs.length ≤ 1 then publicSearchFuel F J S hhi hD W t 0 xs else
        let left := xs.take (xs.length / 2)
        let right := xs.drop (xs.length / 2)
        (detector F J (publicMask S left) hhi (publicMask_density hD left) W t).bind fun yes =>
          if yes then publicSearchFuel F J S hhi hD W t fuel left
          else publicSearchFuel F J S hhi hD W t fuel right

private theorem singleton_find {α : Type} (p : α → Bool) (xs : List α) (h : xs.length ≤ 1) :
    (if xs.any p then xs.head? else none) = xs.find? p := by
  cases xs with
  | nil => simp
  | cons i xs =>
      have he : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      subst xs
      simp

private theorem split_find {α : Type} (p : α → Bool) (xs : List α) (m : ℕ) :
    (if (xs.take m).any p then (xs.take m).find? p else (xs.drop m).find? p) = xs.find? p := by
  conv_rhs => rw [← List.take_append_drop m xs, List.find?_append]
  rw [← List.isSome_find?]
  cases (xs.take m).find? p <;> simp

/-- Every path uses at most `fuel+1` native E₂ tests, with no promise or
success restriction on the original physical input. -/
theorem publicSearchFuel_cost (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t fuel : ℕ)
    (xs : List (Fin n)) (x : M2Word n) :
    (publicSearchFuel F J S hhi hD W t fuel xs).cost x ≤
      (fuel + 1 : ℕ) * detectorCap F b (carrierSize J S) W t := by
  induction fuel generalizing xs with
  | zero =>
      rw [publicSearchFuel]
      simpa only [Preparation.relabel, Nat.zero_add, Nat.cast_one, one_mul, publicMask_carrierSize]
        using detector_cost F J (publicMask S xs) hhi (publicMask_density hD xs) W t x
  | succ fuel ih =>
      rw [publicSearchFuel]
      split_ifs with hs
      · have hc := detector_cost F J (publicMask S xs) hhi (publicMask_density hD xs) W t x
        have hn := detectorCap_nonneg F b (carrierSize J S) W t
        change _ ≤ detectorCap F b (carrierSize J S) W t at hc
        change (publicSearchFuel F J S hhi hD W t 0 xs).cost x ≤ _
        have hh : detectorCap F b (carrierSize J S) W t ≤
            (fuel + 1 + 1 : ℕ) * detectorCap F b (carrierSize J S) W t := by
          push_cast
          nlinarith
        rw [publicSearchFuel]
        change (detector F J (publicMask S xs) hhi (publicMask_density hD xs) W t).cost x ≤ _
        exact hc.trans hh
      · apply (bind_cost_le _ _ x
          (detector_cost F J _ hhi (publicMask_density hD _) W t x)
          (D := (fuel + 1 : ℕ) * detectorCap F b (carrierSize J S) W t)
          (fun yes => by cases yes <;> exact ih _)).trans
        exact le_of_eq (by simp only [publicMask_carrierSize]; push_cast; ring)

/-- On the single host U₂ promise, the actual balanced selector returns the
canonical first satisfying public address with a linear-in-depth error. -/
theorem publicSearchFuel_correct (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t fuel : ℕ)
    (xs : List (Fin n)) (hsize : xs.length ≤ 2 ^ fuel) (x : M2Word n)
    (hV : liftVolume 2 J S x ≤ W) :
    1 - (fuel + 1 : ℕ) * (1 / 4 : ℝ) ^ t ≤
      (publicSearchFuel F J S hhi hD W t fuel xs).prob x (xs.find? (atStart J S x)) := by
  have hsmall (ys : List (Fin n)) (hy : ys.length ≤ 1) :
      1 - (1 / 4 : ℝ) ^ t ≤
        (publicSearchFuel F J S hhi hD W t 0 ys).prob x (ys.find? (atStart J S x)) := by
    have hd := detector_correct F J (publicMask S ys) hhi (publicMask_density hD ys) W t x
      (Or.inr ((publicMask_volume J S ys x).trans hV))
    have hp := relabel_prob_ge
      (detector F J (publicMask S ys) hhi (publicMask_density hD ys) W t)
      (fun yes => if yes then ys.head? else none) x (eventPredicate 2 J (publicMask S ys) x)
    rw [publicMask_predicate, singleton_find _ _ hy] at hp
    rw [publicMask_predicate] at hd
    rw [publicSearchFuel]
    exact hd.trans hp
  induction fuel generalizing xs with
  | zero => simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hsmall xs hsize
  | succ fuel ih =>
      rw [publicSearchFuel]
      split_ifs with hs
      · have h := hsmall xs hs
        have hn : 0 ≤ (1 / 4 : ℝ) ^ t := by positivity
        push_cast
        exact (by nlinarith : 1 - ((fuel : ℝ) + 1 + 1) * (1 / 4 : ℝ)^t ≤
          1 - (1 / 4 : ℝ)^t).trans h
      · let left := xs.take (xs.length / 2)
        let right := xs.drop (xs.length / 2)
        have hleft : left.length ≤ 2 ^ fuel := by
          dsimp [left]
          rw [List.length_take]
          rw [pow_succ] at hsize
          omega
        have hright : right.length ≤ 2 ^ fuel := by
          dsimp [right]
          rw [List.length_drop]
          rw [pow_succ] at hsize
          omega
        have hd := detector_correct F J (publicMask S left) hhi (publicMask_density hD left) W t x
          (Or.inr ((publicMask_volume J S left x).trans hV))
        let Q : Bool → Preparation (Fin n) LazyLetter (Option (Fin n)) := fun yes =>
          if yes then publicSearchFuel F J S hhi hD W t fuel left
          else publicSearchFuel F J S hhi hD W t fuel right
        have hQ : 1 - (fuel + 1 : ℕ) * (1 / 4 : ℝ) ^ t ≤
            (Q (eventPredicate 2 J (publicMask S left) x)).prob x (xs.find? (atStart J S x)) := by
          rw [publicMask_predicate]
          have hf := split_find (atStart J S x) xs (xs.length / 2)
          change (if left.any (atStart J S x) then left.find? (atStart J S x)
            else right.find? (atStart J S x)) = _ at hf
          rw [← hf]
          dsimp [Q]
          split_ifs
          · exact ih left hleft
          · exact ih right hright
        have h := bind_correct_of_label
          (detector F J (publicMask S left) hhi (publicMask_density hD left) W t) Q x
          (eventPredicate 2 J (publicMask S left) x) (xs.find? (atStart J S x))
          (by positivity) hd hQ
        change _ ≤ ((detector F J (publicMask S left) hhi (publicMask_density hD left) W t).bind Q).prob x _
        push_cast at h ⊢
        linarith

/-- Public binary-search depth, logarithmic in the literal public list size. -/
def publicDepth {α : Type} (xs : List α) : ℕ := Nat.log 2 xs.length + 1

/-- This public depth bounds every physical-list branch, including empty lists. -/
theorem publicDepth_bound {α : Type} (xs : List α) : xs.length ≤ 2 ^ publicDepth xs :=
  (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) xs.length).le

/-- Actual logarithmic-test selector on a public list of original query addresses. -/
noncomputable def publicSearch (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ)
    (xs : List (Fin n)) : Preparation (Fin n) LazyLetter (Option (Fin n)) :=
  publicSearchFuel F J S hhi hD W t (publicDepth xs) xs

/-- The explicit logarithmic detector cap of this intermediate canonical selector. -/
theorem publicSearch_cost (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ)
    (xs : List (Fin n)) (x : M2Word n) :
    (publicSearch F J S hhi hD W t xs).cost x ≤
      (Nat.log 2 xs.length + 2 : ℕ) * detectorCap F b (carrierSize J S) W t :=
  publicSearchFuel_cost F J S hhi hD W t _ xs x

/-- The actual selector returns the first true E₂ start in public list order,
with no assumption of random-mask success or input-dependent query access. -/
theorem publicSearch_correct (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ)
    (xs : List (Fin n)) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) :
    1 - (Nat.log 2 xs.length + 2 : ℕ) * (1 / 4 : ℝ) ^ t ≤
      (publicSearch F J S hhi hD W t xs).prob x (xs.find? (atStart J S x)) :=
  publicSearchFuel_correct F J S hhi hD W t _ xs (publicDepth_bound xs) x hV

end MonoidProduct.FixedHeight.EligibleTwoFinder
