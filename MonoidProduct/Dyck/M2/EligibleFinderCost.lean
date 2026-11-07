import MonoidProduct.Dyck.M2.EligibleFinderCounting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500

/-! # Unconditional fourth-root expected work of the actual shrinking finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- A universal coefficient paying every local detector, maximum, and verified successor check. -/
noncomputable def finderLocalConstant : ℝ := 1000000000 * (finderDetectorConstant + 1)

/-- Universal coefficient after absorbing the geometric fourth-root recursion. -/
noncomputable def finderWorkConstant : ℝ := 16 * finderLocalConstant

/-- The local coefficient dominates all fixed physical subroutine constants. -/
theorem finderLocalConstant_large : 1000000000 ≤ finderLocalConstant := by
  have := finderDetectorConstant_one_le
  unfold finderLocalConstant
  linarith

/-- Both recursive work coefficients are nonnegative. -/
theorem finderWorkConstant_nonneg : 0 ≤ finderWorkConstant := by
  unfold finderWorkConstant
  linarith [finderLocalConstant_large]

/-- The complete base scan fits the common fourth-root local work budget on every input. -/
theorem finderBase_work_root {n W : ℕ} (hn : 0 < n) (hW : 1 ≤ W)
    (S : Finset ℕ) (hk : eligibleSize (hostWindow n) S ≤ 3) (t : ℕ) (x : M2Word n) :
    finderWork (finderBase t (finderBaseList n S)) x ≤
      finderLocalConstant * ((t : ℝ) + 1) *
        finderRoot n ((W : ℝ) + localVolume x (hostWindow n) S) := by
  let V := localVolume x (hostWindow n) S
  let F := finderRoot n ((W : ℝ) + V)
  have hF : 1 ≤ F := one_le_finderRoot (by exact_mod_cast hn) (by exact_mod_cast (show 1 ≤ W + V by omega))
  have hs : Real.sqrt ((min n V : ℕ) : ℝ) ≤ F :=
    (sqrt_min_le_finderRoot n V).trans
      (finderRoot_mono (Nat.cast_nonneg n) (Nat.cast_nonneg V) le_rfl (by linarith [Nat.cast_nonneg W (α := ℝ)]))
  have h := finderBase_work_volume t (finderBaseList n S) x (min n V)
    (fun i hi ha => eligibleFinder_host_pivot_distance x S i (finderBaseList_mem hi) ha)
  have hk' : ((finderBaseList n S).length : ℝ) ≤ 3 := by rw [finderBaseList_length]; exact_mod_cast hk
  have hh : ((finderBaseList n S).length : ℝ) *
      (3 + (t + 1 : ℕ) * (56623136 * Real.sqrt ((min n V : ℕ) : ℝ))) ≤
      3 * (3 + ((t : ℝ) + 1) * (56623136 * F)) := by
    simp only [Nat.cast_add, Nat.cast_one]
    gcongr
  have hu : 1 ≤ ((t : ℝ) + 1) * F := by
    have ht := Nat.cast_nonneg t (α := ℝ)
    nlinarith
  have hA := mul_le_mul_of_nonneg_right finderLocalConstant_large
    (show 0 ≤ ((t : ℝ) + 1) * F by positivity)
  have hhh := h.trans hh
  change _ ≤ finderLocalConstant * ((t : ℝ) + 1) * F
  nlinarith

/-- Every authenticated eligible pivot, even after an incorrect decision, fits the same local potential. -/
theorem finderAfterPivot_work_root {n W : ℕ} (hn : 0 < n) (hW : 1 ≤ W)
    (S : Finset ℕ) (t : ℕ) (x : M2Word n) (i : Fin n) (hi : i.val ∈ S) :
    finderWork (finderAfterPivot t i) x ≤
      56623139 * ((t : ℝ) + 1) * finderRoot n ((W : ℝ) + localVolume x (hostWindow n) S) := by
  let V := localVolume x (hostWindow n) S
  let F := finderRoot n ((W : ℝ) + V)
  have hF : 1 ≤ F := one_le_finderRoot (by exact_mod_cast hn) (by exact_mod_cast (show 1 ≤ W + V by omega))
  have hs : Real.sqrt ((min n V : ℕ) : ℝ) ≤ F :=
    (sqrt_min_le_finderRoot n V).trans
      (finderRoot_mono (Nat.cast_nonneg n) (Nat.cast_nonneg V) le_rfl (by linarith [Nat.cast_nonneg W (α := ℝ)]))
  have h := finderAfterPivot_work_volume t i x (min n V)
    (fun ha => eligibleFinder_host_pivot_distance x S i hi ha)
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((t : ℝ) + 1) * 56623136 by positivity)
  have hu : 1 ≤ ((t : ℝ) + 1) * F := by nlinarith [Nat.cast_nonneg t (α := ℝ)]
  simp only [Nat.cast_add, Nat.cast_one] at h
  change _ ≤ 56623139 * ((t : ℝ) + 1) * F
  nlinarith

/-- The actual finite shrinking finder has a pointwise fourth-root work bound on every input.
The bound includes all error branches and the verifier spans of all returned pairs. -/
theorem eligibleFinder_work_bound (b W : ℕ) (hW : 1 ≤ W) : ∀ (n : ℕ) (S : Finset ℕ)
    (hD : EligibleDensity b (hostWindow n) S), FinderSparsity b (hostWindow n) S →
    FinderLinearCount b (hostWindow n) S → eligibleSize (hostWindow n) S ≤ W →
    ∀ (t : ℕ) (x : M2Word n), finderWork (eligibleFinder b W n S hD t) x ≤
      finderWorkConstant * ((t : ℝ) + 32) *
        finderRoot n ((W : ℝ) + localVolume x (hostWindow n) S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S hD hSparse hCount hKW t x
      by_cases hn0 : n = 0
      · subst n
        have hl : finderBaseList 0 S = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [finderBaseList_length]
          simp [eligibleSize, eligible, hostWindow, Window.positions]
        rw [eligibleFinder, dite_eq_left (Nat.zero_le b), hl, finderBase, finderWork_pure]
        simp [eligiblePairScale, finderRoot]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        let V := localVolume x (hostWindow n) S
        let F := finderRoot n ((W : ℝ) + V)
        have hF : 1 ≤ F := one_le_finderRoot (by exact_mod_cast hnpos)
          (by exact_mod_cast (show 1 ≤ W + V by omega))
        have hF0 : 0 ≤ F := le_trans (by norm_num) hF
        have hA : 0 ≤ finderLocalConstant := le_trans (by norm_num) finderLocalConstant_large
        have hC := finderWorkConstant_nonneg
        by_cases hn : n ≤ b
        · rw [eligibleFinder, dite_eq_left hn]
          have hk := hSparse (hostWindow n) ⟨le_rfl, le_rfl⟩ (by simpa [hostWindow, Window.length])
          apply (finderBase_work_root hnpos hW S hk t x).trans
          change finderLocalConstant * ((t : ℝ) + 1) * F ≤
            finderWorkConstant * ((t : ℝ) + 32) * F
          unfold finderWorkConstant
          nlinarith [mul_nonneg hA hF0, Nat.cast_nonneg t (α := ℝ),
            mul_nonneg (Nat.cast_nonneg t (α := ℝ)) (mul_nonneg hA hF0)]
        · let L := (hostWindow n).firstHalf
          let R := (hostWindow n).secondHalf
          have hLhi : L.hi ≤ n := (midpoint_host_bounds n).2.1
          have hRhi : R.hi ≤ n := (midpoint_host_bounds n).2.2.2
          have hL : L.lo ≤ L.hi := (midpoint_host_bounds n).1
          have hR : R.lo ≤ R.hi := (midpoint_host_bounds n).2.2.1
          let left := finderLift L hLhi
            (eligibleFinder b W L.length (windowMask L S) (finder_left_density hD) (t + 1))
          let right := finderLift R hRhi
            (eligibleFinder b W R.length (windowMask R S) (finder_right_density hD) (t + 1))
          let B := finderWorkConstant * ((t : ℝ) + 33) * (15 / 16) * F
          have hB : 0 ≤ B := by dsimp [B]; positivity
          have hcontract (H : Window) (hH : H.Within (hostWindow n)) (hH' : H.lo ≤ H.hi)
              (hsize : 4 * H.length ≤ 3 * n) :
              finderRoot H.length ((W : ℝ) +
                localVolume (physicalWindowWord (extendWord x) H) (hostWindow H.length) (windowMask H S)) ≤
              (15 / 16 : ℝ) * F := by
            rw [(physicalWindowWord_host_geometry (extendWord x) H S hH').2.2.2]
            apply finderRoot_contract (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              (by positivity) (by positivity) (by exact_mod_cast hsize)
            have hh := eligibleVolume_restrict (x := extendWord x) (S := S) hH
            have hh' : (eligibleVolume (extendWord x) H S : ℝ) ≤ (V : ℝ) := by exact_mod_cast hh
            linarith
          have hleft : finderWork left x ≤ B := by
            rw [finderWork_lift]
            have h := ih L.length (finder_children_smaller hD.1 hn).1 (windowMask L S)
              (finder_left_density hD) ((hSparse.restrict (finder_left_within n)).window_reindex hL)
              ((hCount.restrict (finder_left_within n)).window_reindex hL)
              ((finder_child_size L S hL (finder_left_within n)).trans hKW) (t + 1)
              (physicalWindowWord (extendWord x) L)
            have hr := hcontract L (finder_left_within n) hL
              (finder_children_three_quarters n (by have := hD.1; omega)).1
            have hm := mul_le_mul_of_nonneg_left hr
              (show 0 ≤ finderWorkConstant * ((t : ℝ) + 33) by positivity)
            dsimp only [B]
            simp only [Nat.cast_add, Nat.cast_one] at h
            nlinarith
          have hright : finderWork right x ≤ B := by
            rw [finderWork_lift]
            have h := ih R.length (finder_children_smaller hD.1 hn).2 (windowMask R S)
              (finder_right_density hD) ((hSparse.restrict (finder_right_within n)).window_reindex hR)
              ((hCount.restrict (finder_right_within n)).window_reindex hR)
              ((finder_child_size R S hR (finder_right_within n)).trans hKW) (t + 1)
              (physicalWindowWord (extendWord x) R)
            have hr := hcontract R (finder_right_within n) hR
              (finder_children_three_quarters n (by have := hD.1; omega)).2
            have hm := mul_le_mul_of_nonneg_left hr
              (show 0 ≤ finderWorkConstant * ((t : ℝ) + 33) by positivity)
            dsimp only [B]
            simp only [Nat.cast_add, Nat.cast_one] at h
            nlinarith
          let e := finderList L S hLhi
          let maximum := finderMaybeRightmost e t
          let D := finderDetector L S hLhi (hD.restrict (finder_left_within n)) W t
          let pbound := 56623139 * ((t : ℝ) + 1) * F
          have hpbound : 0 ≤ pbound := by dsimp [pbound]; positivity
          have hkL : b * eligibleSize L S ≤ 3 * n := finder_left_count (by omega) hSparse hCount
          have hkW : eligibleSize L S ≤ W := (eligibleSize_restrict (finder_left_within n)).trans hKW
          have hmax : maximum.cost x ≤ 9437186 * ((t : ℝ) + 1) * F := by
            have h := finderMaybeRightmost_cost e t x
            conv at h => rhs; rw [windowMask_card L S hL]
            have hs := finderMaximum_cap_root (V := V) hD.1 hkL hkW
            have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((t : ℝ) + 1) * 4718593 by positivity)
            simp only [Nat.cast_add, Nat.cast_one] at h
            change _ ≤ 9437186 * ((t : ℝ) + 1) * F
            nlinarith
          have hdet : D.cost x ≤
              98304 * (finderDetectorConstant + 1) * ((t : ℝ) + 1) * F := by
            have h := finderDetector_cost L S hLhi (hD.restrict (finder_left_within n)) W t x
            have hc := finderDetector_cap_root (V := V) hkL hkW
            have hk := finderDetectorConstant_one_le
            have hf : 1 + eligibleDetectorDualCap finderDetectorConstant b (eligibleSize L S) 1 W ≤
                3 * (finderDetectorConstant + 1) * F := by
              have hh := mul_nonneg (show 0 ≤ finderDetectorConstant by linarith) hF0
              nlinarith
            have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ 32768 * ((t : ℝ) + 1) by positivity)
            simp only [Nat.cast_add, Nat.cast_one] at h
            nlinarith
          let after : Option (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
            fun p => match p with
            | none => right
            | some i => (finderAfterPivot t i).bind fun p => if p.isPair then Preparation.pure p else right
          have hafter : finderWork (maximum.bind after) x ≤ maximum.cost x + (pbound + B) := by
            apply finderWork_bind_le
            intro p hp
            cases p with
            | none => change finderWork right x ≤ pbound + B; linarith
            | some i =>
                have hi := finderMaybeRightmost_verified e t x i hp
                rw [finderList_mask] at hi
                have hpiv := finderAfterPivot_work_root hnpos hW S t x i (mem_eligible.mp hi.1).1
                have hh := finderWork_stop_pair (finderAfterPivot t i) right x
                change finderWork ((finderAfterPivot t i).bind _) x ≤ _
                change finderWork (finderAfterPivot t i) x ≤ pbound at hpiv
                linarith
          let Q : Bool → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
            fun yes => if yes then left else maximum.bind after
          have hwhole : finderWork (D.bind Q) x ≤ D.cost x + maximum.cost x + pbound + B := by
            have hh := finderWork_bind_le D Q x (maximum.cost x + pbound + B) (by
              intro yes _
              cases yes with
              | false => simpa only [Q, Bool.false_eq_true, ite_false, add_assoc] using hafter
              | true =>
                  change finderWork left x ≤ maximum.cost x + pbound + B
                  linarith [maximum.cost_nonneg x])
            linarith
          rw [eligibleFinder, dite_eq_right hn]
          change finderWork (D.bind Q) x ≤ finderWorkConstant * ((t : ℝ) + 32) * F
          have hnode : D.cost x + maximum.cost x + pbound ≤
              finderLocalConstant * ((t : ℝ) + 1) * F := by
            have hk := finderDetectorConstant_one_le
            have hu : 0 ≤ ((t : ℝ) + 1) * F := by positivity
            dsimp only [pbound, finderLocalConstant]
            nlinarith
          have hpay : finderLocalConstant * ((t : ℝ) + 1) * F + B ≤
              finderWorkConstant * ((t : ℝ) + 32) * F := by
            dsimp only [B, finderWorkConstant]
            nlinarith [mul_nonneg hA hF0]
          linarith

end MonoidProduct.M2
