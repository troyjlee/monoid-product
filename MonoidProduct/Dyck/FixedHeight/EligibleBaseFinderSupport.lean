import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # Authenticated endpoint and span guarantees on every finder output -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation MonoidProduct.ColoredInversion

/-- All-path output invariant. NONE is represented by zero, not an END claim;
a reported pair has authenticated endpoints and a public span cap but still needs a gap check. -/
def CappedFinderOutput {n : ℕ} (J : Window) (S : PublicMask) (W : ℕ)
    (x : M2Word n) (p : EligibleLabel n) : Prop :=
  match p with
  | .zero => True
  | .pair i j sign => i.val ∈ eligible J S.starts ∧ j.val ∈ J.positions ∧
      i < j ∧ x i = some sign ∧ x j = some sign ∧ j.val - i.val + 1 ≤ W
  | _ => False

/-- Every authenticated child output remains authenticated in the parent window. -/
theorem CappedFinderOutput.mono {n : ℕ} {H J : Window} {S : PublicMask} {W : ℕ}
    {x : M2Word n} {p : EligibleLabel n} (hH : H.Within J)
    (hp : CappedFinderOutput H S W x p) : CappedFinderOutput J S W x p := by
  cases p <;> try exact hp
  rename_i i j sign
  obtain ⟨hi, hj, hrest⟩ := hp
  obtain ⟨hiS, hilo, hihi⟩ := mem_eligible.mp hi
  obtain ⟨hjlo, hjhi⟩ := mem_positions.mp hj
  exact ⟨mem_eligible.mpr ⟨hiS, hH.1.trans hilo, hihi.trans_le hH.2⟩,
    mem_positions.mpr ⟨hH.1.trans hjlo, hjhi.trans_le hH.2⟩, hrest⟩

/-- A supported pair from the capped physical pivot obeys the all-path invariant. -/
theorem cappedAfterPivot_output {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) (x : M2Word n) (p : EligibleLabel n)
    (hpair : p.isPair = true) (hp : 0 < (cappedAfterPivot J S hhi W t i).prob x p) :
    CappedFinderOutput J S W x p := by
  cases p <;> simp only [EligibleLabel.isPair, Bool.false_eq_true] at hpair
  rename_i a b sign
  exact (cappedAfterPivot_pair_support J S hhi W t i a b sign x hp).2

/-- The finite base scan returns only NONE or authenticated capped pairs on every input. -/
theorem cappedBase_output {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (xs : List (Fin n)) (x : M2Word n) (p : EligibleLabel n)
    (hp : 0 < (cappedBase J S hhi W t xs).prob x p) : CappedFinderOutput J S W x p := by
  induction xs with
  | nil =>
      have he := pure_support (EligibleLabel.zero (n := n)) p x hp
      subst p
      trivial
  | cons i xs ih =>
      obtain ⟨o, ho, hcont⟩ := bind_support (cappedAfterPivot J S hhi W t i)
        (fun o => if o.isPair then Preparation.pure o else cappedBase J S hhi W t xs) x p hp
      split_ifs at hcont with hpair
      · have he := pure_support o p x hcont
        subst p
        exact cappedAfterPivot_output J S hhi W t i x o hpair ho
      · exact ih hcont

/-- Every recursive output remains physically authenticated and capped, including
outputs reached through false-positive detectors or incorrect successor minima. -/
theorem cappedFinder_output {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (t : ℕ) (x : M2Word n) (p : EligibleLabel n)
    (hp : 0 < (cappedFinder b W J S hJ hhi hD t).prob x p) :
    CappedFinderOutput J S W x p := by
  by_cases hk : carrierSize J S = 0
  · rw [cappedFinder, dite_eq_left hk] at hp
    have he := pure_support (EligibleLabel.zero (n := n)) p x hp
    subst p
    trivial
  · by_cases hn : J.length ≤ b
    · rw [cappedFinder, dite_eq_right hk, dite_eq_left hn] at hp
      exact cappedBase_output J S hhi W t _ x p hp
    · let L := J.firstHalf
      let R := J.secondHalf
      have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let left := cappedFinder b W L S (firstHalf_ordered J) (hL.2.trans hhi)
        (hD.restrict hL) (t + 1)
      let right := cappedFinder b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
        (hD.restrict hR) (t + 1)
      have hleft (hp : 0 < left.prob x p) : CappedFinderOutput J S W x p :=
        (cappedFinder_output b W L S (firstHalf_ordered J) (hL.2.trans hhi)
          (hD.restrict hL) (t + 1) x p hp).mono hL
      have hright (hp : 0 < right.prob x p) : CappedFinderOutput J S W x p :=
        (cappedFinder_output b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
          (hD.restrict hR) (t + 1) x p hp).mono hR
      let e := finderList L S.starts (hL.2.trans hhi)
      let maximum := finderMaybeRightmost e t
      let D := finderDetector L S (hL.2.trans hhi) (hD.restrict hL) W t
      let after : Option (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun q => match q with
        | none => right
        | some i => (cappedAfterPivot J S hhi W t i).bind fun o =>
            if o.isPair then Preparation.pure o else right
      let Q : Bool → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun yes => if yes then left else maximum.bind after
      rw [cappedFinder, dite_eq_right hk, dite_eq_right hn] at hp
      change 0 < (D.bind Q).prob x p at hp
      obtain ⟨yes, _, hyes⟩ := bind_support D Q x p hp
      cases yes with
      | true => exact hleft hyes
      | false =>
          obtain ⟨pivot, _, hpivot⟩ := bind_support maximum after x p hyes
          cases pivot with
          | none => exact hright hpivot
          | some i =>
              obtain ⟨o, ho, hcont⟩ := bind_support (cappedAfterPivot J S hhi W t i)
                (fun o => if o.isPair then Preparation.pure o else right) x p hpivot
              split_ifs at hcont with hpair
              · have he := pure_support o p x hcont
                subst p
                exact cappedAfterPivot_output J S hhi W t i x o hpair ho
              · exact hright hcont
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

open Classical in
/-- The exact final local-event verifier is affordable for every supported pair,
including erroneous outputs; its predicate checks physical adjacency, not rightmostness. -/
theorem cappedFinder_pair_hasDual {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (t : ℕ) (x : M2Word n) (i j : Fin n) (sign : Bool)
    (hp : 0 < (cappedFinder b W J S hJ hhi hD t).prob x (.pair i j sign)) :
    HasDual (fun y : M2Word n => decide ((EligibleLabel.pair i j sign).LocalValid J S.starts 0 y))
      (16 * finderRoot J.length W) := by
  have hs := cappedFinder_output b W J S hJ hhi hD t x (.pair i j sign) hp
  have hd := hasDual_cappedPairValid J S W i j sign hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.2
  exact hd.mono (mul_le_mul_of_nonneg_left (sqrt_min_le_finderRoot J.length W) (by norm_num))

/-- Every reported pair has a span reward bounded by the same public fourth root,
so erroneous histories remain affordable in subsequent Gram constructions. -/
theorem cappedFinder_pairScale {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (t : ℕ) (x : M2Word n) :
    prepExpectation (cappedFinder b W J S hJ hhi hD t) x eligiblePairScale ≤
      finderRoot J.length W := by
  apply prepExpectation_le_of_support
  intro p hp
  have hs := cappedFinder_output b W J S hJ hhi hD t x p hp
  cases p with
  | zero => exact finderRoot_nonneg _ _
  | fail => exact False.elim hs
  | split i j => exact False.elim hs
  | pair i j sign =>
      have hi := (mem_eligible.mp hs.1).2
      have hj := mem_positions.mp hs.2.1
      have hij : i.val < j.val := hs.2.2.1
      have hw : pairWidth i j ≤ min J.length W := by
        have hspan := hs.2.2.2.2.2
        dsimp [pairWidth, Window.length]
        omega
      exact (Real.sqrt_le_sqrt (show (pairWidth i j : ℝ) ≤ ((min J.length W : ℕ) : ℝ) by
        exact_mod_cast hw)).trans (sqrt_min_le_finderRoot J.length W)

/-- Query cost plus every output's verifier-span charge has a uniform fourth-root cap.
This is the finite preparation bound used by the next-level separator construction. -/
theorem cappedFinder_work {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (C : ℝ) (hC : FinderUpperDensity C b J S) (hKW : carrierSize J S ≤ W)
    (t : ℕ) (x : M2Word n) :
    finderWork (cappedFinder b W J S hJ hhi hD t) x ≤
      (16 * cappedFinderLocalConstant C * ((t : ℝ) + 32) + 1) * finderRoot J.length W := by
  have hc := cappedFinder_cost b W J S hJ hhi hD C hC hKW t x
  have hs := cappedFinder_pairScale b W J S hJ hhi hD t x
  unfold finderWork
  linarith

end MonoidProduct.FixedHeight.CarrierBase
