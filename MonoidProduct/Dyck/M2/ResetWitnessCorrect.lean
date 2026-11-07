import MonoidProduct.Dyck.M2.ResetWitnessCrossing

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 10

/-! # A total reset witness decoded from the retained dyadic transcript -/

namespace MonoidProduct.M2

/-- The physical window covered by one transcript. -/
def dyadicWindow (lo d : ℕ) : Window := ⟨lo, lo + 2 ^ d⟩

/-- Decode one signed physical reset, or certify that the window has none. -/
def traceResult : (d : ℕ) → ℕ → Finset ℕ → ResetTrace d → Option (ℕ × ℕ × Bool)
  | 0, _, _, _ => none
  | d + 1, lo, S, (D, t) =>
    if D.1.1 then traceResult d lo S t
    else if D.1.2 then traceResult d (lo + 2 ^ d) S t
    else crossingCandidate lo (2 ^ d) S D

/-- Signed reset validity is monotone under physical-window inclusion. -/
theorem SignedReset.within {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    {p : ℕ × ℕ × Bool} (hp : SignedReset x H S p) (hw : H.Within J) :
    SignedReset x J S p := by
  obtain ⟨hi, hj, hpair, hxi, hxj⟩ := hp
  obtain ⟨hiS, hlo, hhi⟩ := mem_eligible.mp hi
  obtain ⟨hjlo, hjhi⟩ := mem_positions.mp hj
  exact ⟨mem_eligible.mpr ⟨hiS, hw.1.trans hlo, hhi.trans_le hw.2⟩,
    mem_positions.mpr ⟨hw.1.trans hjlo, hjhi.trans_le hw.2⟩, hpair, hxi, hxj⟩

/-- Every signed reset is one of the counted eligible reset starts. -/
theorem SignedReset.isEligible {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {p : ℕ × ℕ × Bool} (hp : SignedReset x J S p) : IsEligibleReset x J S p.1 :=
  ⟨hp.1, p.2.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans hp.2.2.2.2.symm⟩

private theorem dyadic_left_within (lo d : ℕ) :
    (dyadicWindow lo d).Within (dyadicWindow lo (d + 1)) := by
  dsimp [dyadicWindow, Window.Within]
  rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by simp [pow_succ, Nat.mul_two]]
  exact ⟨le_rfl, Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) lo⟩

private theorem dyadic_right_within (lo d : ℕ) :
    (dyadicWindow (lo + 2 ^ d) d).Within (dyadicWindow lo (d + 1)) := by
  dsimp [dyadicWindow, Window.Within]
  rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by simp [pow_succ, Nat.mul_two]]
  exact ⟨Nat.le_add_right _ _, le_of_eq (Nat.add_assoc _ _ _)⟩

/-- Every result returned by the exact transcript is a genuine physical reset. -/
theorem traceResult_sound {n : ℕ} (d lo : ℕ) (S : Finset ℕ) (x : Fin n → LazyLetter)
    (p : ℕ × ℕ × Bool)
    (hp : traceResult d lo S (resetTrace d lo S x) = some p) :
    SignedReset (extendWord x) (dyadicWindow lo d) S p := by
  induction d generalizing lo with
  | zero => simp [traceResult] at hp
  | succ d ih =>
    simp only [resetTrace, traceResult] at hp
    split_ifs at hp with hl hr
    · exact (ih lo hp).within (dyadic_left_within lo d)
    · exact (ih (lo + 2 ^ d) hp).within (dyadic_right_within lo d)
    · have h := crossingCandidate_sound S x p hp
      convert h using 1
      simp [dyadicWindow, pow_succ, Nat.mul_two, Nat.add_assoc]

/-- A positive window cannot be missed by the exact transcript. -/
theorem traceResult_complete {n : ℕ} (d lo : ℕ) (S : Finset ℕ) (x : Fin n → LazyLetter)
    (hex : ∃ i, IsEligibleReset (extendWord x) (dyadicWindow lo d) S i) :
    traceResult d lo S (resetTrace d lo S x) ≠ none := by
  induction d generalizing lo with
  | zero =>
    obtain ⟨i, hi, j, hj, hp, _⟩ := hex
    have hi' := mem_eligible.mp hi
    have hj' := mem_positions.mp hj
    dsimp [dyadicWindow] at hi' hj'
    norm_num at hi' hj'
    have := hp.1
    omega
  | succ d ih =>
    simp only [resetTrace, traceResult]
    split_ifs with hl hr
    · apply ih lo
      exact (windowResetTest_eq_true _ S _).1 hl
    · apply ih (lo + 2 ^ d)
      exact (windowResetTest_eq_true _ S _).1 hr
    · obtain ⟨i, hi, j, hj, hp, he⟩ := hex
      obtain ⟨hiS, hilo, hihi⟩ := mem_eligible.mp hi
      obtain ⟨hjlo, hjhi⟩ := mem_positions.mp hj
      dsimp [dyadicWindow] at hilo hihi hjlo hjhi
      rw [pow_succ] at hihi hjhi
      have hleft : ¬ ∃ k, IsEligibleReset (extendWord x) ⟨lo, lo + 2 ^ d⟩ S k :=
        fun h => hl ((windowResetTest_eq_true _ S _).2 h)
      have hright : ¬ ∃ k, IsEligibleReset (extendWord x)
          ⟨lo + 2 ^ d, lo + 2 ^ d + 2 ^ d⟩ S k :=
        fun h => hr ((windowResetTest_eq_true _ S _).2 h)
      have hmidj : lo + 2 ^ d ≤ j := by
        by_contra h
        apply hleft
        refine ⟨i, mem_eligible.mpr ⟨hiS, hilo, ?_⟩, j,
          mem_positions.mpr ⟨hjlo, by dsimp; omega⟩, hp, he⟩
        have := hp.1
        dsimp
        omega
      have himid : i < lo + 2 ^ d := by
        by_contra h
        apply hright
        refine ⟨i, mem_eligible.mpr ⟨hiS, by dsimp; omega, by dsimp; omega⟩, j,
          mem_positions.mpr ⟨by dsimp; omega, by dsimp; omega⟩, hp, he⟩
      cases hxi : extendWord x i with
      | none => exact False.elim (hp.2.1 hxi)
      | some b =>
        rw [crossingCandidate_complete S x b ⟨hilo, himid⟩
          ⟨hmidj, by omega⟩ hiS hp hxi (he.symm.trans hxi)]
        exact Option.some_ne_none _

/-- Exact absence certificate, not merely a positive-input search guarantee. -/
theorem traceResult_none_iff {n : ℕ} (d lo : ℕ) (S : Finset ℕ) (x : Fin n → LazyLetter) :
    traceResult d lo S (resetTrace d lo S x) = none ↔
      ¬ ∃ i, IsEligibleReset (extendWord x) (dyadicWindow lo d) S i := by
  constructor
  · intro hn hex
    exact traceResult_complete d lo S x hex hn
  · intro hn
    cases he : traceResult d lo S (resetTrace d lo S x) with
    | none => rfl
    | some p => exact False.elim (hn ⟨p.1, (traceResult_sound d lo S x p he).isEligible⟩)

end MonoidProduct.M2
