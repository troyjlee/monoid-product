import MonoidProduct.Dyck.M2.EligibleCode

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Physical-window and multiplicity bridges for the eligible reset code -/

namespace MonoidProduct.M2

/-- Eligible physical positions translated to the beginning of the window. -/
def localEligible (J : Window) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range J.length).filter fun i => J.lo + i ∈ S

@[simp] theorem mem_localEligible {J : Window} {S : Finset ℕ} {i : ℕ} :
    i ∈ localEligible J S ↔ i < J.length ∧ J.lo + i ∈ S := by
  simp [localEligible]

/-- Translate a physical window, retaining all its active and idle positions. -/
def windowCode (J : Window) (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter) :
    Infix.Word (3 * J.length) :=
  eligibleWord J.length (localEligible J S) b (fun i => x (J.lo + i))

/-- Physical consecutive-active pairs are invariant under a known translation. -/
theorem consecutiveActive_shift (x : ℕ → LazyLetter) (lo i j : ℕ) :
    ConsecutiveActive (fun t => x (lo + t)) i j ↔
      ConsecutiveActive x (lo + i) (lo + j) := by
  constructor
  · rintro ⟨hij, hi, hj, hg⟩
    refine ⟨by omega, hi, hj, fun t ht1 ht2 => ?_⟩
    have he : lo + (t - lo) = t := by omega
    rw [← he]
    exact hg (t - lo) (by omega) (by omega)
  · rintro ⟨hij, hi, hj, hg⟩
    exact ⟨by omega, hi, hj, fun t ht1 ht2 => hg (lo + t) (by omega) (by omega)⟩

/-- The encoded signed test detects exactly the eligible physical reset pairs. -/
theorem windowCode_inf_iff (J : Window) (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter) :
    Infix.inf (3 * J.length) (windowCode J S b x) = true ↔
      ∃ i j : ℕ, i ∈ eligible J S ∧ j ∈ J.positions ∧
        ConsecutiveActive x i j ∧ x i = some b ∧ x j = some b := by
  rw [windowCode, eligibleWord_inf_iff]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
    obtain ⟨hiL, hiS⟩ := mem_localEligible.mp hi
    refine ⟨J.lo + i, J.lo + j, mem_eligible.mpr ⟨hiS, by omega, ?_⟩,
      mem_positions.mpr ⟨by omega, ?_⟩, (consecutiveActive_shift x J.lo i j).1 hij, hxi, hxj⟩
    all_goals dsimp [Window.length] at *; omega
  · rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
    obtain ⟨hiS, hilo, hihi⟩ := mem_eligible.mp hi
    obtain ⟨hjlo, hjhi⟩ := mem_positions.mp hj
    have hei : J.lo + (i - J.lo) = i := by omega
    have hej : J.lo + (j - J.lo) = j := by omega
    refine ⟨i - J.lo, j - J.lo, mem_localEligible.mpr ⟨?_, by simpa [hei]⟩, ?_, ?_,
      by simpa [hei], by simpa [hej]⟩
    · dsimp [Window.length]; omega
    · dsimp [Window.length]; omega
    · apply (consecutiveActive_shift x J.lo _ _).2
      simpa [hei, hej] using hij

/-- Both sign channels together are precisely the eligible reset predicate. -/
def windowResetTest (J : Window) (S : Finset ℕ) (x : ℕ → LazyLetter) : Bool :=
  Infix.inf (3 * J.length) (windowCode J S false x) ||
    Infix.inf (3 * J.length) (windowCode J S true x)

/-- Exact Boolean semantics, without a reset-free promise. -/
theorem windowResetTest_eq_true (J : Window) (S : Finset ℕ) (x : ℕ → LazyLetter) :
    windowResetTest J S x = true ↔ ∃ i, IsEligibleReset x J S i := by
  rw [windowResetTest, Bool.or_eq_true, windowCode_inf_iff, windowCode_inf_iff]
  constructor
  · rintro (⟨i, j, hi, hj, hij, hxi, hxj⟩ | ⟨i, j, hi, hj, hij, hxi, hxj⟩)
    all_goals exact ⟨i, hi, j, hj, hij, hxi.trans hxj.symm⟩
  · rintro ⟨i, hi, j, hj, hij, he⟩
    cases hx : x i with
    | none => exact False.elim (hij.2.1 hx)
    | some b =>
      cases b
      · exact Or.inl ⟨i, j, hi, hj, hij, hx, he.symm.trans hx⟩
      · exact Or.inr ⟨i, j, hi, hj, hij, hx, he.symm.trans hx⟩

/-- Nonzero reset count is exactly what the total encoded test decides. -/
theorem windowResetTest_count (J : Window) (S : Finset ℕ) (x : ℕ → LazyLetter) :
    windowResetTest J S x = true ↔ 0 < eligibleResetCount x J S := by
  rw [windowResetTest_eq_true, eligibleResetCount, Finset.card_pos]
  simp only [Finset.Nonempty, mem_eligibleResets]

/-- Distinct physical reset starts give distinct clean-witness starts.
In particular, consecutive equal letters such as `+++` retain both resets. -/
theorem eligible_witness_start_injective : Function.Injective (fun i : ℕ => 3 * i + 2) := by
  intro i j h
  dsimp at h
  omega

/-- The endpoint code carries the physical pair, rather than only its existence. -/
theorem eligible_witness_pair_injective :
    Function.Injective (fun ij : ℕ × ℕ => (3 * ij.1 + 2, 3 * ij.2)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  constructor <;> omega

end MonoidProduct.M2
