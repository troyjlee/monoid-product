import MonoidProduct.Dyck.M2.EligibleFinderSuccessor
import MonoidProduct.Dyck.M2.ResetWitnessEndpoints

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual authenticated rightmost-active eligible search -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Depth-amplified verified first-active search on a public logical list. -/
noncomputable def finderMinimum {k : ℕ} (hk : 0 < k) (t : ℕ) :
    Preparation (Fin k) LazyLetter (Option (Fin k)) :=
  minimumRepeat (Preparation.ofTrial (SuccessorSearch.minimum hk activePredicate)) (t + 1)

/-- Every returned logical pivot was physically verified active. -/
theorem finderMinimum_verified {k : ℕ} (hk : 0 < k) (t : ℕ) (y : M2Word k) (i : Fin k)
    (hi : 0 < (finderMinimum hk t).prob y (some i)) : y i ≠ none := by
  have h := minimumRepeat_verified _ _ _ _ hi
  by_contra hy
  have hz := SuccessorSearch.minimum_verified hk activePredicate y i (by simp [activePredicate, hy])
  rw [ofTrial_prob] at h
  rw [hz] at h
  exact (lt_irrefl _ h)

/-- Verified minimum search has the prescribed exponentially small true-minimum error. -/
theorem finderMinimum_correct {k : ℕ} (hk : 0 < k) (t : ℕ) (y : M2Word k) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤ (finderMinimum hk t).prob y (firstActive y) := by
  let P := Preparation.ofTrial (SuccessorSearch.minimum hk activePredicate)
  cases hf : firstActive y with
  | none =>
      have hempty := (firstActive_none y).mp hf
      have hz (i : Fin k) : (finderMinimum hk t).prob y (some i) = 0 := by
        by_contra h
        exact finderMinimum_verified hk t y i
          (lt_of_le_of_ne ((finderMinimum hk t).prob_nonneg y _) (Ne.symm h)) (hempty i)
      have hs := (finderMinimum hk t).sum_prob y
      simp only [Fintype.sum_option, hz, Finset.sum_const_zero, add_zero] at hs
      rw [hs]
      have hp : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
      linarith
  | some i =>
      have hfirst := firstActive_some y i hf
      have hmin : ∀ j, 0 < P.prob y (some j) → i ≤ j := by
        intro j hj
        by_contra hij
        have hjf : activePredicate j (y j) = false := by
          simp [activePredicate, hfirst.2 j (by omega)]
        have hz := SuccessorSearch.minimum_verified hk activePredicate y j hjf
        dsimp only [P] at hj
        rw [ofTrial_prob] at hj
        rw [hz] at hj
        exact (lt_irrefl _ hj)
      have he := minimumRepeat_failure P (t + 1) y i hmin
      have hc := SuccessorSearch.minimum_correct hk activePredicate y i hf
      have hp := pow_le_pow_left₀ (sub_nonneg.mpr (P.prob_le_one y (some i)))
        (show 1 - P.prob y (some i) ≤ 1 / 6561 by
          dsimp only [P]
          rw [ofTrial_prob]
          linarith) (t + 1)
      change 1 - (finderMinimum hk t).prob y (some i) = _ at he
      linarith

/-- Rightmost-active search uses only the public eligible list, in reversed order. -/
noncomputable def finderRightmost {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (Fin n)) :=
  ((finderMinimum hk t).pullback (fun i => e (Fin.rev i))).relabel
    (Option.map (fun i => e (Fin.rev i)))

/-- The exact rightmost specification is a classical first-active scan of the reversed list. -/
def canonicalRightmost {n k : ℕ} (e : Fin k → Fin n) (x : M2Word n) : Option (Fin n) :=
  (firstActive (fun i => x (e (Fin.rev i)))).map (fun i => e (Fin.rev i))

/-- Every returned physical pivot belongs to the public list and is physically active,
including all erroneous non-rightmost returns. -/
theorem finderRightmost_verified {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) (t : ℕ)
    (x : M2Word n) (i : Fin n) (hi : 0 < (finderRightmost hk e t).prob x (some i)) :
    i.val ∈ listMask e ∧ x i ≠ none := by
  obtain ⟨o, ho, he⟩ := relabel_support _ _ x (some i) hi
  cases o with
  | none => simp at he
  | some q =>
      have heq : e (Fin.rev q) = i := Option.some.inj he
      have hactive := finderMinimum_verified hk t (fun q => x (e (Fin.rev q))) q ho
      exact ⟨Finset.mem_image.mpr ⟨Fin.rev q, Finset.mem_univ _, congrArg Fin.val heq⟩,
        by simpa only [heq] using hactive⟩

/-- The actual public-list search returns its rightmost specification with depth error. -/
theorem finderRightmost_correct {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : Function.Injective e) (t : ℕ) (x : M2Word n) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤ (finderRightmost hk e t).prob x (canonicalRightmost e x) := by
  have he' : Function.Injective (fun i => e (Fin.rev i)) := he.comp Fin.rev_injective
  rw [finderRightmost, canonicalRightmost,
    relabel_prob_of_injective _ _ (Option.map_injective he'), pullback_prob]
  exact finderMinimum_correct hk t _

/-- The actual rightmost search has a deterministic logical-query cap of order `(t+1)√k`. -/
theorem finderRightmost_cost {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) (t : ℕ)
    (x : M2Word n) : (finderRightmost hk e t).cost x ≤
      (t + 1 : ℕ) * (4718593 * Real.sqrt (k : ℝ)) := by
  change (minimumRepeat _ (t + 1)).cost _ ≤ _
  rw [minimumRepeat_cost]
  exact mul_le_mul_of_nonneg_left (SuccessorSearch.minimum_cap hk activePredicate)
    (Nat.cast_nonneg _)

/-- For an increasing list, the exact specification is the rightmost active eligible coordinate. -/
theorem canonicalRightmost_spec {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (x : M2Word n) (i : Fin n) (hi : canonicalRightmost e x = some i) :
    RightmostEligible (extendWord x) (hostWindow n) (listMask e) i.val := by
  unfold canonicalRightmost at hi
  cases hf : firstActive (fun q => x (e (Fin.rev q))) with
  | none => simp [hf] at hi
  | some q =>
      simp only [hf, Option.map_some, Option.some.injEq] at hi
      subst i
      obtain ⟨hq, hbefore⟩ := firstActive_some (fun q => x (e (Fin.rev q))) q hf
      refine ⟨mem_eligibleActive.mpr ⟨mem_eligible.mpr
        ⟨Finset.mem_image.mpr ⟨Fin.rev q, Finset.mem_univ _, rfl⟩,
          Nat.zero_le _, (e (Fin.rev q)).isLt⟩, by simpa using hq⟩, ?_⟩
      intro j hj
      obtain ⟨hjE, hja⟩ := mem_eligibleActive.mp hj
      have hjS := (mem_eligible.mp hjE).1
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hjS
      subst j
      by_contra hle
      have hqr : Fin.rev q < r := he.lt_iff_lt.mp (by exact Nat.lt_of_not_ge hle)
      have hrq : Fin.rev r < q := by
        have := q.isLt
        have := r.isLt
        simp only [Fin.lt_def, Fin.val_rev] at *
        omega
      have hz := hbefore (Fin.rev r) hrq
      simp only [Fin.rev_rev] at hz
      exact hja (by simpa using hz)

/-- An absent exact rightmost pivot means no active eligible coordinate exists. -/
theorem canonicalRightmost_none {n k : ℕ} (e : Fin k → Fin n) (x : M2Word n)
    (hi : canonicalRightmost e x = none) :
    eligibleActive (extendWord x) (hostWindow n) (listMask e) = ∅ := by
  have hf : firstActive (fun q => x (e (Fin.rev q))) = none := Option.map_eq_none_iff.mp hi
  have hempty := (firstActive_none _).mp hf
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hiE, hia⟩ := mem_eligibleActive.mp hi
  have hiS := (mem_eligible.mp hiE).1
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hiS
  have hz := hempty (Fin.rev q)
  simp only [Fin.rev_rev] at hz
  exact hia (by simpa using hz)

end MonoidProduct.M2
