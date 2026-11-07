import MonoidProduct.Infix.VerifiedSearchIndexed
import QuantumQueryComplexity.Scan.Potential
import QuantumQueryComplexity.Quantum.UniformHasDual
import QuantumQueryComplexity.Quantum.Plurality
import QuantumQueryComplexity.Quantum.PostQuery

/-!
# Verified minimum-position search from a one-change scan

The first marked physical position is a one-change scan, so the existing
cardinality-free dual extraction provides a concrete square-root-query
algorithm. One additional physical query verifies the returned candidate.
-/
set_option synthInstance.maxSize 100000
namespace MonoidProduct.Infix.SuccessorSearch
open QuantumQueryComplexity
variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {n : ℕ}

/-- Remember the first physical position satisfying a known predicate. -/
def firstStep (p : Fin n → σ → Bool) (i : Fin n) (q : Option (Fin n)) (a : σ) :
    Option (Fin n) := q.elim (if p i a then some i else none) some

/-- The first marked position, or `none` if no position is marked. -/
def firstMarked (p : Fin n → σ → Bool) (x : Fin n → σ) : Option (Fin n) :=
  scanState none (firstStep p) x n

/-- The first-mark scan has at most one state change and therefore cost `8√n`. -/
theorem hasDual_firstMarked (p : Fin n → σ → Bool) :
    HasDual (firstMarked p) (8 * Real.sqrt (n : ℝ)) := by
  have h := hasDual_scan (n := n) (q₀ := (none : Option (Fin n)))
    (δ := firstStep p) id (C := 1) (fun x => by
      refine (changeCount_le_of_potential none (firstStep p) x
        (fun q => q.elim 1 (fun _ => 0)) ?_ ?_).trans ?_
      · intro i
        rw [scanState_succ_fin]
        cases hq : scanState none (firstStep p) x i with
        | none => cases hp : p i (x i) <;> simp [firstStep, hp]
        | some j => simp [firstStep]
      · intro i hne
        rw [scanState_succ_fin] at hne ⊢
        cases hq : scanState none (firstStep p) x i with
        | none =>
          rw [hq] at hne
          cases hp : p i (x i) <;> simp_all [firstStep]
        | some j =>
          rw [hq] at hne
          exact (hne rfl).elim
      · simp)
  refine (h.ofEq (g := firstMarked p) (fun x => rfl)).mono ?_
  simp

/-- Exact scan invariant: no hit means every preceding position is unmarked;
a recorded hit is marked and precedes every other marked position. -/
theorem firstStep_spec (p : Fin n → σ → Bool) (x : Fin n → σ) (t : ℕ) :
    (scanState none (firstStep p) x t = none ↔
      ∀ i : Fin n, (i : ℕ) < t → p i (x i) = false) ∧
    (∀ i : Fin n, scanState none (firstStep p) x t = some i →
      (i : ℕ) < t ∧ p i (x i) = true ∧ ∀ j : Fin n, j < i → p j (x j) = false) := by
  induction t with
  | zero => simp [scanState_zero]
  | succ t ih =>
    by_cases ht : t < n
    · rw [scanState, dif_pos ht]
      let i : Fin n := ⟨t, ht⟩
      cases hq : scanState none (firstStep p) x t with
      | none =>
        have hall := ih.1.mp hq
        cases hp : p i (x i) with
        | false =>
          simp only [firstStep, Option.elim_none,
            show p ⟨t, ht⟩ (x ⟨t, ht⟩) = false from hp]
          simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_implies,
            implies_true, and_true, true_iff]
          intro j hj
          by_cases hjt : (j : ℕ) < t
          · exact hall j hjt
          · have hji : j = i := Fin.ext (by dsimp [i]; omega)
            simpa [hji] using hp
        | true =>
          simp only [firstStep, Option.elim_none, show p ⟨t, ht⟩ (x ⟨t, ht⟩) = true from hp,
            ite_true, Option.some_ne_none, false_iff, Option.some.injEq]
          constructor
          · intro h
            have hbad := h i (by dsimp [i]; omega)
            rw [hp] at hbad
            contradiction
          · intro j hij
            have hji : j = i := hij.symm
            subst j
            exact ⟨by dsimp [i]; omega, hp, fun j hj => hall j (by exact hj)⟩
      | some i =>
        obtain ⟨hit, him, hmin⟩ := ih.2 i hq
        simp only [firstStep, Option.elim_some, Option.some_ne_none, false_iff, Option.some.injEq]
        constructor
        · intro h
          have hbad := h i (by omega)
          rw [him] at hbad
          contradiction
        · intro j hij
          subst j
          exact ⟨by omega, him, hmin⟩
    · rw [scanState_succ_of_not_lt _ _ _ ht]
      refine ⟨⟨fun h i _ => ih.1.mp h i (by omega), fun h => ih.1.mpr (fun i hi => h i (by omega))⟩, ?_⟩
      intro i hi
      obtain ⟨hit, him, hmin⟩ := ih.2 i hi
      exact ⟨by omega, him, hmin⟩

/-- A first-mark output is precisely a marked position with no earlier mark. -/
theorem firstMarked_some (p : Fin n → σ → Bool) (x : Fin n → σ) (i : Fin n)
    (hi : firstMarked p x = some i) :
    p i (x i) = true ∧ ∀ j : Fin n, j < i → p j (x j) = false :=
  (firstStep_spec p x n).2 i hi |>.2

/-- A marked position with no earlier mark is the scan's output. -/
theorem firstMarked_eq_some (p : Fin n → σ → Bool) (x : Fin n → σ) (i : Fin n)
    (hi : p i (x i) = true) (hbefore : ∀ j : Fin n, j < i → p j (x j) = false) :
    firstMarked p x = some i := by
  cases h : firstMarked p x with
  | none =>
    have hf := (firstStep_spec p x n).1.mp h i i.isLt
    rw [hi] at hf
    contradiction
  | some j =>
    obtain ⟨hj, hmin⟩ := firstMarked_some p x j h
    have hji : j = i := by
      rcases lt_trichotomy j i with hlt | heq | hgt
      · have hf := hbefore j hlt
        rw [hj] at hf
        contradiction
      · exact heq
      · have hf := hmin i hgt
        rw [hi] at hf
        contradiction
    rw [hji]

/-- The scan returns `none` exactly when the window has no mark. -/
theorem firstMarked_none (p : Fin n → σ → Bool) (x : Fin n → σ) :
    firstMarked p x = none ↔ ∀ i, p i (x i) = false := by
  exact (firstStep_spec p x n).1.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

/-- A concrete fixed-budget native-oracle algorithm computes the true minimum
with error at most `1/6561`. This uses 64-fold plurality amplification of the
existing one-change scan extraction. -/
theorem exists_rawMinimum (hn : 0 < n) (p : Fin n → σ → Bool) :
    ∃ T : OTrial (Fin n) σ (Fin n),
      (T.q : ℝ) ≤ 4718592 * Real.sqrt (n : ℝ) ∧
      ∀ x, 1 - (1 / 6561 : ℝ) ≤ T.pr x (firstMarked p x) := by
  obtain ⟨K, hK, P, hP⟩ := (hasDual_firstMarked p).hasDualOn
  letI := hK
  letI := Classical.decEq K
  obtain ⟨q, hq, hcost⟩ := exists_algorithm_of_dualPairOn_uniform P hP (by positivity)
  obtain ⟨W, hW, hdW, A, hA⟩ := hq
  letI := hW
  letI := hdW
  obtain ⟨W', hW', hdW', A', hA'⟩ := amplify_plurality
    (show ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) σ (Option (Fin n)) W),
      ComputesWithErrorOn A q id (firstMarked p) (1 / 16) from
      ⟨W, inferInstance, inferInstance, A, hA⟩) 63
  letI := hW'
  letI := hdW'
  refine ⟨⟨W', A', 64 * q⟩, ?_, ?_⟩
  · have hs : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.2 (by exact_mod_cast hn)
    norm_num [uniformExtractionConstant] at hcost
    change ((64 * q : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  · intro x
    have h := hA' x
    have he : ((1 + (1 / 16 : ℝ)) ^ 64 / 2 ^ 32) ≤ 1 / 6561 := by norm_num
    change 1 - ((1 + (1 / 16 : ℝ)) ^ 64 / 2 ^ 32) ≤ A'.prob x (64 * q) _ at h
    change 1 - (1 / 6561 : ℝ) ≤ A'.prob x (64 * q) _
    linarith

/-- Select the concrete amplified minimum-finding algorithm supplied above. -/
noncomputable def rawMinimum (hn : 0 < n) (p : Fin n → σ → Bool) :
    OTrial (Fin n) σ (Fin n) := Classical.choose (exists_rawMinimum hn p)

/-- Its deterministic native physical-query cap. -/
theorem rawMinimum_cap (hn : 0 < n) (p : Fin n → σ → Bool) :
    ((rawMinimum hn p).q : ℝ) ≤ 4718592 * Real.sqrt (n : ℝ) :=
  (Classical.choose_spec (exists_rawMinimum hn p)).1

/-- Its bounded-error guarantee is for the true first marked position. -/
theorem rawMinimum_correct (hn : 0 < n) (p : Fin n → σ → Bool) (x : Fin n → σ) :
    1 - (1 / 6561 : ℝ) ≤ (rawMinimum hn p).pr x (firstMarked p x) :=
  (Classical.choose_spec (exists_rawMinimum hn p)).2 x

/-- Verify a candidate with the one freshly queried physical symbol. -/
def verifyDec (p : Fin n → σ → Bool) (o : Option (Fin n))
    (ans : Fin 1 → Option σ) : Option (Fin n) :=
  match o, ans 0 with
  | some i, some a => if p i a then some i else none
  | _, _ => none

/-- Physical verification costs one additional query, idle on a `none` candidate. -/
noncomputable def verifyTrial (p : Fin n → σ → Bool) (T : OTrial (Fin n) σ (Fin n)) :
    OTrial (Fin n) σ (Fin n) where
  W := PQWork (Fin n) σ T.W 1
  alg := T.alg.postQuery (fun o (_ : Fin 1) => o) T.q (verifyDec p)
  q := T.q + 1

/-- Verification is the identity on a truly marked candidate. -/
theorem verifyDec_marked (p : Fin n → σ → Bool) (x : Fin n → σ) (i : Fin n)
    (hi : p i (x i) = true) :
    verifyDec p (some i) (fun _ => Option.map x (some i)) = some i := by
  simp [verifyDec, hi]

/-- An output of the verification wrapper with positive probability is genuinely marked. -/
theorem verifyTrial_verified (p : Fin n → σ → Bool) (T : OTrial (Fin n) σ (Fin n))
    (x : Fin n → σ) (i : Fin n) (hi : p i (x i) = false) :
    (verifyTrial p T).pr x (some i) = 0 := by
  apply le_antisymm _ ((verifyTrial p T).pr_nonneg x (some i))
  by_contra h
  have hp : 0 < (verifyTrial p T).pr x (some i) := by linarith
  obtain ⟨o, ho⟩ := postQuery_exists_of_pos T.alg (fun o (_ : Fin 1) => o) T.q
    (verifyDec p) x (some i) hp
  cases o with
  | none => simp [verifyDec] at ho
  | some j =>
    simp only [Option.map_some, verifyDec] at ho
    split_ifs at ho with hj
    · have hji : j = i := Option.some.inj ho
      subst j
      simp [hi] at hj

/-- Verification cannot reduce the probability of any genuinely marked candidate. -/
theorem verifyTrial_prob_marked (p : Fin n → σ → Bool) (T : OTrial (Fin n) σ (Fin n))
    (x : Fin n → σ) (i : Fin n) (hi : p i (x i) = true) :
    T.pr x (some i) ≤ (verifyTrial p T).pr x (some i) := by
  have h := sum_prob_le_postQuery T.alg (fun o (_ : Fin 1) => o) T.q
    (verifyDec p) x {some i} {some i} (by
      intro o ho
      have he : o = some i := Finset.mem_singleton.mp ho
      subst o
      simpa using verifyDec_marked p x i hi)
  simpa only [Finset.sum_singleton, OTrial.pr, verifyTrial] using h

/-- The verified minimum finder used in a physical successor window. -/
noncomputable def minimum (hn : 0 < n) (p : Fin n → σ → Bool) : OTrial (Fin n) σ (Fin n) :=
  verifyTrial p (rawMinimum hn p)

/-- The verified minimum finder retains a deterministic `4718593√n` cap. -/
theorem minimum_cap (hn : 0 < n) (p : Fin n → σ → Bool) :
    ((minimum hn p).q : ℝ) ≤ 4718593 * Real.sqrt (n : ℝ) := by
  have h := rawMinimum_cap hn p
  have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  change (((rawMinimum hn p).q + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

/-- The verified minimum finder never returns a false positive. -/
theorem minimum_verified (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (i : Fin n) (hi : p i (x i) = false) :
    (minimum hn p).pr x (some i) = 0 :=
  verifyTrial_verified p _ x i hi

/-- On a nonempty marked window, the true minimum is returned with probability
at least `1−1/6561`; incorrect checked positions are still allowed. -/
theorem minimum_correct (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (i : Fin n) (hi : firstMarked p x = some i) :
    1 - (1 / 6561 : ℝ) ≤ (minimum hn p).pr x (some i) := by
  have h := rawMinimum_correct hn p x
  rw [hi] at h
  exact h.trans (verifyTrial_prob_marked p _ x i (firstMarked_some p x i hi).1)

/-- An empty marked window returns `none` with certainty, because every
candidate is physically checked. -/
theorem minimum_empty (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (hx : ∀ i, p i (x i) = false) :
    (minimum hn p).pr x none = 1 := by
  have hs := (minimum hn p).sum_pr x
  rw [Fintype.sum_option] at hs
  have hz : ∑ i, (minimum hn p).pr x (some i) = 0 :=
    Finset.sum_eq_zero (fun i _ => minimum_verified hn p x i (hx i))
  linarith

/-- The verified minimum finder computes the exact first-mark function on every
input, with no error at all on empty marked windows. -/
theorem minimum_correct_output (hn : 0 < n) (p : Fin n → σ → Bool) (x : Fin n → σ) :
    1 - (1 / 6561 : ℝ) ≤ (minimum hn p).pr x (firstMarked p x) := by
  cases h : firstMarked p x with
  | none => rw [minimum_empty hn p x ((firstMarked_none p x).mp h)]; norm_num
  | some i => exact minimum_correct hn p x i h

/-- Nonempty physical successor windows have a concrete, checked minimum finder
with a deterministic square-root cap and error below `2⁻¹⁰`. -/
theorem minimum_guarantees (hn : 0 < n) (p : Fin n → σ → Bool) :
    ((minimum hn p).q : ℝ) ≤ 4718593 * Real.sqrt (n : ℝ) ∧
    (∀ x i, p i (x i) = false → (minimum hn p).pr x (some i) = 0) ∧
    (∀ x, 1 - (1 / 6561 : ℝ) ≤ (minimum hn p).pr x (firstMarked p x)) :=
  ⟨minimum_cap hn p, fun x i hi => minimum_verified hn p x i hi,
    minimum_correct_output hn p⟩

end MonoidProduct.Infix.SuccessorSearch
