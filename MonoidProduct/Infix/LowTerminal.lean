import MonoidProduct.Infix.SeparatorStructure
import QuantumQueryComplexity.Scan.Potential

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A bounded-change low-count terminal solver

The scan halts at a clean pair or at the M-th two. Until then it remembers a
pending two and clears it at a one. It changes at most twice per two, so its
quantum query cost is O_M(sqrt n). This replaces enumeration and separate gap
tests in the low-count branch by a single existing bounded-change scan.
-/
namespace MonoidProduct.Infix
open QuantumQueryComplexity

/-- Count twos strictly before the prefix boundary. -/
def prefixTwo {n : ℕ} (x : Word n) (t : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < t ∧ x i = 2 then 1 else 0

/-- A clean witness contained in a prefix. -/
def PrefixWitness {n : ℕ} (x : Word n) (t : ℕ) : Prop :=
  ∃ l r, r.val < t ∧ IsWitness x l r

/-- A pending two followed only by zeros up to the prefix boundary. -/
def TailTwo {n : ℕ} (x : Word n) (t : ℕ) (i : Fin n) : Prop :=
  i.val < t ∧ x i = 2 ∧ ∀ q : Fin n, i < q → q.val < t → x q = 0

/-- Prefix counts are monotone. -/
theorem prefixTwo_mono {n : ℕ} (x : Word n) : Monotone (prefixTwo x) := by
  intro s t hst
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : i.val < s ∧ x i = 2
  · simp [hs, show i.val < t ∧ x i = 2 from ⟨lt_of_lt_of_le hs.1 hst, hs.2⟩]
  · simp [hs]

/-- One new coordinate contributes exactly its two-indicator. -/
theorem prefixTwo_succ {n : ℕ} (x : Word n) (i : Fin n) :
    prefixTwo x (i.val + 1) = prefixTwo x i.val + if x i = 2 then 1 else 0 := by
  have he (j : Fin n) : (if j.val < i.val + 1 ∧ x j = 2 then 1 else 0) =
      (if j.val < i.val ∧ x j = 2 then 1 else 0) +
      (if j = i then (if x i = 2 then 1 else 0) else 0) := by
    by_cases hji : j = i
    · subst j; simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < i.val <;> by_cases hx : x j = 2 <;>
        simp [hji, hlt, hx, show j.val < i.val + 1 ↔ j.val < i.val by omega]
  unfold prefixTwo
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

/-- The full prefix count agrees with the original marked count. -/
theorem prefixTwo_full {n : ℕ} (x : Word n) : prefixTwo x n = twoCount x := by
  unfold prefixTwo twoCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [i.isLt, true_and]

/-- Prefix witnesses extend only by making the new two the right endpoint. -/
theorem prefixWitness_succ {n : ℕ} (x : Word n) (i : Fin n) :
    PrefixWitness x (i.val + 1) ↔ PrefixWitness x i.val ∨
      (x i = 2 ∧ ∃ l, TailTwo x i.val l) := by
  constructor
  · rintro ⟨l, r, hri, hw⟩
    by_cases hr : r.val < i.val
    · exact Or.inl ⟨l, r, hr, hw⟩
    · have hre : r = i := Fin.ext (by omega)
      subst r
      exact Or.inr ⟨hw.2.2.1, l, hw.1, hw.2.1, hw.2.2.2⟩
  · rintro (⟨l, r, hr, hw⟩ | ⟨hi, l, hl, hlx, hz⟩)
    · exact ⟨l, r, by omega, hw⟩
    · exact ⟨l, i, by omega, hl, hlx, hi, hz⟩

/-- Pending twos either begin at the new coordinate or extend through a zero. -/
theorem tailTwo_succ {n : ℕ} (x : Word n) (i j : Fin n) :
    TailTwo x (i.val + 1) j ↔ (j = i ∧ x i = 2) ∨
      (TailTwo x i.val j ∧ x i = 0) := by
  constructor
  · rintro ⟨hj, hjx, hz⟩
    by_cases hji : j = i
    · exact Or.inl ⟨hji, hji ▸ hjx⟩
    · have hlt : j < i := by
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        change j.val < i.val
        omega
      exact Or.inr ⟨⟨hlt, hjx, fun q hq hqi => hz q hq (by omega)⟩, hz i hlt (by omega)⟩
  · rintro (⟨hji, hi⟩ | ⟨⟨hj, hjx, hz⟩, hi⟩)
    · subst j
      refine ⟨by omega, hi, ?_⟩
      intro q hq hqi
      change i.val < q.val at hq
      omega
    · refine ⟨by omega, hjx, ?_⟩
      intro q hjq hqi
      by_cases hq : q.val < i.val
      · exact hz q hjq hq
      · have hqe : q = i := Fin.ext (by omega)
        simpa only [hqe] using hi

/-- Finite low-count scan state. `running c p` has seen exactly `c` twos. -/
inductive LowState (n M : ℕ) where
  | running (count : Fin M) (pending : Option (Fin n))
  | pair (left right : Fin n)
  | overflow
  deriving DecidableEq, Fintype

/-- The terminal scan stops at a clean pair or the M-th two. -/
def lowStep {n M : ℕ} (i : Fin n) : LowState n M → Fin 3 → LowState n M
  | .running c p, a =>
      if a = 2 then
        match p with
        | some l => .pair l i
        | none => if h : c.val + 1 < M then .running ⟨c.val + 1, h⟩ (some i) else .overflow
      else if a = 1 then .running c none else .running c p
  | s, _ => s

/-- The initial state has no twos and no pending endpoint. -/
def lowInitial (n : ℕ) {M : ℕ} (hM : 0 < M) : LowState n M := .running ⟨0, hM⟩ none

/-- A state change spends at least one unit of a fixed `2M` potential. -/
def lowPotential {n M : ℕ} : LowState n M → ℕ
  | .running c p => 2 * (M - c.val) + if p.isSome then 1 else 0
  | _ => 0

/-- Every changed transition strictly decreases the potential. -/
theorem lowPotential_step {n M : ℕ} (i : Fin n) (s : LowState n M) (a : Fin 3) :
    lowPotential (lowStep i s a) ≤ lowPotential s ∧
      (lowStep i s a ≠ s → lowPotential (lowStep i s a) < lowPotential s) := by
  cases s with
  | pair l r => simp [lowStep]
  | overflow => simp [lowStep]
  | running c p =>
      have hc := c.isLt
      cases p with
      | none =>
          by_cases ha2 : a = 2
          · simp only [lowStep, ha2, ite_true]
            split_ifs with h
            · simp [lowPotential]; omega
            · simp [lowPotential]
          · by_cases ha1 : a = 1 <;> simp [lowStep, ha2, ha1]
      | some l =>
          by_cases ha2 : a = 2
          · simp [lowStep, ha2, lowPotential]
          · by_cases ha1 : a = 1
            · simp [lowStep, ha1, lowPotential]
            · simp [lowStep, ha2, ha1]

/-- Uniformly over all words, this scan changes at most `2M` times. -/
theorem low_changeCount {n M : ℕ} (hM : 0 < M) (x : Word n) :
    changeCount (lowInitial n hM) lowStep x ≤ 2 * M := by
  have h := changeCount_le_of_potential (lowInitial n hM) lowStep x lowPotential
    (fun i => by rw [scanState_succ_fin]; exact (lowPotential_step i _ _).1)
    (fun i hi => by
      rw [scanState_succ_fin] at hi ⊢
      exact (lowPotential_step i _ _).2 hi)
  apply h.trans
  simp [lowInitial, lowPotential]

/-- Read out ZERO, a correctly ordered PAIR, or FAIL. -/
def lowOutput {n M : ℕ} : LowState n M → SeparatorLabel n
  | .running _ _ => .ZERO
  | .pair l r => if h : l < r then .PAIR l r h else .FAIL
  | .overflow => .FAIL

/-- The bounded-change theorem gives an actual dual for the full low-count
terminal output, with no promise restriction. -/
theorem hasDual_lowTerminal {n M : ℕ} (hM : 0 < M) :
    HasDual (fun x : Word n => lowOutput (scanState (lowInitial n hM) lowStep x n))
      (8 * Real.sqrt ((n : ℝ) * (2 * M : ℕ))) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    hasDual_scan (q₀ := lowInitial n hM) (δ := lowStep) lowOutput (low_changeCount hM)

/-- Semantic invariant of the low-count scan. -/
def LowInv {n M : ℕ} (x : Word n) (t : ℕ) : LowState n M → Prop
  | .running c p => prefixTwo x t = c.val ∧ ¬ PrefixWitness x t ∧
      ∀ j, TailTwo x t j ↔ p = some j
  | .pair l r => IsWitness x l r
  | .overflow => M ≤ prefixTwo x t

/-- The exact scan invariant is preserved by a physical symbol transition. -/
theorem lowInv_step {n M : ℕ} (x : Word n) (i : Fin n) (s : LowState n M)
    (h : LowInv x i.val s) : LowInv x (i.val + 1) (lowStep i s (x i)) := by
  cases s with
  | pair l r => exact h
  | overflow => exact h.trans (prefixTwo_mono x (by omega))
  | running c p =>
      rcases h with ⟨hc, hw, ht⟩
      by_cases hx2 : x i = 2
      · cases p with
        | some l =>
            have hl := (ht l).2 rfl
            simpa only [lowStep, hx2, ite_true, LowInv] using
              (show IsWitness x l i from ⟨hl.1, hl.2.1, hx2, hl.2.2⟩)
        | none =>
            have hn : ¬ ∃ l, TailTwo x i.val l := by
              rintro ⟨l, hl⟩
              simpa using (ht l).1 hl
            have hw' : ¬ PrefixWitness x (i.val + 1) := by
              rw [prefixWitness_succ]
              simp [hw, hn]
            have hc' : prefixTwo x (i.val + 1) = c.val + 1 := by
              rw [prefixTwo_succ, hc, ite_eq_left hx2]
            simp only [lowStep, hx2, ite_true]
            split_ifs with hh
            · refine ⟨hc', hw', ?_⟩
              intro j
              rw [tailTwo_succ]
              simp [hx2, eq_comm]
            · exact (by dsimp [LowInv]; omega)
      · by_cases hx1 : x i = 1
        · simp only [lowStep, ite_eq_right hx2, ite_eq_left hx1]
          refine ⟨?_, ?_, ?_⟩
          · simpa only [prefixTwo_succ, ite_eq_right hx2, Nat.add_zero] using hc
          · simpa only [prefixWitness_succ, hx2, false_and, or_false] using hw
          · intro j
            rw [tailTwo_succ]
            have hzero : x i ≠ 0 := by rw [hx1]; decide
            simp [hx2, hzero]
        · have hx0 : x i = 0 := by
            have := (x i).isLt
            have hne1 : (x i).val ≠ 1 := fun hh => hx1 (Fin.ext hh)
            have hne2 : (x i).val ≠ 2 := fun hh => hx2 (Fin.ext hh)
            apply Fin.ext
            change (x i).val = 0
            omega
          simp only [lowStep, ite_eq_right hx2, ite_eq_right hx1]
          refine ⟨?_, ?_, ?_⟩
          · simpa only [prefixTwo_succ, ite_eq_right hx2, Nat.add_zero] using hc
          · simpa only [prefixWitness_succ, hx2, false_and, or_false] using hw
          · intro j
            rw [tailTwo_succ]
            simpa [hx0] using ht j

/-- The initial low-count state satisfies its semantic invariant. -/
theorem lowInv_initial {n M : ℕ} (hM : 0 < M) (x : Word n) :
    LowInv x 0 (lowInitial n hM) := by
  simp [LowInv, lowInitial, prefixTwo, PrefixWitness, TailTwo]

/-- Correctness holds at every prefix up to the input length. -/
theorem lowInv_scan {n M : ℕ} (hM : 0 < M) (x : Word n) (t : ℕ) (ht : t ≤ n) :
    LowInv x t (scanState (lowInitial n hM) lowStep x t) := by
  induction t with
  | zero => exact lowInv_initial hM x
  | succ t ih =>
      have htn : t < n := by omega
      rw [show t + 1 = (⟨t, htn⟩ : Fin n).val + 1 from rfl, scanState_succ_fin]
      exact lowInv_step x ⟨t, htn⟩ _ (ih (by omega))

/-- A full-prefix witness is exactly clean-infix acceptance. -/
theorem prefixWitness_full {n : ℕ} (x : Word n) :
    PrefixWitness x n ↔ inf n x = true := by
  simp only [PrefixWitness, inf_eq_true_iff, Fin.isLt, true_and]

/-- Whether the terminal scan has neither found a witness nor overflowed. -/
def lowRunning {n M : ℕ} : LowState n M → Bool
  | .running _ _ => true
  | _ => false

/-- The low-count scan decides exactly the ZERO validity predicate. -/
theorem lowRunning_eq_zeroValid {n M : ℕ} (hM : 0 < M) (x : Word n) :
    lowRunning (scanState (lowInitial n hM) lowStep x n) =
      decide (twoCount x < M ∧ inf n x = false) := by
  have hi := lowInv_scan hM x n le_rfl
  generalize hs : scanState (lowInitial n hM) lowStep x n = s at hi ⊢
  cases s with
  | running c p =>
      rcases hi with ⟨hc, hw, _⟩
      rw [prefixTwo_full] at hc
      have hm : twoCount x < M := hc ▸ c.isLt
      have hf : inf n x = false := Bool.eq_false_iff.mpr
        (fun h => hw ((prefixWitness_full x).2 h))
      simp [lowRunning, hm, hf]
  | pair l r =>
      have hf : inf n x = true := inf_eq_true_iff.mpr ⟨l, r, hi⟩
      simp [lowRunning, hf]
  | overflow =>
      have hm : ¬twoCount x < M := by
        change M ≤ prefixTwo x n at hi
        rw [prefixTwo_full] at hi
        omega
      simp [lowRunning, hm]

/-- Every nonfailure exact scan output is a valid terminal label. -/
theorem lowOutput_valid_or_fail {n M : ℕ} (hM : 0 < M) (x : Word n) :
    let p := lowOutput (scanState (lowInitial n hM) lowStep x n)
    p.Valid M x ∨ p = .FAIL := by
  have hi := lowInv_scan hM x n le_rfl
  have hz := lowRunning_eq_zeroValid hM x
  generalize hs : scanState (lowInitial n hM) lowStep x n = s at hi hz ⊢
  cases s with
  | running c p =>
      left
      change twoCount x < M ∧ inf n x = false
      exact of_decide_eq_true hz.symm
  | pair l r =>
      have hlr : l < r := hi.1
      simpa only [lowOutput, dite_eq_left hlr, SeparatorLabel.Valid, LowInv] using Or.inl hi
  | overflow => exact Or.inr rfl

/-- Below the threshold the exact low-count scan always gives a valid label. -/
theorem lowOutput_small_valid {n M : ℕ} (hM : 0 < M) (x : Word n)
    (hm : twoCount x < M) :
    (lowOutput (scanState (lowInitial n hM) lowStep x n)).Valid M x := by
  have hi := lowInv_scan hM x n le_rfl
  have hv := lowOutput_valid_or_fail hM x
  generalize hs : scanState (lowInitial n hM) lowStep x n = s at hi hv ⊢
  cases s with
  | running c p => exact hv.resolve_right (by simp [lowOutput])
  | pair l r => simpa only [lowOutput, dite_eq_left hi.1, SeparatorLabel.Valid, LowInv] using hi
  | overflow =>
      change M ≤ prefixTwo x n at hi
      rw [prefixTwo_full] at hi
      omega

/-- Low-count outputs never recurse, even on inputs above the threshold. -/
theorem lowOutput_terminal {n M : ℕ} (s : LowState n M) : (lowOutput s).Terminal := by
  cases s <;> simp only [lowOutput, SeparatorLabel.Terminal]
  split_ifs <;> trivial

/-- ZERO validity has a uniform square-root dual from the same scan. -/
theorem hasDual_zeroValid {n M : ℕ} (hM : 0 < M) :
    HasDual (fun x : Word n => decide (twoCount x < M ∧ inf n x = false))
      (8 * Real.sqrt ((n : ℝ) * (2 * M : ℕ))) := by
  have h := hasDual_scan (q₀ := lowInitial n hM) (δ := lowStep) lowRunning
    (low_changeCount hM)
  simpa only [lowRunning_eq_zeroValid, Nat.cast_mul, Nat.cast_ofNat] using h

end MonoidProduct.Infix


