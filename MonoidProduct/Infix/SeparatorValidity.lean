import MonoidProduct.Infix.LowTerminal
import MonoidProduct.Infix.SuccessorSearch
import MonoidProduct.Infix.Purification
import QuantumQueryComplexity.Pullback

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact label-validity duals

ZERO is the bounded-change terminal scan. PAIR is an all-symbol test on its
closed interval, and SPLIT is a one-coordinate test. These are ordinary total
Boolean duals, converted to PSD Gram matrices without an extra assumption.
-/
namespace MonoidProduct.Infix
open QuantumQueryComplexity

/-- Testing all local predicates reduces to the first violating position. -/
theorem hasDual_allPred {n : ℕ} (p : Fin n → Fin 3 → Bool) :
    HasDual (fun x : Word n => decide (∀ i, p i (x i) = true))
      (16 * Real.sqrt (n : ℝ)) := by
  have h := HasDual.postcomp (by positivity : 0 ≤ 8 * Real.sqrt (n : ℝ))
    (SuccessorSearch.hasDual_firstMarked (fun i a => !(p i a))) Option.isNone
  have he (x : Word n) :
      (SuccessorSearch.firstMarked (fun i a => !(p i a)) x).isNone =
        decide (∀ i, p i (x i) = true) := by
    apply Bool.eq_iff_iff.mpr
    simp [Option.isNone_iff_eq_none, SuccessorSearch.firstMarked_none]
  simpa only [he, show (2 : ℝ) * (8 * Real.sqrt (n : ℝ)) =
    16 * Real.sqrt (n : ℝ) by ring] using h

/-- The closed interval of a potential pair, including both endpoint queries. -/
def pairWidth {n : ℕ} (l r : Fin n) : ℕ := r.val - l.val + 1

/-- Embed an interval coordinate into the physical word. -/
def pairEmb {n : ℕ} (l r : Fin n) (hlr : l < r) (j : Fin (pairWidth l r)) : Fin n :=
  ⟨l.val + j.val, by
    have := j.isLt
    have := r.isLt
    dsimp [pairWidth] at *
    change l.val < r.val at hlr
    omega⟩

/-- The interval embedding is injective. -/
theorem pairEmb_injective {n : ℕ} (l r : Fin n) (hlr : l < r) :
    Function.Injective (pairEmb l r hlr) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg (fun z : Fin n => z.val) he
  dsimp [pairEmb] at hh
  omega

/-- Endpoints must be twos; strictly interior symbols must be zeros. -/
def pairPred {n : ℕ} (l r : Fin n) (j : Fin (pairWidth l r)) (a : Fin 3) : Bool :=
  if j.val = 0 ∨ j.val + 1 = pairWidth l r then decide (a = 2) else decide (a = 0)

/-- The local all-symbol predicate is exactly clean-pair validity. -/
theorem pairPred_iff {n : ℕ} (l r : Fin n) (hlr : l < r) (x : Word n) :
    (∀ j, pairPred l r j (x (pairEmb l r hlr j)) = true) ↔ IsWitness x l r := by
  have hlt : l.val < r.val := hlr
  have hw : 0 < pairWidth l r := by dsimp [pairWidth]; omega
  constructor
  · intro h
    have hl := h ⟨0, hw⟩
    have hr := h ⟨r.val - l.val, by dsimp [pairWidth]; omega⟩
    have her : l.val + (r.val - l.val) = r.val := by omega
    refine ⟨hlr, ?_, ?_, ?_⟩
    · simpa [pairPred, pairEmb] using hl
    · simpa [pairPred, pairEmb, pairWidth, her] using hr
    · intro q hlq hqr
      have hlq' : l.val < q.val := hlq
      have hqr' : q.val < r.val := hqr
      have heq : l.val + (q.val - l.val) = q.val := by omega
      have hj : q.val - l.val < pairWidth l r := by dsimp [pairWidth]; omega
      have hq := h ⟨q.val - l.val, hj⟩
      have hnot : ¬ (q.val - l.val = 0 ∨ q.val - l.val + 1 = pairWidth l r) := by
        dsimp [pairWidth]; omega
      simpa [pairPred, pairEmb, hnot, heq] using hq
  · rintro ⟨_, hl, hr, hz⟩ j
    by_cases hj0 : j.val = 0
    · simpa [pairPred, pairEmb, hj0] using hl
    · by_cases hjr : j.val + 1 = pairWidth l r
      · have he : l.val + j.val = r.val := by dsimp [pairWidth] at hjr; omega
        simpa [pairPred, pairEmb, hjr, he] using hr
      · have hj := j.isLt
        have hleft : l < pairEmb l r hlr j := by
          change l.val < l.val + j.val
          omega
        have hright : pairEmb l r hlr j < r := by
          change l.val + j.val < r.val
          dsimp [pairWidth] at hj hjr
          omega
        simpa [pairPred, hj0, hjr] using hz (pairEmb l r hlr j) hleft hright

/-- Pair validity costs only the square root of its physical interval width. -/
theorem hasDual_pairValid {n : ℕ} (l r : Fin n) (hlr : l < r) :
    HasDual (fun x : Word n => decide (IsWitness x l r))
      (16 * Real.sqrt (pairWidth l r : ℝ)) := by
  have h := (hasDual_allPred (pairPred l r)).pullback (pairEmb_injective l r hlr)
  apply h.ofEq
  intro x
  simp only [pullbackFun]
  simp only [pairPred_iff]

/-- Every total dual supplies an exact PSD validity Gram at the same cost. -/
theorem exists_validityGram {n : ℕ} {f : Word n → Bool} {c : ℝ}
    (h : HasDual f c) :
    ∃ G : Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ,
      G.PosSemidef ∧
      (∀ x y, gramROn id G x y = if f x = f y then 0 else 1) ∧
      (∀ b x, gramCostOn G b x ≤ c) := by
  obtain ⟨K, hK, P, hP⟩ := h
  let := hK
  refine ⟨gramOfDual P, gramOfDual_posSemidef P, ?_, ?_⟩
  · intro x y
    exact congrFun₂ (gramR_gramOfDual P) x y
  · intro b x
    exact gramCost_gramOfDual_le hP b x

/-- A split is verified by a single physical coordinate, at constant dual cost. -/
theorem hasDual_splitValid {n : ℕ} (k : Fin n) :
    HasDual (fun x : Word n => decide (x k = 1)) 16 := by
  have h := (hasDual_allPred (n := 1) (fun _ a => decide (a = 1))).pullback
    (e := fun _ : Fin 1 => k) (fun _ _ _ => Subsingleton.elim _ _)
  convert h using 1 <;> simp <;> rfl

/-- Uniform label-verification cost; pair costs keep their physical width. -/
noncomputable def validityCost {n : ℕ} (M : ℕ) : SeparatorLabel n → ℝ
  | .ZERO => 8 * Real.sqrt ((n : ℝ) * (2 * M : ℕ))
  | .PAIR l r _ => 16 * Real.sqrt (pairWidth l r : ℝ)
  | .SPLIT _ => 16
  | .FAIL => 0

/-- Every label-verification cost is nonnegative. -/
theorem validityCost_nonneg {n : ℕ} (M : ℕ) (p : SeparatorLabel n) :
    0 ≤ validityCost M p := by
  cases p <;> dsimp [validityCost] <;> positivity

/-- All exact validity predicates have the required total Boolean duals. -/
theorem hasDual_labelValid {n M : ℕ} (hM : 0 < M) (p : SeparatorLabel n) :
    HasDual (fun x : Word n => decide (p.Valid M x)) (validityCost M p) := by
  classical
  cases p with
  | ZERO => exact hasDual_zeroValid hM
  | PAIR l r hlr => exact hasDual_pairValid l r hlr
  | SPLIT k => exact hasDual_splitValid k
  | FAIL =>
      simpa only [SeparatorLabel.Valid, decide_false, validityCost] using
        (hasDual_const (f := fun _ : Word n => false) (fun _ _ => rfl))

end MonoidProduct.Infix

