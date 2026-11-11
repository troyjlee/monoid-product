import MonoidProduct.Tropical.PurePaths
import Mathlib.Algebra.BigOperators.WithTop

set_option linter.style.header false

namespace MonoidProduct.PureTransitionCodes

/-- Original positions of the adjacent transitions, in state order. -/
abbrev Positions (k n : ℕ) := Fin k → Fin n

/-- Sum of the adjacent fields at the selected original positions. -/
noncomputable def weight {k n : ℕ} (A : Fin k → Fin n → Trop)
    (p : Positions k n) : Trop := ∑ r, A r (p r)

/-- Maximum over strictly increasing original transition positions. -/
noncomputable def value {k n : ℕ} (A : Fin k → Fin n → Trop) : Trop := by
  classical
  exact Finset.univ.sup fun p : Positions k n => if StrictMono p then weight A p else ⊥

/-- Every increasing tuple contributes its actual adjacent-field sum. -/
theorem weight_le_value {k n : ℕ} (A : Fin k → Fin n → Trop)
    (p : Positions k n) (hp : StrictMono p) : weight A p ≤ value A := by
  classical
  exact (by simpa [hp, value] using (Finset.le_sup (f := fun p : Positions k n =>
    if StrictMono p then weight A p else ⊥) (Finset.mem_univ p)))

/-- Bounding all increasing transition sums bounds the objective. -/
theorem value_le {k n : ℕ} (A : Fin k → Fin n → Trop) {v : Trop}
    (h : ∀ p : Positions k n, StrictMono p → weight A p ≤ v) : value A ≤ v := by
  classical
  apply Finset.sup_le
  intro p _
  split_ifs with hp
  · exact h p hp
  · exact bot_le

/-- A missing maximum means every increasing tuple contains a missing field. -/
theorem value_eq_bot_iff {k n : ℕ} (A : Fin k → Fin n → Trop) :
    value A = ⊥ ↔ ∀ p : Positions k n, StrictMono p → ∃ r, A r (p r) = ⊥ := by
  classical
  constructor
  · intro h p hp
    have hw := le_bot_iff.mp ((weight_le_value A p hp).trans h.le)
    simpa [weight, WithBot.sum_eq_bot_iff] using hw
  · intro h
    apply le_bot_iff.mp
    apply value_le
    intro p hp
    have hw : weight A p = ⊥ := by
      simpa [weight, WithBot.sum_eq_bot_iff] using h p hp
    exact hw.le

/-- Every nonmissing objective is attained by an increasing tuple. -/
theorem exists_attaining {k n : ℕ} (A : Fin k → Fin n → Trop)
    (hne : value A ≠ ⊥) : ∃ p : Positions k n, StrictMono p ∧ value A = weight A p := by
  classical
  have hn : (Finset.univ : Finset (Positions k n)).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    exact hne (by simp [value, he])
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hn
    (fun p : Positions k n => if StrictMono p then weight A p else ⊥)
  have hm : StrictMono p := by
    by_contra hm
    exact hne (by simpa [value, hm] using hp)
  exact ⟨p, hm, by simpa [value, hm] using hp⟩

/-- Base `n+1` code, with earlier transitions as more significant digits. -/
def radixCode {n : ℕ} : {k : ℕ} → Positions k n → ℕ
  | 0, _ => 0
  | k + 1, p => (p 0).val * (n + 1)^k + radixCode (fun r => p r.succ)

/-- Every code lies strictly below its public power-of-radix bound. -/
theorem radixCode_lt {k n : ℕ} (p : Positions k n) : radixCode p < (n + 1)^k := by
  induction k with
  | zero => simp [radixCode]
  | succ k ih =>
    have ht := ih (fun r => p r.succ)
    have hd := (p 0).isLt
    have hb : 0 < (n + 1)^k := pow_pos (by omega) _
    simp only [radixCode, pow_succ]
    nlinarith

/-- Code comparison separates the leading digit before comparing the tail. -/
theorem radixCode_succ_lt_iff {k n : ℕ} (p q : Positions (k + 1) n) :
    radixCode p < radixCode q ↔ p 0 < q 0 ∨
      (p 0 = q 0 ∧ radixCode (fun r => p r.succ) < radixCode (fun r => q r.succ)) := by
  have hp := radixCode_lt (fun r => p r.succ)
  have hq := radixCode_lt (fun r => q r.succ)
  have hb : 0 < (n + 1)^k := pow_pos (by omega) _
  simp only [radixCode, Fin.lt_def, Fin.ext_iff]
  constructor
  · intro h
    by_cases he : (p 0).val = (q 0).val
    · right; constructor
      · exact he
      · nlinarith
    · left
      by_contra hn
      have : (q 0).val + 1 ≤ (p 0).val := by omega
      nlinarith
  · rintro (h | ⟨h, ht⟩)
    · have : (p 0).val + 1 ≤ (q 0).val := h
      nlinarith
    · nlinarith

/-- The radix code uniquely determines every original transition position. -/
theorem radixCode_injective {k n : ℕ} : Function.Injective (@radixCode n k) := by
  induction k with
  | zero => intro p q _; funext r; exact Fin.elim0 r
  | succ k ih =>
    intro p q he
    have hp := radixCode_lt (fun r => p r.succ)
    have hq := radixCode_lt (fun r => q r.succ)
    have hn : p 0 = q 0 := by
      apply le_antisymm <;> apply le_of_not_gt <;> intro h
      · have hh := (radixCode_succ_lt_iff q p).mpr (Or.inl h)
        omega
      · have hh := (radixCode_succ_lt_iff p q).mpr (Or.inl h)
        omega
    have ht : (fun r : Fin k => p r.succ) = (fun r : Fin k => q r.succ) := by
      apply ih
      simpa only [radixCode, hn, Nat.add_left_cancel_iff] using he
    funext r
    exact Fin.cases hn (fun r => congrFun ht r) r

/-- The recursive code is the usual positional sum with descending powers. -/
theorem radixCode_eq_sum {k n : ℕ} (p : Positions k n) :
    radixCode p = ∑ r : Fin k, (p r).val * (n + 1)^(k - 1 - r.val) := by
  induction k with
  | zero => simp [radixCode]
  | succ k ih =>
    rw [radixCode, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    congr 2
    simp only [Fin.val_succ]
    omega

/-- Lexicographic comparison at the first differing original position. -/
def LexEarlier {k n : ℕ} (p q : Positions k n) : Prop :=
  ∃ r, (∀ s, s < r → p s = q s) ∧ p r < q r

/-- Numerical radix comparison is exactly lexicographic position comparison. -/
theorem radixCode_lt_iff {k n : ℕ} (p q : Positions k n) :
    radixCode p < radixCode q ↔ LexEarlier p q := by
  induction k with
  | zero => simp [radixCode, LexEarlier]
  | succ k ih =>
    rw [radixCode_succ_lt_iff]
    constructor
    · rintro (h | ⟨h, ht⟩)
      · exact ⟨0, fun s hs => False.elim (not_lt_of_ge (Fin.zero_le s) hs), h⟩
      · obtain ⟨r, hr, hlt⟩ := (ih _ _).mp ht
        refine ⟨r.succ, ?_, hlt⟩
        intro s
        refine Fin.cases (fun _ => h) (fun s hs => ?_) s
        exact hr s (Fin.succ_lt_succ_iff.mp hs)
    · rintro ⟨r, hr, hlt⟩
      cases r using Fin.cases with
      | zero => exact Or.inl hlt
      | succ r =>
        right
        refine ⟨hr 0 (Fin.succ_pos r), (ih _ _).mpr ?_⟩
        exact ⟨r, fun s hs => hr s.succ (Fin.succ_lt_succ_iff.mpr hs), hlt⟩

/-- Position-dependent perturbation changes only adjacent transitions. -/
noncomputable def perturbedLetter {k : ℕ} (δ : ℝ) (n position : ℕ)
    (M : TMat (k + 1)) : TMat (k + 1) := fun s t =>
  if s.val + 1 = t.val then
    M s t + ((-δ * (position * (n + 1)^(k - 1 - s.val) : ℕ) : ℝ) : Trop)
  else M s t

/-- Adjacent penalties preserve purity and the zero diagonal. -/
theorem perturbedLetter_pure {k : ℕ} (δ : ℝ) (n position : ℕ)
    {M : TMat (k + 1)} (hM : IsPure M) : IsPure (perturbedLetter δ n position M) := by
  constructor
  · constructor
    · intro s
      simp [perturbedLetter, hM.diag]
    · intro s t h
      have hn : ¬ s.val + 1 = t.val := by change t.val < s.val at h; omega
      simp [perturbedLetter, hn, hM.below s t h]
  · intro s t h
    have hn : ¬ s.val + 1 = t.val := by omega
    simp [perturbedLetter, hn, hM.skip s t h]

/-- Finite penalties never introduce or remove a missing entry. -/
theorem perturbedLetter_eq_bot_iff {k : ℕ} (δ : ℝ) (n position : ℕ)
    (M : TMat (k + 1)) (s t : Fin (k + 1)) :
    perturbedLetter δ n position M s t = ⊥ ↔ M s t = ⊥ := by
  unfold perturbedLetter
  split_ifs <;> simp [WithBot.add_eq_bot]

/-- The sum of finite perturbed adjacent fields is the original sum minus
its radix penalty, at arbitrary width and original positions. -/
theorem perturbedLetter_weight {k n : ℕ} (δ : ℝ) (M : Fin n → TMat (k + 1))
    (p : Positions k n) (a : Fin k → ℝ)
    (ha : ∀ r, M (p r) r.castSucc r.succ = (a r : Trop)) :
    (∑ r : Fin k, perturbedLetter δ n (p r).val (M (p r)) r.castSucc r.succ) =
      (((∑ r, a r) - δ * radixCode p : ℝ) : Trop) := by
  simp only [perturbedLetter, Fin.val_castSucc, Fin.val_succ, ite_true, ha,
    ← WithBot.coe_add, ← WithBot.coe_sum]
  congr 1
  rw [Finset.sum_add_distrib, radixCode_eq_sum]
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- The exact radix penalty identity also holds when selected fields are missing. -/
theorem perturbedLetter_weight_all {k n : ℕ} (δ : ℝ) (M : Fin n → TMat (k + 1))
    (p : Positions k n) :
    (∑ r : Fin k, perturbedLetter δ n (p r).val (M (p r)) r.castSucc r.succ) =
      weight (fun r i => M i r.castSucc r.succ) p + ((-δ * radixCode p : ℝ) : Trop) := by
  simp only [perturbedLetter, Fin.val_castSucc, Fin.val_succ, ite_true,
    Finset.sum_add_distrib, weight, ← WithBot.coe_sum]
  congr 2
  rw [radixCode_eq_sum]
  push_cast
  rw [Finset.mul_sum]

/-- Finite candidate alphabet of all adjacent-field sums, independent of length. -/
noncomputable def candidateValues {S : Type*} [Fintype S] {k : ℕ}
    (letter : S → TMat (k + 1)) : Finset Trop := by
  classical
  exact Finset.univ.image fun a : Fin k → S => ∑ r, letter (a r) r.castSucc r.succ

/-- Every selected raw adjacent sum belongs to the fixed candidate alphabet. -/
theorem weight_mem_candidateValues {S : Type*} [Fintype S] {k n : ℕ}
    (letter : S → TMat (k + 1)) (x : Fin n → S) (p : Positions k n) :
    weight (fun r i => letter (x i) r.castSucc r.succ) p ∈ candidateValues letter := by
  classical
  exact Finset.mem_image.mpr ⟨fun r => x (p r), Finset.mem_univ _, rfl⟩

end MonoidProduct.PureTransitionCodes
