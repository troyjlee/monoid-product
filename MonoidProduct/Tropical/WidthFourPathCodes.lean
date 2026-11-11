import MonoidProduct.Tropical.WidthThreeProduct

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct

/-- Maximum weight of three adjacent transitions at strict original positions. -/
noncomputable def widthFourTripleValue {n : ℕ} (A B C : Fin n → Trop) : Trop :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => Finset.univ.sup fun k =>
    if i < j ∧ j < k then A i + B j + C k else ⊥

/-- Each strict triple contributes to the maximum, even with missing fields. -/
theorem le_widthFourTripleValue {n : ℕ} (A B C : Fin n → Trop)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    A i + B j + C k ≤ widthFourTripleValue A B C := by
  apply le_trans ?_ (Finset.le_sup (f := fun i => Finset.univ.sup fun j =>
    Finset.univ.sup fun k => if i < j ∧ j < k then A i + B j + C k else ⊥)
    (Finset.mem_univ i))
  apply le_trans ?_ (Finset.le_sup (f := fun j => Finset.univ.sup fun k =>
    if i < j ∧ j < k then A i + B j + C k else ⊥) (Finset.mem_univ j))
  simpa only [hij, hjk, and_self, ite_true] using
    (Finset.le_sup (f := fun k => if i < j ∧ j < k then A i + B j + C k else ⊥)
      (Finset.mem_univ k))

/-- A bound on every strict triple bounds the triple objective. -/
theorem widthFourTripleValue_le {n : ℕ} (A B C : Fin n → Trop) {v : Trop}
    (h : ∀ i j k, i < j → j < k → A i + B j + C k ≤ v) :
    widthFourTripleValue A B C ≤ v := by
  apply Finset.sup_le; intro i _
  apply Finset.sup_le; intro j _
  apply Finset.sup_le; intro k _
  split_ifs with hp
  · exact h i j k hp.1 hp.2
  · exact bot_le

private lemma sup_add {α : Type*} (S : Finset α) (f : α → Trop) (b : Trop) :
    S.sup f + b = S.sup fun a => f a + b := by
  classical
  refine Finset.induction_on S (by simp) fun a S _ ih => ?_
  rw [Finset.sup_insert, Finset.sup_insert, ← ih]
  rcases le_total (f a) (S.sup f) with h | h
  · rw [sup_eq_right.2 h, sup_eq_right.2 (add_le_add h le_rfl)]
  · rw [sup_eq_left.2 h, sup_eq_left.2 (add_le_add h le_rfl)]

/-- The last position is either unused or supplies the third transition. -/
theorem widthFourTripleValue_succ {n : ℕ} (A B C : Fin (n + 1) → Trop) :
    widthFourTripleValue A B C =
      widthFourTripleValue (fun i => A i.castSucc) (fun i => B i.castSucc)
        (fun i => C i.castSucc) ⊔
      (widthThreePairValue (fun i => A i.castSucc) (fun i => B i.castSucc) +
        C (Fin.last n)) := by
  apply le_antisymm
  · apply widthFourTripleValue_le
    intro i j k hij hjk
    by_cases hk : k = Fin.last n
    · subst k
      let i' : Fin n := ⟨i.val, lt_trans hij hjk⟩
      let j' : Fin n := ⟨j.val, hjk⟩
      apply le_sup_of_le_right
      exact add_le_add (le_widthThreePairValue (fun i => A i.castSucc)
        (fun i => B i.castSucc) (show i' < j' from hij)) le_rfl
    · have hkn : k.val < n := by
        have := k.isLt
        have : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let i' : Fin n := ⟨i.val, lt_trans hij (lt_trans hjk hkn)⟩
      let j' : Fin n := ⟨j.val, lt_trans hjk hkn⟩
      let k' : Fin n := ⟨k.val, hkn⟩
      exact le_sup_of_le_left (le_widthFourTripleValue (fun i => A i.castSucc)
        (fun i => B i.castSucc)
        (fun i => C i.castSucc) (show i' < j' from hij) (show j' < k' from hjk))
  · apply sup_le
    · apply widthFourTripleValue_le
      intro i j k hij hjk
      exact le_widthFourTripleValue _ _ _ hij hjk
    · unfold widthThreePairValue
      rw [sup_add]
      apply Finset.sup_le; intro i _
      rw [sup_add]
      apply Finset.sup_le; intro j _
      split_ifs with hij
      · exact le_widthFourTripleValue _ _ _ hij (Fin.castSucc_lt_last j)
      · simp

private lemma tmul_four_two {M N : TMat 4} (hN : IsPure N) :
    tmul M N 0 2 = M 0 2 ⊔ (M 0 1 + N 1 2) := by
  unfold tmul
  apply le_antisymm
  · apply Finset.sup_le; intro v _
    fin_cases v
    · simp [hN.skip 0 2 (by decide)]
    · exact le_sup_right
    · simp [hN.diag]
    · simp [hN.below 3 2 (by decide)]
  · apply sup_le
    · simpa [hN.diag] using (Finset.le_sup
        (f := fun v => M 0 v + N v 2) (Finset.mem_univ (2 : Fin 4)))
    · exact Finset.le_sup (f := fun v => M 0 v + N v 2) (Finset.mem_univ 1)

private lemma tmul_four_three {M N : TMat 4} (hN : IsPure N) :
    tmul M N 0 3 = M 0 3 ⊔ (M 0 2 + N 2 3) := by
  unfold tmul
  apply le_antisymm
  · apply Finset.sup_le; intro v _
    fin_cases v
    · simp [hN.skip 0 3 (by decide)]
    · simp [hN.skip 1 3 (by decide)]
    · exact le_sup_right
    · simp [hN.diag]
  · apply sup_le
    · simpa [hN.diag] using (Finset.le_sup
        (f := fun v => M 0 v + N v 3) (Finset.mem_univ (3 : Fin 4)))
    · exact Finset.le_sup (f := fun v => M 0 v + N v 3) (Finset.mem_univ 2)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The first two transitions of a pure width-four product use strict positions. -/
theorem linProd_pure_widthFour_two_eq {letter : σ → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) :
    linProd letter n x 0 2 = widthThreePairValue
      (fun i => letter (x i) 0 1) (fun j => letter (x j) 1 2) := by
  induction n with
  | zero => simp [widthThreePairValue, tone]
  | succ n ih =>
    rw [linProd_succ, tmul_four_two (hL _), ih,
      linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide),
      widthThreePairValue_succ]

/-- The actual pure width-four top product equals the maximum over strict triples
of original positions. Missing transitions and empty words are included. -/
theorem linProd_pure_widthFour_top_eq {letter : σ → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) :
    linProd letter n x 0 3 = widthFourTripleValue
      (fun i => letter (x i) 0 1) (fun j => letter (x j) 1 2)
      (fun k => letter (x k) 2 3) := by
  induction n with
  | zero => simp [widthFourTripleValue, tone]
  | succ n ih =>
    rw [linProd_succ, tmul_four_three (hL _), ih,
      linProd_pure_widthFour_two_eq hL, widthFourTripleValue_succ]

/-- A triple maximum is missing exactly when every strict triple misses a field. -/
theorem widthFourTripleValue_eq_bot_iff {n : ℕ} (A B C : Fin n → Trop) :
    widthFourTripleValue A B C = ⊥ ↔
      ∀ i j k, i < j → j < k → A i = ⊥ ∨ B j = ⊥ ∨ C k = ⊥ := by
  constructor
  · intro h i j k hij hjk
    have he := WithBot.add_eq_bot.1 (le_bot_iff.1
      ((le_widthFourTripleValue A B C hij hjk).trans h.le))
    rcases he with hab | hc
    · rcases WithBot.add_eq_bot.1 hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  · intro h
    apply le_bot_iff.1
    apply widthFourTripleValue_le
    intro i j k hij hjk
    rcases h i j k hij hjk with ha | hb | hc <;> simp [*]

/-- Position-dependent real perturbation of adjacent fields only. Diagonal,
backwards, and skipped entries remain unchanged. -/
noncomputable def widthFourPerturbedLetter (δ : ℝ) (n position : ℕ)
    (M : TMat 4) : TMat 4 := fun s t =>
  if s.val + 1 = t.val then
    M s t + ((-δ * (position * (n + 1)^(2 - s.val) : ℕ) : ℝ) : Trop)
  else M s t

/-- Perturbing adjacent fields preserves purity, including zero diagonal. -/
theorem widthFourPerturbedLetter_pure (δ : ℝ) (n position : ℕ)
    {M : TMat 4} (hM : IsPure M) : IsPure (widthFourPerturbedLetter δ n position M) := by
  constructor
  · constructor
    · intro s
      simp [widthFourPerturbedLetter, hM.diag]
    · intro s t h
      have hn : ¬ s.val + 1 = t.val := by change t.val < s.val at h; omega
      simp [widthFourPerturbedLetter, hn, hM.below s t h]
  · intro s t h
    have hn : ¬ s.val + 1 = t.val := by omega
    simp [widthFourPerturbedLetter, hn, hM.skip s t h]

/-- Missing transitions stay missing under the positional perturbation. -/
theorem widthFourPerturbedLetter_eq_bot_iff (δ : ℝ) (n position : ℕ)
    (M : TMat 4) (s t : Fin 4) :
    widthFourPerturbedLetter δ n position M s t = ⊥ ↔ M s t = ⊥ := by
  unfold widthFourPerturbedLetter
  split_ifs <;> simp [WithBot.add_eq_bot]

/-- Finite raw fields have perturbed sum equal to their original sum minus
δ times the radix code of their original positions. -/
theorem widthFourPerturbedLetter_triple (δ a b c : ℝ) (n i j k : ℕ)
    (M N P : TMat 4) (ha : M 0 1 = (a : Trop))
    (hb : N 1 2 = (b : Trop)) (hc : P 2 3 = (c : Trop)) :
    widthFourPerturbedLetter δ n i M 0 1 +
      widthFourPerturbedLetter δ n j N 1 2 +
      widthFourPerturbedLetter δ n k P 2 3 =
      ((a + b + c - δ * (i * (n + 1)^2 + j * (n + 1) + k : ℕ) : ℝ) : Trop) := by
  norm_num [widthFourPerturbedLetter, ha, hb, hc, ← WithBot.coe_add]
  ring

/-- A nonmissing triple maximum is attained at strict original positions. -/
theorem exists_widthFourTripleValue_eq {n : ℕ} (A B C : Fin n → Trop)
    (hne : widthFourTripleValue A B C ≠ ⊥) :
    ∃ i j k, i < j ∧ j < k ∧ widthFourTripleValue A B C = A i + B j + C k := by
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst n
    exact hne (by simp [widthFourTripleValue])
  let z : Fin n := ⟨0, hn⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨z, Finset.mem_univ z⟩ (fun i => Finset.univ.sup fun j => Finset.univ.sup fun k =>
      if i < j ∧ j < k then A i + B j + C k else ⊥)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨z, Finset.mem_univ z⟩ (fun j => Finset.univ.sup fun k =>
      if i < j ∧ j < k then A i + B j + C k else ⊥)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨z, Finset.mem_univ z⟩ (fun k =>
      if i < j ∧ j < k then A i + B j + C k else ⊥)
  have he : widthFourTripleValue A B C =
      if i < j ∧ j < k then A i + B j + C k else ⊥ := hi.trans (hj.trans hk)
  have hp : i < j ∧ j < k := by
    by_contra h
    exact hne (he.trans (ite_eq_right h))
  exact ⟨i, j, k, hp.1, hp.2, he.trans (ite_eq_left hp)⟩

/-- All possible triple sums of a finite alphabet, independent of word length. -/
noncomputable def widthFourCandidateValues (letter : σ → TMat 4) : Finset Trop :=
  Finset.univ.image fun p : σ × σ × σ =>
    letter p.1 0 1 + letter p.2.1 1 2 + letter p.2.2 2 3

omit [DecidableEq σ] in
/-- Every selected raw triple belongs to the fixed finite candidate alphabet. -/
theorem mem_widthFourCandidateValues (letter : σ → TMat 4) {n : ℕ}
    (x : Fin n → σ) (i j k : Fin n) :
    letter (x i) 0 1 + letter (x j) 1 2 + letter (x k) 2 3 ∈
      widthFourCandidateValues letter := by
  classical
  exact Finset.mem_image.2 ⟨(x i, x j, x k), Finset.mem_univ _, rfl⟩

/-- Every nonmissing pure top product is one of the fixed finite triple sums. -/
theorem pure_widthFour_top_mem_candidates {letter : σ → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    (hne : linProd letter n x 0 3 ≠ ⊥) :
    linProd letter n x 0 3 ∈ widthFourCandidateValues letter := by
  rw [linProd_pure_widthFour_top_eq hL] at hne ⊢
  obtain ⟨i, j, k, _, _, he⟩ := exists_widthFourTripleValue_eq _ _ _ hne
  rw [he]
  exact mem_widthFourCandidateValues letter x i j k

end MonoidProduct
