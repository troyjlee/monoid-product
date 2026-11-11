import MonoidProduct.Tropical.PurePaths
import MonoidProduct.Tropical.Breadth

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Strict two-transition formula for pure width-three products

The actual `(0,2)` matrix entry is the maximum of the two independent adjacent
fields at strictly increasing original input positions. Missing fields and
empty words retain tropical bottom. No optimizer or query bound is assumed.
-/

namespace MonoidProduct

/-- The strict ordered two-stream objective. The two positions are original
input positions, and equality of the positions is excluded. Missing fields
contribute bottom, as do empty or one-position arenas. -/
noncomputable def widthThreePairValue {n : ℕ} (A B : Fin n → Trop) : Trop :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => if i < j then A i + B j else ⊥

/-- Every strict pair is bounded by the ordered two-stream maximum. -/
theorem le_widthThreePairValue {n : ℕ} (A B : Fin n → Trop) {i j : Fin n}
    (hij : i < j) : A i + B j ≤ widthThreePairValue A B := by
  apply le_trans ?_ (Finset.le_sup (f := fun i =>
    Finset.univ.sup fun j => if i < j then A i + B j else ⊥) (Finset.mem_univ i))
  exact (by simpa only [ite_eq_left hij] using
    (Finset.le_sup (f := fun j => if i < j then A i + B j else ⊥)
      (Finset.mem_univ j)))

/-- Bounding each strict pair bounds the entire ordered two-stream maximum. -/
theorem widthThreePairValue_le {n : ℕ} (A B : Fin n → Trop) {v : Trop}
    (hv : ∀ i j, i < j → A i + B j ≤ v) : widthThreePairValue A B ≤ v := by
  apply Finset.sup_le
  intro i _
  apply Finset.sup_le
  intro j _
  split_ifs with hij
  · exact hv i j hij
  · exact bot_le

private lemma widthThree_finsetSup_add {α : Type*} (S : Finset α)
    (f : α → Trop) (b : Trop) : S.sup f + b = S.sup fun a => f a + b := by
  classical
  refine Finset.induction_on S (by simp) fun a S _ ih => ?_
  rw [Finset.sup_insert, Finset.sup_insert, ← ih]
  rcases le_total (f a) (S.sup f) with h | h
  · rw [sup_eq_right.2 h, sup_eq_right.2 (add_le_add h le_rfl)]
  · rw [sup_eq_left.2 h, sup_eq_left.2 (add_le_add h le_rfl)]

/-- Appending a position either preserves an earlier strict pair or uses the
new last position for the second transition. This identity allows bottom. -/
theorem widthThreePairValue_succ {n : ℕ} (A B : Fin (n + 1) → Trop) :
    widthThreePairValue A B =
      widthThreePairValue (fun i => A i.castSucc) (fun i => B i.castSucc) ⊔
        ((Finset.univ.sup fun i : Fin n => A i.castSucc) + B (Fin.last n)) := by
  rw [widthThree_finsetSup_add]
  apply le_antisymm
  · apply widthThreePairValue_le
    intro i j hij
    by_cases hj : j = Fin.last n
    · subst j
      have hi : i.val < n := hij
      let i' : Fin n := ⟨i.val, hi⟩
      have he : i'.castSucc = i := Fin.ext rfl
      apply le_sup_of_le_right
      simpa only [he] using
        (Finset.le_sup (f := fun i : Fin n => A i.castSucc + B (Fin.last n))
          (Finset.mem_univ i'))
    · have hjn : j.val < n := by
        have hj' : j.val ≠ n := fun h => hj (Fin.ext h)
        have := j.isLt
        omega
      have hin : i.val < n := lt_trans hij hjn
      let i' : Fin n := ⟨i.val, hin⟩
      let j' : Fin n := ⟨j.val, hjn⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hj' : j'.castSucc = j := Fin.ext rfl
      apply le_sup_of_le_left
      simpa only [hi', hj'] using
        (le_widthThreePairValue (fun i => A i.castSucc) (fun j => B j.castSucc)
          (show i' < j' from hij))
  · apply sup_le
    · apply widthThreePairValue_le
      intro i j hij
      exact le_widthThreePairValue A B hij
    · apply Finset.sup_le
      intro i _
      exact le_widthThreePairValue A B (Fin.castSucc_lt_last i)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma tmul_widthThree_top_pure_right {M N : TMat 3} (hN : IsPure N) :
    tmul M N 0 2 = M 0 2 ⊔ (M 0 1 + N 1 2) := by
  have h02 := hN.skip 0 2 (by decide)
  unfold tmul
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    fin_cases v
    · simp [h02]
    · exact le_sup_right
    · change M 0 2 + N 2 2 ≤ _
      rw [hN.diag, add_zero]
      exact le_sup_left
  · apply sup_le
    · simpa only [hN.diag, add_zero] using
        (Finset.le_sup (f := fun v => M 0 v + N v 2) (Finset.mem_univ (2 : Fin 3)))
    · exact Finset.le_sup (f := fun v => M 0 v + N v 2) (Finset.mem_univ 1)

/-- The top entry of an actual pure width-three matrix product is exactly the
strict ordered two-stream maximum over original positions. The proof expands
tropical multiplication; the formula is not an optimizer assumption. -/
theorem linProd_pure_widthThree_top_eq {letter : σ → TMat 3}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) :
    linProd letter n x 0 2 =
      widthThreePairValue (fun i => letter (x i) 0 1) (fun j => letter (x j) 1 2) := by
  induction n with
  | zero => simp [widthThreePairValue, tone]
  | succ n ih =>
    rw [linProd_succ, tmul_widthThree_top_pure_right (hL _), ih,
      linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide),
      widthThreePairValue_succ]

/-- A nonmissing strict two-stream maximum is attained at actual positions
`i < j`, and both queried fields are nonmissing. -/
theorem exists_widthThreePairValue_eq {n : ℕ} (A B : Fin n → Trop)
    (hne : widthThreePairValue A B ≠ ⊥) :
    ∃ i j, i < j ∧ widthThreePairValue A B = A i + B j ∧ A i ≠ ⊥ ∧ B j ≠ ⊥ := by
  have hn : 0 < n := by
    by_contra hn
    have : n = 0 := by omega
    subst n
    exact hne (by simp [widthThreePairValue])
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i₀, Finset.mem_univ i₀⟩ (fun i : Fin n =>
      Finset.univ.sup fun j => if i < j then A i + B j else ⊥)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i₀, Finset.mem_univ i₀⟩ (fun j : Fin n => if i < j then A i + B j else ⊥)
  have heq : widthThreePairValue A B = if i < j then A i + B j else ⊥ := hi.trans hj
  have hij : i < j := by
    by_contra h
    exact hne (heq.trans (ite_eq_right h))
  rw [ite_eq_left hij] at heq
  refine ⟨i, j, hij, heq, ?_, ?_⟩
  · intro h; apply hne; simpa [h] using heq
  · intro h; apply hne; simpa [h] using heq

/-- Every nonmissing top entry of a pure width-three product is attained by
two finite adjacent transitions at strictly ordered original positions. -/
theorem exists_pure_widthThree_top_pair {letter : σ → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    (hne : linProd letter n x 0 2 ≠ ⊥) :
    ∃ i j : Fin n, i < j ∧
      linProd letter n x 0 2 = letter (x i) 0 1 + letter (x j) 1 2 ∧
      letter (x i) 0 1 ≠ ⊥ ∧ letter (x j) 1 2 ≠ ⊥ := by
  rw [linProd_pure_widthThree_top_eq hL] at hne ⊢
  exact exists_widthThreePairValue_eq _ _ hne

/-- In width three, the two adjacent values and the top value determine the
whole unitriangular matrix. This is the equality kernel used for clean output
postprocessing, and carries no additional query cost. -/
theorem widthThree_matrix_eq_iff {M N : TMat 3} (hM : IsUtri M) (hN : IsUtri N) :
    M = N ↔ M 0 1 = N 0 1 ∧ M 1 2 = N 1 2 ∧ M 0 2 = N 0 2 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h01, h12, h02⟩
    funext s t
    fin_cases s <;> fin_cases t <;>
      simp [hM.diag, hN.diag,
        hM.below 1 0 (by decide), hM.below 2 0 (by decide), hM.below 2 1 (by decide),
        hN.below 1 0 (by decide), hN.below 2 0 (by decide), hN.below 2 1 (by decide),
        h01, h12, h02]

/-- The genuine width-three path with first transition at `i` and second at
`j`: it stays in state zero through layer `i`, in state one through layer `j`,
and in state two afterwards. The positions refer to the original word. -/
def widthThreePairPath {n : ℕ} (i j : Fin n) (r : Fin (n + 1)) : Fin 3 :=
  if r.val ≤ i.val then 0 else if r.val ≤ j.val then 1 else 2

/-- The first selected position is exactly the `0 → 1` step. -/
theorem widthThreePairPath_first {n : ℕ} {i j : Fin n} (hij : i < j) :
    widthThreePairPath i j i.castSucc = 0 ∧ widthThreePairPath i j i.succ = 1 := by
  have hi : i.val + 1 ≤ j.val := hij
  simp [widthThreePairPath, hi]

/-- The second selected position is exactly the `1 → 2` step. -/
theorem widthThreePairPath_second {n : ℕ} {i j : Fin n} (hij : i < j) :
    widthThreePairPath i j j.castSucc = 1 ∧ widthThreePairPath i j j.succ = 2 := by
  have hi : ¬j.val ≤ i.val := not_le_of_gt hij
  have hi' : ¬j.val + 1 ≤ i.val := by omega
  simp [widthThreePairPath, hi, hi']

/-- All unselected positions of the explicit two-transition path are stays. -/
theorem widthThreePairPath_stay {n : ℕ} (i j r : Fin n)
    (hri : r ≠ i) (hrj : r ≠ j) :
    widthThreePairPath i j r.castSucc = widthThreePairPath i j r.succ := by
  have hri' : r.val ≠ i.val := fun h => hri (Fin.ext h)
  have hrj' : r.val ≠ j.val := fun h => hrj (Fin.ext h)
  simp only [widthThreePairPath, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- A strict pair of original positions defines an actual nearest-neighbor
path from state zero to state two, without any finiteness hypothesis on weights. -/
theorem widthThreePairPath_mem {n : ℕ} {i j : Fin n} (hij : i < j) :
    widthThreePairPath i j ∈ tpathPure n 0 2 := by
  have hstart : widthThreePairPath i j 0 = 0 := by simp [widthThreePairPath]
  have hend : widthThreePairPath i j (Fin.last n) = 2 := by
    simp [widthThreePairPath, not_le_of_gt i.isLt, not_le_of_gt j.isLt]
  have hsteps (r : Fin n) :
      widthThreePairPath i j r.castSucc ≤ widthThreePairPath i j r.succ ∧
      (widthThreePairPath i j r.succ).val ≤
        (widthThreePairPath i j r.castSucc).val + 1 := by
    by_cases hri : r = i
    · subst r
      rw [(widthThreePairPath_first hij).1, (widthThreePairPath_first hij).2]
      decide
    · by_cases hrj : r = j
      · subst r
        rw [(widthThreePairPath_second hij).1, (widthThreePairPath_second hij).2]
        decide
      · rw [widthThreePairPath_stay i j r hri hrj]
        exact ⟨le_rfl, Nat.le_succ _⟩
  exact Finset.mem_filter.2
    ⟨mem_tpathMono.2 ⟨hstart, hend, fun r => (hsteps r).1⟩, fun r => (hsteps r).2⟩

/-- The explicit path makes precisely the two selected strict transitions. -/
theorem tpathStrict_widthThreePairPath {n : ℕ} {i j : Fin n} (hij : i < j) :
    tpathStrict (widthThreePairPath i j) = {i, j} := by
  ext r
  simp only [tpathStrict, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases hri : r = i
  · subst r
    simp [(widthThreePairPath_first hij).1, (widthThreePairPath_first hij).2]
  · by_cases hrj : r = j
    · subst r
      simp [(widthThreePairPath_second hij).1, (widthThreePairPath_second hij).2]
    · simp [widthThreePairPath_stay i j r hri hrj, hri, hrj]

/-- The genuine two-transition path weighs exactly the sum of its selected
adjacent letter entries, including bottom when either transition is missing. -/
theorem tpathWeight_widthThreePairPath {letter : σ → TMat 3}
    (hL : ∀ a, IsUtri (letter a)) {n : ℕ} (x : Fin n → σ)
    {i j : Fin n} (hij : i < j) :
    tpathWeight letter x (widthThreePairPath i j) =
      letter (x i) 0 1 + letter (x j) 1 2 := by
  have hterm (r : Fin n) :
      letter (x r) (widthThreePairPath i j r.castSucc) (widthThreePairPath i j r.succ) =
        (if r = i then letter (x i) 0 1 else 0) +
        (if r = j then letter (x j) 1 2 else 0) := by
    by_cases hri : r = i
    · subst r
      rw [(widthThreePairPath_first hij).1, (widthThreePairPath_first hij).2]
      simp [ne_of_lt hij]
    · by_cases hrj : r = j
      · subst r
        rw [(widthThreePairPath_second hij).1, (widthThreePairPath_second hij).2]
        simp [ne_of_gt hij]
      · rw [widthThreePairPath_stay i j r hri hrj, (hL _).diag]
        simp [hri, hrj]
  simp only [tpathWeight, hterm, Finset.sum_add_distrib]
  simp

/-- Every finite top product value has an attaining genuine path with exactly
two transitions at strictly ordered original positions. Both raw transition
weights are nonmissing, and its path weight equals the actual matrix entry. -/
theorem exists_pure_widthThree_optimal_pair_path {letter : σ → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    (hne : linProd letter n x 0 2 ≠ ⊥) :
    ∃ i j : Fin n, i < j ∧
      widthThreePairPath i j ∈ tpathPure n 0 2 ∧
      tpathStrict (widthThreePairPath i j) = {i, j} ∧
      linProd letter n x 0 2 = tpathWeight letter x (widthThreePairPath i j) ∧
      letter (x i) 0 1 ≠ ⊥ ∧ letter (x j) 1 2 ≠ ⊥ := by
  obtain ⟨i, j, hij, heq, hi, hj⟩ := exists_pure_widthThree_top_pair hL x hne
  exact ⟨i, j, hij, widthThreePairPath_mem hij, tpathStrict_widthThreePairPath hij,
    heq.trans (tpathWeight_widthThreePairPath (fun a => (hL a).toIsUtri) x hij).symm,
    hi, hj⟩

/-- The ordered two-stream maximum is missing exactly when every strict pair
has at least one missing transition. This includes empty and singleton words. -/
theorem widthThreePairValue_eq_bot_iff {n : ℕ} (A B : Fin n → Trop) :
    widthThreePairValue A B = ⊥ ↔ ∀ i j, i < j → A i = ⊥ ∨ B j = ⊥ := by
  constructor
  · intro h i j hij
    exact WithBot.add_eq_bot.1 (le_bot_iff.1 ((le_widthThreePairValue A B hij).trans h.le))
  · intro h
    apply le_bot_iff.1
    exact widthThreePairValue_le A B fun i j hij =>
      le_of_eq (WithBot.add_eq_bot.2 (h i j hij))

/-- No strict two-transition pair exists in an empty arena. -/
@[simp] theorem widthThreePairValue_zero (A B : Fin 0 → Trop) :
    widthThreePairValue A B = ⊥ := by simp [widthThreePairValue]

/-- A single letter cannot supply two distinct ordered transitions. -/
@[simp] theorem widthThreePairValue_one (A B : Fin 1 → Trop) :
    widthThreePairValue A B = ⊥ := by
  apply (widthThreePairValue_eq_bot_iff A B).2
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  omega

/-- At length two there is exactly one strict pair, the first and last
original positions. This holds for finite as well as missing values. -/
theorem widthThreePairValue_two (A B : Fin 2 → Trop) :
    widthThreePairValue A B = A 0 + B 1 := by
  apply le_antisymm
  · apply widthThreePairValue_le
    intro i j hij
    have hi : i = 0 := by apply Fin.ext; have := j.isLt; change i.val = 0; omega
    have hj : j = 1 := by apply Fin.ext; have := j.isLt; change j.val = 1; omega
    simp [hi, hj]
  · exact le_widthThreePairValue A B (by decide : (0 : Fin 2) < 1)

/-- Missing top product values are characterized by the actual two adjacent
fields at strict original pairs, rather than an arbitrary supplied objective. -/
theorem pure_widthThree_top_eq_bot_iff {letter : σ → TMat 3}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ) :
    linProd letter n x 0 2 = ⊥ ↔
      ∀ i j, i < j → letter (x i) 0 1 = ⊥ ∨ letter (x j) 1 2 = ⊥ := by
  rw [linProd_pure_widthThree_top_eq hL]
  exact widthThreePairValue_eq_bot_iff _ _

end MonoidProduct
