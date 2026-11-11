import MonoidProduct.Tropical.RestrictProduct
import MonoidProduct.Tropical.PureSwitching

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# First-transition canonicalization

The identity `eq:ut-first-transition` is proved from the path formula. Cached
suffixes live only on the positive states. Updating a cache is multiplication,
not an oracle for the already processed suffix. No query bound is asserted.
-/

namespace MonoidProduct.CanonicalFirstTransition

private theorem sup_add {α : Type*} (A : Finset α) (f : α → Trop) (b : Trop) :
    A.sup f + b = A.sup (fun a => f a + b) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    rcases le_total (f a) (A.sup f) with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (add_le_add h le_rfl)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (add_le_add h le_rfl)]

private theorem add_sup {α : Type*} (A : Finset α) (f : α → Trop) (b : Trop) :
    b + A.sup f = A.sup (fun a => b + f a) := by
  simpa only [add_comm] using sup_add A f b

variable {k : ℕ}

/-- Optimum for a transition inside the current interval, followed by a
cached product on positive states. The cache cannot supply the first transition. -/
noncomputable def value (M : TMat (k + 1)) (S : TMat k) (e : Fin k) : Trop :=
  Finset.univ.sup fun t => M 0 t.succ + S t e

/-- Actual monotone prefix paths which have left state zero, weighted by their
cached continuation. This definition uses paths, not a matrix maximum formula. -/
noncomputable def pathValue {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → TMat (k + 1)) {n : ℕ} (x : Fin n → σ)
    (S : TMat k) (e : Fin k) : Trop :=
  Finset.univ.sup fun t : Fin k => (tpathMono n 0 t.succ).sup
    fun h => tpathWeight letter x h + S t e

/-- The first-transition maximum is exactly the maximum over genuine
monotone prefix paths with a positive boundary state. Applies in particular to
pure letters and includes missing paths and the empty interval. -/
theorem pathValue_eq_value {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {n : ℕ} (x : Fin n → σ) (S : TMat k) (e : Fin k) :
    pathValue letter x S e = value (linProd letter n x) S e := by
  unfold pathValue value
  apply Finset.sup_congr rfl
  intro t _
  rw [linProd_eq_sup_tpathMono hL, sup_add]

/-- A monotone path from zero has already made a strict transition precisely
when its boundary state is positive. This is the semantic meaning of the
positive-state index in the first-transition formula. -/
theorem positive_endpoint_iff_transition {n : ℕ} (h : Fin (n + 1) → Fin (k + 1))
    (h0 : h 0 = 0) (hm : Monotone h) :
    0 < h (Fin.last n) ↔ ∃ i : Fin n, h i.castSucc < h i.succ := by
  constructor
  · intro hp
    by_contra hn
    have heq : ∀ i : Fin n, h i.castSucc = h i.succ := by
      intro i
      exact le_antisymm (hm (Fin.castSucc_le_succ i))
        (le_of_not_gt fun hi => hn ⟨i, hi⟩)
    have hc : ∀ j, h j = 0 := by
      intro j
      induction j using Fin.induction with
      | zero => exact h0
      | succ j ih => exact (heq j).symm.trans ih
    rw [hc] at hp
    exact (lt_irrefl _ hp)
  · rintro ⟨i, hi⟩
    exact lt_of_le_of_lt (Fin.zero_le _) (lt_of_lt_of_le hi (hm (Fin.le_last _)))

/-- Every admissible prefix has an earliest strict transition; every earlier
step is a stay. This fixes the time tie-breaking convention constructively at
the finite-set level, without a numerical threshold search. -/
theorem exists_first_transition {n : ℕ} {t : Fin k}
    {h : Fin (n + 1) → Fin (k + 1)} (hh : h ∈ tpathMono n 0 t.succ) :
    ∃ i : Fin n, h i.castSucc < h i.succ ∧
      ∀ j : Fin n, j < i → h j.castSucc = h j.succ := by
  obtain ⟨h0, ht, hm⟩ := tpathMono_monotone_iff.mp hh
  obtain ⟨i, hi⟩ := (positive_endpoint_iff_transition h h0 hm).mp
    (by rw [ht]; exact Fin.succ_pos t)
  have hn : (tpathStrict h).Nonempty := ⟨i, by simp [tpathStrict, hi]⟩
  refine ⟨(tpathStrict h).min' hn, ?_, ?_⟩
  · simpa [tpathStrict] using (tpathStrict h).min'_mem hn
  · intro j hj
    apply le_antisymm (hm (Fin.castSucc_le_succ j))
    apply le_of_not_gt
    intro hs
    have hjm : j ∈ tpathStrict h := by simp [tpathStrict, hs]
    exact (not_le_of_gt hj) ((tpathStrict h).min'_le j hjm)

/-- A finite first-transition value is attained by an actual prefix path,
with a definite earliest transition and no earlier nonstay step. -/
theorem exists_attaining_path {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {n : ℕ} (x : Fin n → σ) (S : TMat k) (e : Fin k)
    (hv : value (linProd letter n x) S e ≠ ⊥) :
    ∃ (t : Fin k) (h : Fin (n + 1) → Fin (k + 1)) (i : Fin n),
      h ∈ tpathMono n 0 t.succ ∧
      tpathWeight letter x h + S t e = value (linProd letter n x) S e ∧
      h i.castSucc < h i.succ ∧
      ∀ j : Fin n, j < i → h j.castSucc = h j.succ := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨e⟩)
    (fun t => linProd letter n x 0 t.succ + S t e)
  have hp : linProd letter n x 0 t.succ ≠ ⊥ := by
    intro hb
    apply hv
    change (Finset.univ.sup fun t => linProd letter n x 0 t.succ + S t e) = ⊥
    rw [ht, hb, WithBot.bot_add]
  obtain ⟨h, hh, hw, _⟩ := exists_optimal_tpath hL n x hp
  obtain ⟨i, hi, he⟩ := exists_first_transition hh
  exact ⟨t, h, i, hh, by rw [← hw]; exact ht.symm, hi, he⟩

/-- A prefix path followed by the cached continuation never exceeds the
first-transition optimum. -/
theorem path_le_value {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {n : ℕ} (x : Fin n → σ) (S : TMat k) (e t : Fin k)
    {h : Fin (n + 1) → Fin (k + 1)} (hh : h ∈ tpathMono n 0 t.succ) :
    tpathWeight letter x h + S t e ≤ value (linProd letter n x) S e := by
  apply le_trans _ (Finset.le_sup (f := fun t => linProd letter n x 0 t.succ + S t e)
    (Finset.mem_univ t))
  apply add_le_add _ le_rfl
  rw [linProd_eq_sup_tpathMono hL]
  exact Finset.le_sup hh

/-- A finite optimum has a globally earliest first-transition witness. Its
first transition is no later than any strict transition on any other optimal
prefix path. Thus numerical ties have a well-defined canonical time. -/
theorem exists_canonical_first_transition {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {n : ℕ} (x : Fin n → σ) (S : TMat k) (e : Fin k)
    (hv : value (linProd letter n x) S e ≠ ⊥) :
    ∃ (t : Fin k) (h : Fin (n + 1) → Fin (k + 1)) (i : Fin n),
      h ∈ tpathMono n 0 t.succ ∧
      tpathWeight letter x h + S t e = value (linProd letter n x) S e ∧
      h i.castSucc < h i.succ ∧
      (∀ j : Fin n, j < i → h j.castSucc = h j.succ) ∧
      ∀ (u : Fin k) (g : Fin (n + 1) → Fin (k + 1)) (j : Fin n),
        g ∈ tpathMono n 0 u.succ →
        tpathWeight letter x g + S u e = value (linProd letter n x) S e →
        g j.castSucc < g j.succ → i ≤ j := by
  classical
  let P : Fin n → Prop := fun i =>
    ∃ (t : Fin k) (h : Fin (n + 1) → Fin (k + 1)),
      h ∈ tpathMono n 0 t.succ ∧
      tpathWeight letter x h + S t e = value (linProd letter n x) S e ∧
      h i.castSucc < h i.succ
  let A := Finset.univ.filter P
  have memA (j : Fin n) : j ∈ A ↔ P j := by simp [A]
  obtain ⟨t, h, i, hh, hw, hi, _⟩ := exists_attaining_path hL x S e hv
  have hn : A.Nonempty := ⟨i, (memA i).mpr ⟨t, h, hh, hw, hi⟩⟩
  obtain ⟨u, g, hg, hgw, hgi⟩ := (memA _).mp (A.min'_mem hn)
  have hmin : ∀ (v : Fin k) (f : Fin (n + 1) → Fin (k + 1)) (j : Fin n),
      f ∈ tpathMono n 0 v.succ →
      tpathWeight letter x f + S v e = value (linProd letter n x) S e →
      f j.castSucc < f j.succ → A.min' hn ≤ j := by
    intro v f j hf hw hj
    exact A.min'_le j ((memA j).mpr ⟨v, f, hf, hw, hj⟩)
  refine ⟨u, g, A.min' hn, hg, hgw, hgi, ?_, hmin⟩
  intro j hj
  apply le_antisymm ((tpathMono_monotone_iff.mp hg).2.2 (Fin.castSucc_le_succ j))
  exact le_of_not_gt fun hs => (not_le_of_gt hj) (hmin u g j hg hgw hs)

/-- The cache update on descent into the left half is the exact proper
product of the right half and the old suffix. -/
noncomputable def updateCache (Y : TMat (k + 1)) (S : TMat k) : TMat k :=
  tmul (trailingPrincipal Y) S

/-- If a cache represents a genuine suffix, its update represents the
concatenated right-half and suffix, without inspecting that suffix again. -/
theorem updateCache_exact {Y Z : TMat (k + 1)} (hY : IsUtri Y) :
    updateCache Y (trailingPrincipal Z) = trailingPrincipal (tmul Y Z) := by
  exact (trailingPrincipal_tmul hY Z).symm

/-- Splitting the interval partitions paths by whether their first strict
transition is in its left or right half. The left expression is exactly
`eq:ut-first-transition`; staying at zero throughout the left half costs zero. -/
theorem value_split {X : TMat (k + 1)} (hX : IsUtri X)
    (Y : TMat (k + 1)) (S : TMat k) (e : Fin k) :
    value (tmul X Y) S e =
      value X (updateCache Y S) e ⊔ value Y S e := by
  unfold value updateCache
  apply le_antisymm
  · apply Finset.sup_le
    intro t _
    rw [tmul, sup_add]
    apply Finset.sup_le
    intro v _
    refine Fin.cases ?_ (fun j => ?_) v
    · rw [hX.diag, zero_add]
      exact le_sup_of_le_right (Finset.le_sup (f := fun t => Y 0 t.succ + S t e)
        (Finset.mem_univ t))
    · apply le_sup_of_le_left
      apply le_trans _ (Finset.le_sup (Finset.mem_univ j))
      rw [add_assoc]
      exact add_le_add le_rfl (Finset.le_sup (f := fun t => trailingPrincipal Y j t + S t e)
        (Finset.mem_univ t))
  · apply sup_le
    · apply Finset.sup_le
      intro j _
      rw [tmul, add_sup]
      apply Finset.sup_le
      intro t _
      apply le_trans _ (Finset.le_sup (Finset.mem_univ t))
      rw [← add_assoc]
      exact add_le_add (Finset.le_sup (f := fun v => X 0 v + Y v t.succ)
        (Finset.mem_univ j.succ)) le_rfl
    · apply Finset.sup_le
      intro t _
      apply le_trans _ (Finset.le_sup (Finset.mem_univ t))
      apply add_le_add _ le_rfl
      have hh := Finset.le_sup (f := fun v => X 0 v + Y v t.succ)
        (Finset.mem_univ (0 : Fin (k + 1)))
      simpa only [hX.diag, zero_add, tmul] using hh

/-- At the top endpoint the last summand is exactly the current-width
scalar entry. Every other prefix entry belongs to the leading proper product;
the continuation is entirely in the trailing proper product. -/
theorem value_scalar_proper (X : TMat (k + 2)) {S : TMat (k + 1)}
    (hS : IsUtri S) :
    value X S (Fin.last k) = X 0 (Fin.last (k + 1)) ⊔
      Finset.univ.sup (fun t : Fin k =>
        leadingPrincipal X 0 t.succ + S t.castSucc (Fin.last k)) := by
  unfold value
  apply le_antisymm
  · apply Finset.sup_le
    intro t _
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simpa only [Fin.succ_last, hS.diag, add_zero] using
        (le_sup_left : X 0 (Fin.last (k + 1)) ≤
          X 0 (Fin.last (k + 1)) ⊔ Finset.univ.sup
            (fun t : Fin k => leadingPrincipal X 0 t.succ + S t.castSucc (Fin.last k)))
    · apply le_sup_of_le_right
      simpa only [leadingPrincipal, Fin.succ_castSucc, Fin.castSucc_zero] using
        (Finset.le_sup (f := fun t : Fin k =>
          leadingPrincipal X 0 t.succ + S t.castSucc (Fin.last k)) (Finset.mem_univ j))
  · apply sup_le
    · simpa only [Fin.succ_last, hS.diag, add_zero] using
        (Finset.le_sup (f := fun t => X 0 t.succ + S t (Fin.last k))
          (Finset.mem_univ (Fin.last k)))
    · apply Finset.sup_le
      intro j _
      simpa only [leadingPrincipal, Fin.succ_castSucc, Fin.castSucc_zero] using
        (Finset.le_sup (f := fun t => X 0 t.succ + S t (Fin.last k))
          (Finset.mem_univ j.castSucc))

/-- The cache remains unitriangular after an update. -/
theorem updateCache_utri {Y : TMat (k + 1)} {S : TMat k}
    (hY : IsUtri Y) (hS : IsUtri S) : IsUtri (updateCache Y S) :=
  hY.trailingPrincipal.tmul hS

/-- The exact first-transition-in-left-half expression for word intervals.
Its suffix is a proper product, and its left side is a maximum of path weights. -/
theorem first_transition_formula {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {m n : ℕ} (x : Fin m → σ) (y : Fin n → σ) (S : TMat k) (e : Fin k) :
    pathValue letter x (updateCache (linProd letter n y) S) e =
      Finset.univ.sup (fun t : Fin k => linProd letter m x 0 t.succ +
        tmul (linProd (fun a => trailingPrincipal (letter a)) n y) S t e) := by
  rw [pathValue_eq_value hL]
  unfold value updateCache
  rw [trailingPrincipal_linProd hL]

/-- A cache built from a suffix word updates to the exact concatenated
proper product, including empty right halves and empty old suffixes. -/
theorem updateCache_word {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {m n : ℕ} (y : Fin m → σ) (z : Fin n → σ) :
    updateCache (linProd letter m y)
      (linProd (fun a => trailingPrincipal (letter a)) n z) =
    linProd (fun a => trailingPrincipal (letter a)) (m + n) (Fin.append y z) := by
  unfold updateCache
  rw [trailingPrincipal_linProd hL, pureSwitching_linProd_append]

/-- An empty current interval cannot contain a first transition, even with
an arbitrary finite cached suffix. -/
@[simp] theorem value_empty (S : TMat k) (e : Fin k) :
    value (tone (k + 1)) S e = ⊥ := by
  apply (Finset.sup_eq_bot_iff _ _).mpr
  intro t _
  simp [tone, Ne.symm (Fin.succ_ne_zero t)]

/-- A finite optimum selects the left half on ties. If the left value differs
from the optimum, the right half attains it and the left value is strictly worse. -/
theorem choose_half {X : TMat (k + 1)} (hX : IsUtri X)
    (Y : TMat (k + 1)) (S : TMat k) (e : Fin k) :
    value X (updateCache Y S) e = value (tmul X Y) S e ∨
      (value X (updateCache Y S) e < value (tmul X Y) S e ∧
        value Y S e = value (tmul X Y) S e) := by
  rw [value_split hX]
  rcases le_total (value Y S e) (value X (updateCache Y S) e) with h | h
  · exact Or.inl (sup_eq_left.mpr h).symm
  · by_cases he : value X (updateCache Y S) e = value Y S e
    · exact Or.inl (by rw [he, sup_idem])
    · rw [sup_eq_right.mpr h]
      exact Or.inr ⟨lt_of_le_of_ne h he, rfl⟩

/-- The test selecting the left half succeeds exactly when an actual path
whose first transition is in that half attains the overall optimum. The finite
hypothesis excludes the spurious equality of two missing values. -/
theorem choose_left_iff_path {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat (k + 1)} (hL : ∀ a, IsUtri (letter a))
    {m : ℕ} (x : Fin m → σ) (Y : TMat (k + 1)) (S : TMat k) (e : Fin k)
    (hv : value (tmul (linProd letter m x) Y) S e ≠ ⊥) :
    value (linProd letter m x) (updateCache Y S) e =
        value (tmul (linProd letter m x) Y) S e ↔
      ∃ (t : Fin k) (h : Fin (m + 1) → Fin (k + 1)),
        h ∈ tpathMono m 0 t.succ ∧
        tpathWeight letter x h + updateCache Y S t e =
          value (tmul (linProd letter m x) Y) S e := by
  constructor
  · intro he
    obtain ⟨t, h, _, hh, hw, _⟩ := exists_attaining_path hL x (updateCache Y S) e
      (fun hb => hv (he.symm.trans hb))
    exact ⟨t, h, hh, hw.trans he⟩
  · rintro ⟨t, h, hh, hw⟩
    apply le_antisymm
    · rw [value_split (isUtri_linProd hL _ _)]
      exact le_sup_left
    · rw [← hw]
      exact path_le_value hL x (updateCache Y S) e t hh

/-- A missing optimum means neither half has a finite admissible path. -/
theorem missing_iff {X : TMat (k + 1)} (hX : IsUtri X)
    (Y : TMat (k + 1)) (S : TMat k) (e : Fin k) :
    value (tmul X Y) S e = ⊥ ↔
      value X (updateCache Y S) e = ⊥ ∧ value Y S e = ⊥ := by
  rw [value_split hX, sup_eq_bot_iff]

end MonoidProduct.CanonicalFirstTransition
