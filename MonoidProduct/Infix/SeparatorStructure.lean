import MonoidProduct.Infix.Defs

/-!
# Exact combinatorics of adaptive separators

These are the deterministic structural facts used in the square-root clean-infix
construction (constant.tex, Lemma `infix-separator` and Theorem `infix-sqrt`).
No quantum-search or factorization assumption is used here.
-/

namespace MonoidProduct.Infix

/-- Number of occurrences of `2` in a word. -/
def twoCount {m : ℕ} (x : Word m) : ℕ :=
  (Finset.univ.filter fun i => x i = 2).card

/-- The strict prefix before a separator. -/
def leftWord {m : ℕ} (x : Word m) (k : Fin m) : Word k.val :=
  fun i => x ⟨i.val, by omega⟩

/-- The strict suffix after a separator. -/
def rightWord {m : ℕ} (x : Word m) (k : Fin m) : Word (m - (k.val + 1)) :=
  fun i => x ⟨k.val + 1 + i.val, by omega⟩

/-- Both strict children have smaller physical length than their parent. -/
theorem child_lengths_lt {m : ℕ} (k : Fin m) :
    k.val < m ∧ m - (k.val + 1) < m := by omega

/-- The strict children together omit exactly the separator position. -/
theorem child_lengths_add {m : ℕ} (k : Fin m) :
    k.val + (m - (k.val + 1)) + 1 = m := by omega

/-- A witness in the strict prefix is also a witness in the parent word. -/
theorem witness_left_lift {m : ℕ} {x : Word m} {k : Fin m}
    {l r : Fin k.val} (h : IsWitness (leftWord x k) l r) :
    IsWitness x ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by
  rcases h with ⟨hlr, hl, hr, hz⟩
  refine ⟨hlr, hl, hr, ?_⟩
  intro q hlq hqr
  exact hz ⟨q.val, by change q.val < r.val at hqr; omega⟩ hlq hqr

/-- A witness in the strict suffix is also a witness in the parent word. -/
theorem witness_right_lift {m : ℕ} {x : Word m} {k : Fin m}
    {l r : Fin (m - (k.val + 1))} (h : IsWitness (rightWord x k) l r) :
    IsWitness x ⟨k.val + 1 + l.val, by omega⟩
      ⟨k.val + 1 + r.val, by omega⟩ := by
  rcases h with ⟨hlr, hl, hr, hz⟩
  refine ⟨by
    change k.val + 1 + l.val < k.val + 1 + r.val
    exact Nat.add_lt_add_left hlr _, hl, hr, ?_⟩
  intro q hlq hqr
  have hq : k.val + 1 ≤ q.val := by change k.val + 1 + l.val < q.val at hlq; omega
  have he : k.val + 1 + (q.val - (k.val + 1)) = q.val := by omega
  have hh := hz ⟨q.val - (k.val + 1), by omega⟩ (by
    change l.val < q.val - (k.val + 1)
    change k.val + 1 + l.val < q.val at hlq
    omega)
    (by change q.val - (k.val + 1) < r.val; change q.val < k.val + 1 + r.val at hqr; omega)
  simpa only [rightWord, he, Fin.eta] using hh

/-- A symbol `1` prevents every clean witness from crossing the separator. -/
theorem witness_side_of_one {m : ℕ} {x : Word m} {k l r : Fin m}
    (hk : x k = 1) (h : IsWitness x l r) : r < k ∨ k < l := by
  rcases h with ⟨hlr, hl, hr, hz⟩
  have hkl : k ≠ l := by intro e; subst k; rw [hl] at hk; contradiction
  have hkr : k ≠ r := by intro e; subst k; rw [hr] at hk; contradiction
  by_contra hn
  push Not at hn
  have hlk : l < k := lt_of_le_of_ne hn.2 (Ne.symm hkl)
  have hkr' : k < r := lt_of_le_of_ne hn.1 hkr
  have := hz k hlk hkr'
  rw [hk] at this
  contradiction

/-- Splitting at `1` expresses clean infix as the OR of its two strict children. -/
theorem inf_split_iff {m : ℕ} {x : Word m} {k : Fin m} (hk : x k = 1) :
    inf m x = true ↔ inf k.val (leftWord x k) = true ∨
      inf (m - (k.val + 1)) (rightWord x k) = true := by
  simp only [inf_eq_true_iff]
  constructor
  · rintro ⟨l, r, h⟩
    rcases witness_side_of_one hk h with hrk | hkl
    · left
      refine ⟨⟨l.val, by
        have := h.1
        change l.val < r.val at this
        change r.val < k.val at hrk
        omega⟩,
        ⟨r.val, hrk⟩, h.1, h.2.1, h.2.2.1, ?_⟩
      intro q hlq hqr
      exact h.2.2.2 ⟨q.val, by omega⟩ hlq hqr
    · right
      have hle : k.val + 1 + (l.val - (k.val + 1)) = l.val := by change k.val < l.val at hkl; omega
      have hre : k.val + 1 + (r.val - (k.val + 1)) = r.val := by
        have := h.1
        change l.val < r.val at this
        omega
      refine ⟨⟨l.val - (k.val + 1), by omega⟩,
        ⟨r.val - (k.val + 1), by omega⟩, ?_, ?_, ?_, ?_⟩
      · change l.val - (k.val + 1) < r.val - (k.val + 1)
        have := h.1; change l.val < r.val at this; omega
      · simpa only [rightWord, hle, Fin.eta] using h.2.1
      · simpa only [rightWord, hre, Fin.eta] using h.2.2.1
      · intro q hlq hqr
        apply h.2.2.2
        · change l.val < k.val + 1 + q.val
          change l.val - (k.val + 1) < q.val at hlq
          omega
        · change k.val + 1 + q.val < r.val
          change q.val < r.val - (k.val + 1) at hqr
          omega
  · rintro (⟨l, r, h⟩ | ⟨l, r, h⟩)
    · exact ⟨_, _, witness_left_lift h⟩
    · exact ⟨_, _, witness_right_lift h⟩

/-- Equivalent Boolean OR identity at a valid separator. -/
theorem inf_split {m : ℕ} {x : Word m} {k : Fin m} (hk : x k = 1) :
    inf m x = (inf k.val (leftWord x k) ||
      inf (m - (k.val + 1)) (rightWord x k)) := by
  apply Bool.eq_iff_iff.mpr
  simpa using inf_split_iff hk

/-- A negative parent has two negative children at a valid separator. -/
theorem negative_children {m : ℕ} {x : Word m} {k : Fin m}
    (hk : x k = 1) (h : inf m x = false) :
    inf k.val (leftWord x k) = false ∧
      inf (m - (k.val + 1)) (rightWord x k) = false := by
  have he := inf_split hk
  rw [h] at he
  simpa using he.symm

/-- A positive word has at least two physical positions. -/
theorem length_two_le_of_positive {m : ℕ} {x : Word m} (h : inf m x = true) :
    2 ≤ m := by
  obtain ⟨l, r, h⟩ := inf_eq_true_iff.mp h
  have := h.1
  change l.val < r.val at this
  omega

/-- A positive parent split at `1` has a nonempty positive strict child. -/
theorem positive_child_nonempty {m : ℕ} {x : Word m} {k : Fin m}
    (hk : x k = 1) (h : inf m x = true) :
    (0 < k.val ∧ inf k.val (leftWord x k) = true) ∨
      (0 < m - (k.val + 1) ∧ inf (m - (k.val + 1)) (rightWord x k) = true) := by
  rcases (inf_split_iff hk).mp h with hl | hr
  · exact Or.inl ⟨by have := length_two_le_of_positive hl; omega, hl⟩
  · exact Or.inr ⟨by have := length_two_le_of_positive hr; omega, hr⟩

/-- On opposite outputs a common valid separator supplies a nonempty child
with opposite outputs, suitable for the recursive oriented constraint. -/
theorem opposite_child {m : ℕ} {x y : Word m} {k : Fin m}
    (hxk : x k = 1) (hyk : y k = 1) (hx : inf m x = true) (hy : inf m y = false) :
    (0 < k.val ∧ inf k.val (leftWord x k) = true ∧
      inf k.val (leftWord y k) = false) ∨
    (0 < m - (k.val + 1) ∧ inf (m - (k.val + 1)) (rightWord x k) = true ∧
      inf (m - (k.val + 1)) (rightWord y k) = false) := by
  obtain ⟨hyl, hyr⟩ := negative_children hyk hy
  rcases positive_child_nonempty hxk hx with ⟨hl, hp⟩ | ⟨hr, hp⟩
  · exact Or.inl ⟨hl, hp, hyl⟩
  · exact Or.inr ⟨hr, hp, hyr⟩

/-- Prefix count as a count of positions of the parent word. -/
theorem twoCount_leftWord {m : ℕ} (x : Word m) (k : Fin m) :
    twoCount (leftWord x k) =
      (Finset.univ.filter fun i : Fin m => i < k ∧ x i = 2).card := by
  unfold twoCount
  apply Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin m))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i.isLt, hi⟩
  · intro i hi j hj hij
    exact Fin.ext (congrArg (fun z : Fin m => z.val) hij)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, hj.1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩

/-- Suffix count as a count of positions of the parent word. -/
theorem twoCount_rightWord {m : ℕ} (x : Word m) (k : Fin m) :
    twoCount (rightWord x k) =
      (Finset.univ.filter fun i : Fin m => k < i ∧ x i = 2).card := by
  unfold twoCount
  apply Finset.card_bij (fun i _ => (⟨k.val + 1 + i.val, by omega⟩ : Fin m))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by change k.val < k.val + 1 + i.val; omega, hi⟩
  · intro i hi j hj hij
    apply Fin.ext
    have := congrArg Fin.val hij
    dsimp at this
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have he : k.val + 1 + (j.val - (k.val + 1)) = j.val := by
      have := hj.1; change k.val < j.val at this; omega
    refine ⟨⟨j.val - (k.val + 1), by omega⟩, ?_, Fin.ext he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [rightWord, he, Fin.eta] using hj.2

/-- At a separator `1`, child counts of `2` add exactly to the parent count. -/
theorem twoCount_children_add {m : ℕ} {x : Word m} {k : Fin m} (hk : x k = 1) :
    twoCount (leftWord x k) + twoCount (rightWord x k) = twoCount x := by
  rw [twoCount_leftWord, twoCount_rightWord]
  have hd : Disjoint (Finset.univ.filter fun i : Fin m => i < k ∧ x i = 2)
      (Finset.univ.filter fun i : Fin m => k < i ∧ x i = 2) := by
    apply Finset.disjoint_left.mpr
    intro i hl hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
    exact (lt_asymm hl.1 hr.1)
  rw [← Finset.card_union_of_disjoint hd]
  unfold twoCount
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h) <;> exact h.2
  · intro hi
    have hne : i ≠ k := by intro e; subst i; rw [hk] at hi; contradiction
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, hi⟩
    · exact Or.inr ⟨h, hi⟩

/-- Each child contains no more `2`s than the parent at a valid separator. -/
theorem twoCount_children_le {m : ℕ} {x : Word m} {k : Fin m} (hk : x k = 1) :
    twoCount (leftWord x k) ≤ twoCount x ∧
      twoCount (rightWord x k) ≤ twoCount x := by
  have := twoCount_children_add hk
  omega

/-- Counts never exceed physical word length. -/
theorem twoCount_le_length {m : ℕ} (x : Word m) : twoCount x ≤ m := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- Exact output labels of the adaptive separator procedure. -/
inductive SeparatorLabel (m : ℕ) where
  | ZERO
  | PAIR (i j : Fin m) (h : i < j)
  | SPLIT (k : Fin m)
  | FAIL
  deriving DecidableEq, Fintype

/-- Exact validity predicates; `M` is the fixed low-count threshold. -/
def SeparatorLabel.Valid {m : ℕ} (M : ℕ) (x : Word m) : SeparatorLabel m → Prop
  | .ZERO => twoCount x < M ∧ inf m x = false
  | .PAIR i j _ => IsWitness x i j
  | .SPLIT k => x k = 1
  | .FAIL => False

/-- Exact label validity is decidable on finite words. -/
instance {m : ℕ} (M : ℕ) (x : Word m) (p : SeparatorLabel m) :
    Decidable (p.Valid M x) := by
  cases p <;> dsimp [SeparatorLabel.Valid] <;> infer_instance

/-- Terminal labels, including the impossible failure label, do not recurse. -/
def SeparatorLabel.Terminal {m : ℕ} : SeparatorLabel m → Prop
  | .SPLIT _ => False
  | _ => True

/-- A common valid terminal label forces the outputs to agree. -/
theorem SeparatorLabel.common_terminal_output_eq {m M : ℕ} {x y : Word m}
    {p : SeparatorLabel m} (ht : p.Terminal) (hx : p.Valid M x) (hy : p.Valid M y) :
    inf m x = inf m y := by
  cases p with
  | ZERO => exact hx.2.trans hy.2.symm
  | PAIR i j hij =>
    exact (inf_eq_true_iff.mpr ⟨i, j, hx⟩).trans (inf_eq_true_iff.mpr ⟨i, j, hy⟩).symm
  | SPLIT k => exact False.elim ht
  | FAIL => exact False.elim hx

/-- On opposite outputs, every common valid label must be a split at a common `1`. -/
theorem SeparatorLabel.common_valid_of_opposite {m M : ℕ} {x y : Word m}
    {p : SeparatorLabel m} (hxy : inf m x ≠ inf m y)
    (hx : p.Valid M x) (hy : p.Valid M y) :
    ∃ k, p = .SPLIT k ∧ x k = 1 ∧ y k = 1 := by
  cases p with
  | SPLIT k => exact ⟨k, rfl, hx, hy⟩
  | ZERO =>
    exact False.elim (hxy (SeparatorLabel.common_terminal_output_eq (p := .ZERO) trivial hx hy))
  | PAIR i j hij =>
    exact False.elim
      (hxy (SeparatorLabel.common_terminal_output_eq (p := .PAIR i j hij) trivial hx hy))
  | FAIL => exact False.elim hx

end MonoidProduct.Infix
