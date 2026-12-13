import MonoidProduct.Tropical.Defs
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Random halving gives sparse batches

Use independent bits to form a decreasing sequence of item sets.
Process the sets in reverse. A failed sparsity bound forces the next
bit of every top-ranked item, even if some scores tie. We count bad
seeds by freeing these forced bits in disjoint subcubes.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset

variable {δ α J : Type} [Fintype δ] [DecidableEq δ] [Fintype α] [DecidableEq α]
  [Fintype J] [DecidableEq J] {s H : ℕ}

private lemma forced_bits (bad : Finset (δ → Bool)) (D : (δ → Bool) → Finset δ)
    (b : Bool) (hfix : ∀ x ∈ bad, ∀ i ∈ D x, x i = b)
    (hstable : ∀ x y, (∀ i ∉ D x, x i = y i) → D x = D y)
    (hsize : ∀ x ∈ bad, s ≤ (D x).card) :
    bad.card * 2 ^ s ≤ Fintype.card (δ → Bool) := by
  let change (x : δ → Bool) (T : Finset δ) (i : δ) := if i ∈ T then !b else x i
  let cube (x : δ → Bool) := (D x).powerset.image (change x)
  have hcard (x : δ → Bool) (hx : x ∈ bad) : 2 ^ s ≤ (cube x).card := by
    have hi : Set.InjOn (change x) ↑(D x).powerset := by
      intro T hT U hU he
      ext i
      by_cases hd : i ∈ D x
      · have hh := congrFun he i
        by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;>
          simp [change, ht, hu, hfix x hx i hd] at hh ⊢
      · exact iff_of_false (fun hi => hd (mem_powerset.mp hT hi))
          (fun hi => hd (mem_powerset.mp hU hi))
    rw [show cube x = _ from rfl, card_image_iff.mpr hi, card_powerset]
    exact Nat.pow_le_pow_right (by decide) (hsize x hx)
  have hd (x y : δ → Bool) (hy : y ∈ cube x) :
      (∀ i ∉ D x, x i = y i) ∧ D x = D y := by
    have he : ∀ i ∉ D x, x i = y i := by
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hy
      exact fun i hi => by simp [change, show i ∉ T from fun hi' => hi (mem_powerset.mp ht hi')]
    exact ⟨he, hstable x y he⟩
  have hdisj : (↑bad : Set (δ → Bool)).PairwiseDisjoint cube := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨ex, hx'⟩ := hd x z hzx
    obtain ⟨ey, hy'⟩ := hd y z hzy
    have hxy := hx'.trans hy'.symm
    apply hne
    funext i
    by_cases hi : i ∈ D x
    · exact (hfix x hx i hi).trans (hfix y hy i (hxy ▸ hi)).symm
    · exact (ex i hi).trans (ey i (hxy ▸ hi)).symm
  have he := card_le_univ (bad.biUnion cube)
  rw [card_biUnion hdisj] at he
  exact le_trans (by simpa using sum_le_sum hcard) he

private def topItems (s : ℕ) (T : Finset α) (f : α → Trop) :=
  T.filter fun i => (T.filter fun j => f i < f j).card < s

private lemma card_top (f : α → Trop) {T : Finset α} (ht : s ≤ T.card) :
    s ≤ (topItems s T f).card := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card (h.trans_le ht)
  obtain ⟨i, hi, hmax⟩ := exists_max_image (T \ topItems s T f) f
    ⟨a, mem_sdiff.mpr ⟨ha, ha'⟩⟩
  have he : (T.filter fun j => f i < f j) ⊆ topItems s T f := by
    intro j hj
    obtain ⟨hj, hlt⟩ := mem_filter.mp hj
    by_contra hj'
    exact hlt.not_ge (hmax j (mem_sdiff.mpr ⟨hj, hj'⟩))
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,
    (card_le_card he).trans_lt h⟩)

/-- A public seed gives H independent bits per item. -/
abbrev Seed (α : Type) (H : ℕ) := Fin H × α → Bool

/-- The first t coin tests have retained the item. -/
def pool (x : Seed α H) (t : ℕ) : Finset α :=
  univ.filter fun a => ∀ i : Fin H, i.val < t → x (i, a) = false

/-- Items that strictly improve on the next smaller pool. -/
def updates (f : α → Trop) (x : Seed α H) (i : Fin H) :=
  (pool x i.val).filter fun a => (pool x (i.val + 1)).sup f < f a

/-- The probability of at least s strict improvements in a fixed
column at a fixed level is at most two to the minus s. -/
theorem updates_tail (s : ℕ) (i : Fin H) (f : α → Trop) :
    (univ.filter fun x : Seed α H => s ≤ (updates f x i).card).card * 2 ^ s ≤
      Fintype.card (Seed α H) := by
  let D (x : Seed α H) := (topItems s (pool x i.val) f).image fun a => (i, a)
  apply forced_bits _ D true
  · intro x hx u hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨ha, htop⟩ := mem_filter.mp ha
    by_contra he
    have ha' : a ∈ pool x (i.val + 1) := by
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
      by_cases he' : j = i
      · simpa [he'] using he
      · exact (mem_filter.mp ha).2 j (by omega)
    have hs := (mem_filter.mp hx).2
    apply htop.not_ge
    refine hs.trans (card_le_card fun b hb => ?_)
    obtain ⟨hb, ht⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb, lt_of_le_of_lt (Finset.le_sup ha') ht⟩
  · intro x y he
    have hpool : pool x i.val = pool y i.val := by
      ext a
      have hxy (j : Fin H) (hj : j.val < i.val) : x (j, a) = y (j, a) := by
        apply he
        simp [D, show i ≠ j by omega]
      simp only [pool, mem_filter, mem_univ, true_and]
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hxy j hj]
    simp [D, hpool]
  · intro x hx
    unfold D
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]
    exact card_top f ((mem_filter.mp hx).2.trans (card_le_card (filter_subset _ _)))

private lemma surviving (a : α) (H : ℕ) :
    (univ.filter fun x : Seed α H => a ∈ pool x H).card * 2 ^ H ≤
      Fintype.card (Seed α H) := by
  apply forced_bits _ (fun _ => univ.image fun i : Fin H => (i, a)) false
  · intro x hx u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp (mem_filter.mp hx).2).2 i i.isLt
  · exact fun _ _ _ => rfl
  · intro _ _
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
    simp

/-- The terminal pool is empty and the sparsity cap holds at every
level and in every column. -/
def GoodOrder (Z : α → J → Trop) (x : Seed α H) : Prop :=
  pool x H = ∅ ∧ ∀ i : Fin H, ∀ j, (updates (fun a => Z a j) x i).card < H

open scoped Classical in
/-- One common random order suffices for every column. This is a
pointwise bound for each input, without a union bound over inputs. -/
theorem order_failure (Z : α → J → Trop)
    (hH : 16 * (Fintype.card α + H * Fintype.card J) ≤ 2 ^ H) :
    16 * (univ.filter fun x : Seed α H => ¬ GoodOrder Z x).card ≤
      Fintype.card (Seed α H) := by
  let Ω := Seed α H
  let B : α ⊕ (Fin H × J) → Finset Ω := Sum.elim
    (fun a => univ.filter fun x => a ∈ pool x H)
    (fun p => univ.filter fun x => H ≤ (updates (fun a => Z a p.2) x p.1).card)
  have hsub : (univ.filter fun x : Ω => ¬ GoodOrder Z x) ⊆ univ.biUnion B := by
    intro x hx
    have he := (mem_filter.mp hx).2
    by_contra hn
    apply he
    constructor
    · apply eq_empty_of_forall_notMem
      intro a ha
      exact hn (mem_biUnion.mpr ⟨Sum.inl a, mem_univ _, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
    · intro i j
      by_contra! hb
      exact hn (mem_biUnion.mpr ⟨Sum.inr (i, j), mem_univ _, mem_filter.mpr ⟨mem_univ _, hb⟩⟩)
  have hB (p : α ⊕ (Fin H × J)) (_ : p ∈ univ) :
      (B p).card * 2 ^ H ≤ Fintype.card Ω := by
    rcases p with a | ⟨i, j⟩
    · exact surviving a H
    · exact updates_tail H i (fun a => Z a j)
  have hsum := sum_le_sum hB
  rw [← sum_mul, sum_const, smul_eq_mul, card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at hsum
  apply le_trans (Nat.mul_le_mul_left 16 ((card_le_card hsub).trans card_biUnion_le))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ H)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ hsum).trans (by
    rw [← mul_assoc, mul_comm (Fintype.card Ω)]
    exact Nat.mul_le_mul_right _ hH)

end MonoidProduct.Tropical.LongProduct
