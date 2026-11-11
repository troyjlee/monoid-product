import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

set_option linter.style.header false

/-! # Finite public tie perturbations

A positive perturbation separates every pair of distinct values in a finite public
alphabet, and orders ties by natural codes. Values may be negative. The scale
is chosen from the entire alphabet, independently of any oracle input. This is
nonuniform preprocessing and makes no preprocessing-time or query-cost claim.
-/

namespace MonoidProduct.Tropical.FiniteTiePerturbation

private theorem positive_lower_bound {T : Type*} (s : Finset T) (f : T → ℝ)
    (hf : ∀ t ∈ s, 0 < f t) : ∃ δ > 0, ∀ t ∈ s, δ < f t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hb⟩ := ih (by intro t ht; exact hf t (Finset.mem_insert_of_mem ht))
    refine ⟨min δ (f a / 2), lt_min hδ (by simpa using half_pos (hf a (by simp))), ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hf t (by simp)])
    · exact lt_of_le_of_lt (min_le_left _ _) (hb t ht)

/-- A positive scale whose total bounded code penalty is smaller than every
strict value gap in the finite alphabet, including when the alphabet is empty
or constant. The scale depends only on the public value map and code bound. -/
theorem exists_gap_scale {T : Type*} [Finite T] (value : T → ℝ) (M : ℕ) :
    ∃ δ > 0, ∀ a b, value a < value b → δ * M < value b - value a := by
  classical
  let := Fintype.ofFinite T
  let f : T × T → ℝ := fun p =>
    if value p.1 < value p.2 then (value p.2 - value p.1) / (M + 1) else 1
  have hf : ∀ p ∈ (Finset.univ : Finset (T × T)), 0 < f p := by
    intro p _
    dsimp [f]
    split_ifs with h
    · exact div_pos (sub_pos.mpr h) (by positivity)
    · norm_num
  obtain ⟨δ, hδ, hb⟩ := positive_lower_bound Finset.univ f hf
  refine ⟨δ, hδ, ?_⟩
  intro a b hab
  have h := hb (a, b) (Finset.mem_univ _)
  dsimp [f] at h
  rw [ite_eq_left hab] at h
  have hm : (0 : ℝ) < M + 1 := by positivity
  have hmul := (lt_div_iff₀ hm).mp h
  nlinarith

/-- Perturbed score: a larger original value wins, and smaller natural codes
win ties. No lower bound on the original real value is needed. -/
def score (δ v : ℝ) (c : ℕ) : ℝ := v - δ * c

/-- A gap scale preserves strict value order for all codes up to the bound. -/
theorem score_lt_of_value_lt {T : Type*} {value : T → ℝ} {M : ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (hgap : ∀ a b, value a < value b → δ * M < value b - value a)
    {a b : T} {c d : ℕ} (_hc : c ≤ M) (hd : d ≤ M)
    (hab : value a < value b) : score δ (value a) c < score δ (value b) d := by
  have hdc : (d : ℝ) ≤ M := by exact_mod_cast hd
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hg := hgap a b hab
  dsimp [score]
  nlinarith

/-- Strict score comparison is exactly value-first order with reversed code
order on ties, uniformly over all members of the finite public alphabet. -/
theorem score_lt_iff {T : Type*} {value : T → ℝ} {M : ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (hgap : ∀ a b, value a < value b → δ * M < value b - value a)
    {a b : T} {c d : ℕ} (hc : c ≤ M) (hd : d ≤ M) :
    score δ (value a) c < score δ (value b) d ↔
      value a < value b ∨ (value a = value b ∧ d < c) := by
  constructor
  · intro h
    rcases lt_trichotomy (value a) (value b) with hab | hab | hab
    · exact Or.inl hab
    · right
      refine ⟨hab, ?_⟩
      have hcd : (d : ℝ) < c := by dsimp [score] at h; nlinarith
      exact_mod_cast hcd
    · exact False.elim (lt_asymm h (score_lt_of_value_lt hδ hgap hd hc hab))
  · rintro (hab | ⟨hab, hdc⟩)
    · exact score_lt_of_value_lt hδ hgap hc hd hab
    · have hdc' : (d : ℝ) < c := by exact_mod_cast hdc
      dsimp [score]
      nlinarith

/-- Equal perturbed scores imply equal original values and equal codes, and
conversely. Thus encoding is injective on distinct value/code pairs. -/
theorem score_eq_iff {T : Type*} {value : T → ℝ} {M : ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (hgap : ∀ a b, value a < value b → δ * M < value b - value a)
    {a b : T} {c d : ℕ} (hc : c ≤ M) (hd : d ≤ M) :
    score δ (value a) c = score δ (value b) d ↔ value a = value b ∧ c = d := by
  constructor
  · intro h
    have hv : value a = value b := by
      rcases lt_trichotomy (value a) (value b) with hab | hab | hab
      · have := score_lt_of_value_lt hδ hgap hc hd hab; linarith
      · exact hab
      · have := score_lt_of_value_lt hδ hgap hd hc hab; linarith
    refine ⟨hv, ?_⟩
    have hcd : (c : ℝ) = d := by dsimp [score] at h; nlinarith
    exact_mod_cast hcd
  · rintro ⟨hv, rfl⟩
    rw [hv]

/-- Base-`n+1` code of three positions; earlier positions have smaller codes. -/
def radixTripleCode (n : ℕ) (i j k : Fin n) : ℕ :=
  i.val * (n + 1)^2 + j.val * (n + 1) + k.val

private theorem radixPair_lt_iff {B a b c d : ℕ} (hb : b < B) (hd : d < B) :
    a * B + b < c * B + d ↔ a < c ∨ (a = c ∧ b < d) := by
  constructor
  · intro h
    rcases lt_trichotomy a c with hac | rfl | hca
    · exact Or.inl hac
    · exact Or.inr ⟨rfl, by omega⟩
    · have hm := Nat.mul_le_mul_right B (show c + 1 ≤ a by omega)
      nlinarith
  · rintro (hac | ⟨rfl, hbd⟩)
    · have hm := Nat.mul_le_mul_right B (show a + 1 ≤ c by omega)
      nlinarith
    · omega

/-- The radix code is less than the cube of its public base. -/
theorem radixTripleCode_lt {n : ℕ} (i j k : Fin n) :
    radixTripleCode n i j k < (n + 1)^3 := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have h₁ := Nat.mul_le_mul_right ((n + 1)^2) (show i.val + 1 ≤ n + 1 by omega)
  have h₂ := Nat.mul_le_mul_right (n + 1) (show j.val + 1 ≤ n + 1 by omega)
  dsimp [radixTripleCode]
  nlinarith [sq_nonneg (n + 1 : ℤ)]

/-- Strict code order is exactly lexicographic order of the three positions. -/
theorem radixTripleCode_lt_iff {n : ℕ} (i j k i' j' k' : Fin n) :
    radixTripleCode n i j k < radixTripleCode n i' j' k' ↔
      i < i' ∨ (i = i' ∧ (j < j' ∨ (j = j' ∧ k < k'))) := by
  have hk : k.val < n + 1 := by omega
  have hk' : k'.val < n + 1 := by omega
  have hj : j.val < n + 1 := by omega
  have hj' : j'.val < n + 1 := by omega
  have he (a b c : Fin n) : radixTripleCode n a b c =
      (a.val * (n + 1) + b.val) * (n + 1) + c.val := by
    dsimp [radixTripleCode]; ring
  rw [he, he, radixPair_lt_iff hk hk', radixPair_lt_iff hj hj']
  have eqpair : i.val * (n + 1) + j.val = i'.val * (n + 1) + j'.val ↔
      i = i' ∧ j = j' := by
    constructor
    · intro h
      have hn₁ := (radixPair_lt_iff hj hj').not.mp (not_lt.mpr (Nat.le_of_eq h.symm))
      have hn₂ := (radixPair_lt_iff hj' hj).not.mp (not_lt.mpr (Nat.le_of_eq h))
      constructor <;> apply Fin.ext <;> omega
    · rintro ⟨rfl, rfl⟩; rfl
  rw [eqpair]
  simp only [Fin.val_inj]
  change (i < i' ∨ i = i' ∧ j < j') ∨ (i = i' ∧ j = j') ∧ k < k' ↔ _
  tauto

/-- Equality of radix codes determines every position, including all boundary
cases admitted by `Fin n`. -/
theorem radixTripleCode_injective {n : ℕ} (i j k i' j' k' : Fin n) :
    radixTripleCode n i j k = radixTripleCode n i' j' k' ↔
      i = i' ∧ j = j' ∧ k = k' := by
  constructor
  · intro h
    have h₁ := (radixTripleCode_lt_iff i j k i' j' k').not.mp (by omega)
    have h₂ := (radixTripleCode_lt_iff i' j' k' i j k).not.mp (by omega)
    have hi : i = i' := le_antisymm (not_lt.mp (fun hh => h₂ (Or.inl hh)))
      (not_lt.mp (fun hh => h₁ (Or.inl hh)))
    subst i'
    simp only [lt_self_iff_false, true_and, false_or, not_or] at h₁ h₂
    have hj : j = j' := le_antisymm (not_lt.mp h₂.1) (not_lt.mp h₁.1)
    subst j'
    simp only [true_and] at h₁ h₂
    exact ⟨rfl, rfl, le_antisymm (not_lt.mp h₂.2) (not_lt.mp h₁.2)⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Pairwise order preservation transfers comparison of finite attained maxima.
The nonempty finite candidate type may include a public bottom sentinel. -/
theorem sup_le_of_pairwise_order {X J L K : Type*} [Fintype J] [Nonempty J]
    [LinearOrder L] [OrderBot L] [LinearOrder K] [OrderBot K]
    (f : X → J → L) (g : X → J → K)
    (horder : ∀ x y i j, f x i ≤ f y j → g x i ≤ g y j)
    {x y : X} (h : Finset.univ.sup (f x) ≤ Finset.univ.sup (f y)) :
    Finset.univ.sup (g x) ≤ Finset.univ.sup (g y) := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (f y)
  apply Finset.sup_le
  intro i hi
  apply le_trans (horder x y i j ?_) (Finset.le_sup hj)
  rw [← he]
  exact le_trans (Finset.le_sup hi) h

/-- If all candidate comparisons agree, equality of the finite maximum values
has exactly the same kernel in both representations. This is purely algebraic;
it assumes neither an optimizer nor an oracle algorithm. -/
theorem sup_eq_iff_of_pairwise_order {X J L K : Type*} [Fintype J] [Nonempty J]
    [LinearOrder L] [OrderBot L] [LinearOrder K] [OrderBot K]
    (f : X → J → L) (g : X → J → K)
    (horder : ∀ x y i j, f x i ≤ f y j ↔ g x i ≤ g y j) (x y : X) :
    Finset.univ.sup (f x) = Finset.univ.sup (f y) ↔
      Finset.univ.sup (g x) = Finset.univ.sup (g y) := by
  constructor
  · intro h
    exact le_antisymm
      (sup_le_of_pairwise_order f g (fun x y i j => (horder x y i j).mp) h.le)
      (sup_le_of_pairwise_order f g (fun x y i j => (horder x y i j).mp) h.ge)
  · intro h
    exact le_antisymm
      (sup_le_of_pairwise_order g f (fun x y i j => (horder x y i j).mpr) h.le)
      (sup_le_of_pairwise_order g f (fun x y i j => (horder x y i j).mpr) h.ge)

end MonoidProduct.Tropical.FiniteTiePerturbation
