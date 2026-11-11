import MonoidProduct.Tropical.LinProd
set_option linter.style.header false

/-!
# Capping the full top entry of a unitriangular tropical product

This formalizes the algebra in the "Hull and gap payloads" paragraph of
`constant.tex`. At a finite real threshold `τ`, keep every entry except that
`(0, last)` is replaced by bottom when it is at most `τ`. The dimension is
`k + 2`, so these are distinct extreme states, not arbitrary internal endpoints.

Capping commutes with multiplication followed by capping. Consequently capped
multiplication is associative on unitriangular matrices, and capping after each
step of a finite word preserves every proper entry and the exact top value
whenever it exceeds `τ`. No query algorithm or query bound is assumed here.
-/

namespace MonoidProduct.Tropical.CappedProduct

variable {k : ℕ}

/-- Discard a tropical value exactly when it is at most the finite threshold. -/
noncomputable def capValue (τ : ℝ) (x : Trop) : Trop :=
  if x ≤ (τ : Trop) then ⊥ else x

/-- Bottom is always discarded, for every finite threshold. -/
@[simp] theorem capValue_bot (τ : ℝ) : capValue τ ⊥ = ⊥ := by
  simp [capValue]

/-- A value above the threshold is retained exactly. -/
theorem capValue_of_gt {τ : ℝ} {x : Trop} (hx : (τ : Trop) < x) :
    capValue τ x = x := by simp [capValue, not_le.mpr hx]

/-- A value at or below the threshold is discarded. -/
theorem capValue_of_le {τ : ℝ} {x : Trop} (hx : x ≤ (τ : Trop)) :
    capValue τ x = ⊥ := by simp [capValue, hx]

/-- Applying the same scalar cap a second time changes nothing. -/
@[simp] theorem capValue_idempotent (τ : ℝ) (x : Trop) :
    capValue τ (capValue τ x) = capValue τ x := by
  by_cases hx : x ≤ (τ : Trop) <;> simp [capValue, hx]

/-- The cap preserves the strict threshold test, including missing values. -/
@[simp] theorem capValue_gt_iff (τ : ℝ) (x : Trop) :
    (τ : Trop) < capValue τ x ↔ (τ : Trop) < x := by
  by_cases hx : x ≤ (τ : Trop)
  · simp [capValue, hx, not_lt.mpr hx]
  · simp [capValue, hx]

/-- A capped scalar is nonbottom exactly when the original exceeds the cap. -/
theorem capValue_ne_bot_iff (τ : ℝ) (x : Trop) :
    capValue τ x ≠ ⊥ ↔ (τ : Trop) < x := by
  by_cases hx : x ≤ (τ : Trop)
  · simp [capValue, hx, not_lt.mpr hx]
  · have hne : x ≠ ⊥ := by intro h; subst x; exact hx bot_le
    simp [capValue, hx, hne, not_le.mp hx]

/-- Capping preserves binary maxima. -/
theorem capValue_sup (τ : ℝ) (x y : Trop) :
    capValue τ (x ⊔ y) = capValue τ x ⊔ capValue τ y := by
  by_cases hx : x ≤ (τ : Trop) <;> by_cases hy : y ≤ (τ : Trop)
  · simp [capValue, hx, hy, sup_le hx hy]
  · have hxy : x ≤ y := hx.trans (not_le.mp hy).le
    simp [capValue, hx, hy, sup_eq_right.mpr hxy]
  · have hyx : y ≤ x := hy.trans (not_le.mp hx).le
    simp [capValue, hx, hy, sup_eq_left.mpr hyx]
  · simp [capValue, hx, hy, sup_le_iff]

/-- Capping can be moved through any finite maximum. -/
theorem capValue_finset_sup {α : Type*} (τ : ℝ) (S : Finset α) (f : α → Trop) :
    capValue τ (S.sup f) = S.sup fun a => capValue τ (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [Finset.sup_insert, capValue_sup, ih]

/-- Cap only the full top entry, from the first state to the last state.
Every other entry, including every proper strict entry, is retained exactly. -/
noncomputable def cap (τ : ℝ) (M : TMat (k + 2)) : TMat (k + 2) := fun i j =>
  if i = 0 ∧ j = Fin.last (k + 1) then capValue τ (M i j) else M i j

/-- Evaluation of the capped full top entry. -/
@[simp] theorem cap_top (τ : ℝ) (M : TMat (k + 2)) :
    cap τ M 0 (Fin.last (k + 1)) = capValue τ (M 0 (Fin.last (k + 1))) := by
  simp [cap]

/-- Every entry other than the full top entry is unchanged. -/
theorem cap_proper (τ : ℝ) (M : TMat (k + 2)) (i j : Fin (k + 2))
    (h : ¬ (i = 0 ∧ j = Fin.last (k + 1))) : cap τ M i j = M i j := by
  simp [cap, h]

private theorem zero_ne_last : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- Diagonal entries are not capped, even for negative thresholds. -/
@[simp] theorem cap_diag (τ : ℝ) (M : TMat (k + 2)) (i : Fin (k + 2)) :
    cap τ M i i = M i i := by
  apply cap_proper
  rintro ⟨rfl, h⟩
  exact zero_ne_last h

/-- Capping twice gives the same representative. -/
@[simp] theorem cap_idempotent (τ : ℝ) (M : TMat (k + 2)) :
    cap τ (cap τ M) = cap τ M := by
  funext i j
  by_cases h : i = 0 ∧ j = Fin.last (k + 1) <;> simp [cap, h]

/-- Capping preserves unitriangularity without restrictions on upper entries. -/
theorem isUtri_cap (τ : ℝ) {M : TMat (k + 2)} (hM : IsUtri M) :
    IsUtri (cap τ M) where
  diag i := by rw [cap_diag, hM.diag]
  below i j hji := by
    rw [cap_proper τ M i j, hM.below i j hji]
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge (Fin.zero_le _)) hji

/-- The identity matrix is already capped, for every finite threshold. -/
@[simp] theorem cap_tone (τ : ℝ) : cap τ (tone (k + 2)) = tone (k + 2) := by
  funext i j
  by_cases h : i = 0 ∧ j = Fin.last (k + 1)
  · rcases h with ⟨rfl, rfl⟩
    simp [tone]
  · exact cap_proper τ _ i j h

/-- The strict full-top threshold test is unchanged by capping. -/
@[simp] theorem cap_top_gt_iff (τ : ℝ) (M : TMat (k + 2)) :
    (τ : Trop) < cap τ M 0 (Fin.last (k + 1)) ↔
      (τ : Trop) < M 0 (Fin.last (k + 1)) := by simp

/-- If the full top exceeds the threshold, its exact original value is kept. -/
theorem cap_top_of_gt {τ : ℝ} {M : TMat (k + 2)}
    (h : (τ : Trop) < M 0 (Fin.last (k + 1))) :
    cap τ M 0 (Fin.last (k + 1)) = M 0 (Fin.last (k + 1)) := by
  rw [cap_top, capValue_of_gt h]

/-- A full top at or below the threshold is replaced by bottom. -/
theorem cap_top_of_le {τ : ℝ} {M : TMat (k + 2)}
    (h : M 0 (Fin.last (k + 1)) ≤ (τ : Trop)) :
    cap τ M 0 (Fin.last (k + 1)) = ⊥ := by
  rw [cap_top, capValue_of_le h]

/-- A retained full top is nonbottom exactly when the original exceeds `τ`. -/
theorem cap_top_ne_bot_iff (τ : ℝ) (M : TMat (k + 2)) :
    cap τ M 0 (Fin.last (k + 1)) ≠ ⊥ ↔
      (τ : Trop) < M 0 (Fin.last (k + 1)) := by
  rw [cap_top, capValue_ne_bot_iff]

/-- Capping both factors does not change any proper entry of their product.
The extreme endpoints are essential: a completed full-top path cannot extend
to a proper entry through an additional strict transition. -/
theorem tmul_cap_proper (τ : ℝ) {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) (i j : Fin (k + 2))
    (hij : ¬ (i = 0 ∧ j = Fin.last (k + 1))) :
    tmul (cap τ M) (cap τ N) i j = tmul M N i j := by
  apply Finset.sup_congr rfl
  intro v _
  by_cases hiv : i = 0 ∧ v = Fin.last (k + 1)
  · rcases hiv with ⟨rfl, rfl⟩
    have hj : j ≠ Fin.last (k + 1) := fun h => hij ⟨rfl, h⟩
    have hjlt : j < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last j) hj
    rw [(isUtri_cap τ hN).below _ _ hjlt, hN.below _ _ hjlt]
    simp
  by_cases hvj : v = 0 ∧ j = Fin.last (k + 1)
  · rcases hvj with ⟨rfl, rfl⟩
    have hi : i ≠ 0 := fun h => hij ⟨h, rfl⟩
    have hilt : 0 < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
    rw [(isUtri_cap τ hM).below _ _ hilt, hM.below _ _ hilt]
    simp
  rw [cap_proper τ M i v hiv, cap_proper τ N v j hvj]

/-- Capping both factors preserves the capped full top. A top entry inherited
from a factor is only added to a zero diagonal entry; all genuine split terms
use proper entries and are kept exactly. -/
theorem capValue_tmul_top (τ : ℝ) {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) :
    capValue τ (tmul (cap τ M) (cap τ N) 0 (Fin.last (k + 1))) =
      capValue τ (tmul M N 0 (Fin.last (k + 1))) := by
  simp only [tmul, capValue_finset_sup]
  apply Finset.sup_congr rfl
  intro v _
  by_cases hv0 : v = 0
  · subst v
    rw [cap_diag, hM.diag, zero_add, zero_add, cap_top, capValue_idempotent]
  by_cases hvl : v = Fin.last (k + 1)
  · subst v
    rw [cap_diag, hN.diag, add_zero, add_zero, cap_top, capValue_idempotent]
  rw [cap_proper τ M 0 v (by simpa using hvl),
    cap_proper τ N v (Fin.last (k + 1)) (by simpa using hv0)]

/-- **Compatibility of capped representatives with multiplication.**
Capping the full product is exactly the same as multiplying capped factors and
then capping. This holds for arbitrary unitriangular matrices. -/
theorem cap_tmul (τ : ℝ) {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) :
    cap τ (tmul M N) = cap τ (tmul (cap τ M) (cap τ N)) := by
  funext i j
  by_cases hij : i = 0 ∧ j = Fin.last (k + 1)
  · rcases hij with ⟨rfl, rfl⟩
    simpa only [cap_top] using (capValue_tmul_top τ hM hN).symm
  · rw [cap_proper τ _ i j hij, cap_proper τ _ i j hij,
      tmul_cap_proper τ hM hN i j hij]

/-- Capping just the left factor also preserves the capped product. -/
@[simp] theorem cap_tmul_cap_left (τ : ℝ) {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) :
    cap τ (tmul (cap τ M) N) = cap τ (tmul M N) := by
  calc
    _ = cap τ (tmul (cap τ (cap τ M)) (cap τ N)) :=
      cap_tmul τ (isUtri_cap τ hM) hN
    _ = cap τ (tmul (cap τ M) (cap τ N)) := by rw [cap_idempotent]
    _ = _ := (cap_tmul τ hM hN).symm

/-- Capping just the right factor also preserves the capped product. -/
@[simp] theorem cap_tmul_cap_right (τ : ℝ) {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) :
    cap τ (tmul M (cap τ N)) = cap τ (tmul M N) := by
  calc
    _ = cap τ (tmul (cap τ M) (cap τ (cap τ N))) :=
      cap_tmul τ hM (isUtri_cap τ hN)
    _ = cap τ (tmul (cap τ M) (cap τ N)) := by rw [cap_idempotent]
    _ = _ := (cap_tmul τ hM hN).symm

/-- Multiply tropical representatives, then cap the full top entry. -/
noncomputable def mul (τ : ℝ) (M N : TMat (k + 2)) : TMat (k + 2) :=
  cap τ (tmul M N)

/-- Capped multiplication preserves unitriangularity. -/
theorem isUtri_mul (τ : ℝ) {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) : IsUtri (mul τ M N) :=
  isUtri_cap τ (hM.tmul hN)

/-- **Associativity of capped multiplication** on unitriangular matrices. -/
theorem mul_assoc (τ : ℝ) {M N P : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N) (hP : IsUtri P) :
    mul τ (mul τ M N) P = mul τ M (mul τ N P) := by
  simp only [mul, cap_tmul_cap_left τ (hM.tmul hN) hP,
    cap_tmul_cap_right τ hM (hN.tmul hP), tmul_assoc]

/-- The identity is a left unit on already capped representatives. -/
@[simp] theorem tone_mul (τ : ℝ) (M : TMat (k + 2)) :
    mul τ (tone (k + 2)) M = cap τ M := by simp [mul]

/-- The identity is a right unit on already capped representatives. -/
@[simp] theorem mul_tone (τ : ℝ) (M : TMat (k + 2)) :
    mul τ M (tone (k + 2)) = cap τ M := by simp [mul]

variable {σ : Type}

/-- Evaluate a finite word while capping each input and every partial product. -/
noncomputable def cappedLinProd (τ : ℝ) (letter : σ → TMat (k + 2)) :
    (n : ℕ) → (Fin n → σ) → TMat (k + 2)
  | 0, _ => tone (k + 2)
  | n + 1, x => mul τ (cappedLinProd τ letter n fun i => x i.castSucc)
      (cap τ (letter (x (Fin.last n))))

private theorem linProd_isUtri {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) : ∀ n x, IsUtri (linProd letter n x)
  | 0, _ => isUtri_tone
  | n + 1, x => (linProd_isUtri hL n _).tmul (hL (x (Fin.last n)))

/-- **Finite-word correctness:** capping after every multiplication computes
exactly the capped ordinary product, including the empty word. -/
theorem cappedLinProd_eq_cap {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) : ∀ n x,
    cappedLinProd τ letter n x = cap τ (linProd letter n x)
  | 0, x => by simp [cappedLinProd]
  | n + 1, x => by
      change cap τ (tmul (cappedLinProd τ letter n fun i => x i.castSucc)
        (cap τ (letter (x (Fin.last n))))) =
          cap τ (tmul (linProd letter n fun i => x i.castSucc) (letter (x (Fin.last n))))
      rw [cappedLinProd_eq_cap hL τ n]
      exact (cap_tmul τ (linProd_isUtri hL n _) (hL _)).symm

/-- Repeatedly capped products remain unitriangular. -/
theorem isUtri_cappedLinProd {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (n : ℕ) (x : Fin n → σ) :
    IsUtri (cappedLinProd τ letter n x) := by
  rw [cappedLinProd_eq_cap hL]
  exact isUtri_cap τ (linProd_isUtri hL n x)

/-- Every proper entry of a repeatedly capped word is exactly correct. -/
theorem cappedLinProd_proper {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (n : ℕ) (x : Fin n → σ)
    (i j : Fin (k + 2)) (hij : ¬ (i = 0 ∧ j = Fin.last (k + 1))) :
    cappedLinProd τ letter n x i j = linProd letter n x i j := by
  rw [cappedLinProd_eq_cap hL, cap_proper τ _ i j hij]

/-- Repeated capping preserves the full-top strict threshold decision. -/
theorem cappedLinProd_top_gt_iff {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (n : ℕ) (x : Fin n → σ) :
    (τ : Trop) < cappedLinProd τ letter n x 0 (Fin.last (k + 1)) ↔
      (τ : Trop) < linProd letter n x 0 (Fin.last (k + 1)) := by
  rw [cappedLinProd_eq_cap hL, cap_top_gt_iff]

/-- A nonbottom capped full top certifies a strict original threshold crossing. -/
theorem cappedLinProd_top_ne_bot_iff {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (n : ℕ) (x : Fin n → σ) :
    cappedLinProd τ letter n x 0 (Fin.last (k + 1)) ≠ ⊥ ↔
      (τ : Trop) < linProd letter n x 0 (Fin.last (k + 1)) := by
  rw [cappedLinProd_eq_cap hL, cap_top_ne_bot_iff]

/-- A repeatedly capped word retains the exact full-top value whenever it
exceeds the finite threshold. -/
theorem cappedLinProd_top_of_gt {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (n : ℕ) (x : Fin n → σ)
    (h : (τ : Trop) < linProd letter n x 0 (Fin.last (k + 1))) :
    cappedLinProd τ letter n x 0 (Fin.last (k + 1)) =
      linProd letter n x 0 (Fin.last (k + 1)) := by
  rw [cappedLinProd_eq_cap hL, cap_top_of_gt h]

end MonoidProduct.Tropical.CappedProduct
