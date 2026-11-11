import MonoidProduct.Tropical.ContextualDeletion
import MonoidProduct.Tropical.Lower
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Actual products and ordered block crosses

The all-pairs step in `constant.tex`, Lemma `lem:ut-neighbors`.
Interior domination allows simultaneous boundary deletion whenever no block's
full entry exceeds the threshold. The resulting matrix product has only
ordered two-block contributions. All statements concern `linProd`, not an
assumed path formula or query oracle, and allow missing entries.
-/

namespace MonoidProduct.Tropical.Deletion

variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem entry_le_mul_right {M N : TMat k} (hN : IsUtri N) (p q : Fin k) :
    M p q ≤ tmul M N p q := by
  calc
    _ = M p q + N q q := by rw [hN.diag, add_zero]
    _ ≤ _ := Finset.le_sup (f := fun t => M p t + N t q) (Finset.mem_univ q)

private theorem entry_le_mul_left {M N : TMat k} (hM : IsUtri M) (p q : Fin k) :
    N p q ≤ tmul M N p q := by
  calc
    _ = M p p + N p q := by rw [hM.diag, zero_add]
    _ ≤ _ := Finset.le_sup (f := fun t => M p t + N t q) (Finset.mem_univ p)

/-- A single block entry is a lower bound for the same entry of the ordered
unitriangular product: all other blocks can use their zero diagonal. -/
theorem block_entry_le_linProd {letter : σ → TMat k}
    (hL : ∀ a, IsUtri (letter a)) {n : ℕ} (x : Fin n → σ)
    (a : Fin n) (p q : Fin k) : letter (x a) p q ≤ linProd letter n x p q := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
      refine Fin.lastCases ?_ (fun a => ?_) a
      · exact entry_le_mul_left (isUtri_linProd hL n _) p q
      · exact (ih (fun i => x i.castSucc) a).trans
          (entry_le_mul_right (hL (x (Fin.last n))) p q)

/-- Two transitions from strictly ordered blocks are a genuine lower bound
for the matrix product, including bottom-valued transitions. -/
theorem block_cross_le_linProd {letter : σ → TMat k}
    (hL : ∀ a, IsUtri (letter a)) {n : ℕ} (x : Fin n → σ)
    {a b : Fin n} (hab : a < b) (p t q : Fin k) :
    letter (x a) p t + letter (x b) t q ≤ linProd letter n x p q := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
      refine Fin.lastCases ?_ (fun b => ?_) b hab
      · intro hab
        have ha : (a : ℕ) < n := by simpa only [Fin.lt_def, Fin.val_last] using hab
        let a' : Fin n := ⟨a, ha⟩
        have heq : a'.castSucc = a := Fin.ext rfl
        calc
          _ = letter (x a'.castSucc) p t + letter (x (Fin.last n)) t q := by rw [heq]
          _ ≤ linProd letter n (fun i => x i.castSucc) p t +
              letter (x (Fin.last n)) t q := add_le_add
            (block_entry_le_linProd hL (fun i => x i.castSucc) a' p t) le_rfl
          _ ≤ _ := Finset.le_sup (f := fun v =>
            linProd letter n (fun i => x i.castSucc) p v +
              letter (x (Fin.last n)) v q) (Finset.mem_univ t)
      · intro hab
        have ha : (a : ℕ) < n := lt_trans (show (a : ℕ) < b.val from hab) b.isLt
        let a' : Fin n := ⟨a, ha⟩
        have heq : a'.castSucc = a := Fin.ext rfl
        rw [← heq]
        exact (ih (fun i => x i.castSucc) (a := a') (b := b) hab).trans
          (entry_le_mul_right (hL (x (Fin.last n))) p q)

/-- Delete every block in an ordered product simultaneously, preserving its
threshold test even in an arbitrary unitriangular right context. -/
theorem boundaryDelete_linProd_context_le_iff {letter : σ → TMat k}
    (hL : ∀ a, IsUtri (letter a)) (p q : Fin k) (τ : ℝ)
    (htop : ∀ a, letter a p q ≤ (τ : Trop))
    (hdom : ∀ a i j, p < i → i < j → j < q →
      letter a i j + (τ : Trop) ≤ letter a p j + letter a i q)
    {n : ℕ} (x : Fin n → σ) {N : TMat k} (hN : IsUtri N) :
    tmul (linProd (fun a => boundaryDelete p q (letter a)) n x) N p q ≤ (τ : Trop) ↔
      tmul (linProd letter n x) N p q ≤ (τ : Trop) := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
      rw [linProd_succ, linProd_succ, tmul_assoc]
      exact (ih (fun i => x i.castSucc)
        ((isUtri_boundaryDelete p q (hL (x (Fin.last n)))).tmul hN)).trans (by
          rw [← tmul_assoc]
          exact boundaryDelete_context_le_iff (isUtri_linProd hL n _)
            (hL (x (Fin.last n))) hN p q τ (htop _) (hdom _))

private theorem boundaryDelete_mul_row {P M : TMat k} (hP : IsUtri P)
    (hM : IsUtri M) {p t q : Fin k} (hpt : p < t) (htq : t < q) :
    tmul P (boundaryDelete p q M) p t = P p t ⊔ M p t := by
  have htp : t ≠ p := ne_of_gt hpt
  have htq' : t ≠ q := ne_of_lt htq
  refine le_antisymm (Finset.sup_le fun v _ => ?_) (sup_le ?_ ?_)
  · by_cases hvp : v = p
    · subst v
      simp only [hP.diag, boundaryDelete_row p q M t htq', zero_add]
      exact le_sup_right
    by_cases hvt : v = t
    · subst v
      simp only [boundaryDelete_diag, hM.diag, add_zero]
      exact le_sup_left
    rw [boundaryDelete_interior p q M v t hvt hvp htq', WithBot.add_bot]
    exact bot_le
  · exact (entry_le_mul_right (isUtri_boundaryDelete p q hM) p t)
  · calc
      _ = P p p + boundaryDelete p q M p t := by
        rw [hP.diag, boundaryDelete_row p q M t htq', zero_add]
      _ ≤ _ := Finset.le_sup (f := fun v => P p v + boundaryDelete p q M v t)
        (Finset.mem_univ p)

private theorem boundaryDelete_linProd_row_add_le {letter : σ → TMat k}
    (hL : ∀ a, IsUtri (letter a)) {p t q : Fin k}
    (hpt : p < t) (htq : t < q) {n : ℕ} (x : Fin n → σ) (c z : Trop)
    (hbound : ∀ a, letter (x a) p t + c ≤ z) :
    linProd (fun a => boundaryDelete p q (letter a)) n x p t + c ≤ z := by
  induction n with
  | zero => simp [tone, ne_of_lt hpt]
  | succ n ih =>
      rw [linProd_succ, boundaryDelete_mul_row
        (isUtri_linProd (fun a => isUtri_boundaryDelete p q (hL a)) n _)
        (hL (x (Fin.last n))) hpt htq]
      rcases le_total
        (linProd (fun a => boundaryDelete p q (letter a)) n
          (fun i => x i.castSucc) p t) (letter (x (Fin.last n)) p t) with h | h
      · rw [sup_eq_right.mpr h]
        exact hbound (Fin.last n)
      · rw [sup_eq_left.mpr h]
        exact ih (fun i => x i.castSucc) (fun a => hbound a.castSucc)

/-- After boundary deletion, bounding every ordered pair of block transitions
bounds the actual product. This is the algebraic two-strict-transition fact. -/
theorem boundaryDelete_linProd_le_of_cross_le {letter : σ → TMat k}
    (hL : ∀ a, IsUtri (letter a)) {p q : Fin k} (hpq : p < q)
    {n : ℕ} (x : Fin n → σ) (z : Trop)
    (hcross : ∀ a b : Fin n, a < b → ∀ t, p < t → t < q →
      letter (x a) p t + letter (x b) t q ≤ z) :
    linProd (fun a => boundaryDelete p q (letter a)) n x p q ≤ z := by
  induction n with
  | zero => simp [tone, ne_of_lt hpq]
  | succ n ih =>
      rw [linProd_succ]
      apply Finset.sup_le
      intro t _
      by_cases hpt : p ≤ t
      case neg =>
        rw [(isUtri_linProd (fun a => isUtri_boundaryDelete p q (hL a)) n _).below
          p t (not_le.mp hpt), WithBot.bot_add]
        exact bot_le
      by_cases htq : t ≤ q
      case neg =>
        rw [(isUtri_boundaryDelete p q (hL (x (Fin.last n)))).below
          t q (not_le.mp htq), WithBot.add_bot]
        exact bot_le
      by_cases htp : t = p
      · subst t
        rw [boundaryDelete_top p q _ (ne_of_lt hpq), WithBot.add_bot]
        exact bot_le
      by_cases htq' : t = q
      · subst t
        rw [boundaryDelete_diag, (hL (x (Fin.last n))).diag, add_zero]
        exact ih (fun i => x i.castSucc) (fun a b hab t hpt htq =>
          hcross a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) t hpt htq)
      rw [boundaryDelete_col p q _ t htp]
      exact boundaryDelete_linProd_row_add_le hL
        (lt_of_le_of_ne hpt (Ne.symm htp)) (lt_of_le_of_ne htq htq')
        (fun i => x i.castSucc) _ z (fun a =>
          hcross a.castSucc (Fin.last n) (Fin.castSucc_lt_last a) t
            (lt_of_le_of_ne hpt (Ne.symm htp)) (lt_of_le_of_ne htq htq'))

/-- **All-pairs threshold identity**, in non-strict form. For unitriangular
blocks satisfying interior domination, the product is below threshold exactly
when each block top entry and every ordered two-block cross is below it. -/
theorem linProd_le_iff_block_cross_le {s : ℕ} (M : Fin s → TMat k)
    (hM : ∀ a, IsUtri (M a)) {p q : Fin k} (hpq : p < q) (τ : ℝ)
    (hdom : ∀ a i j, p < i → i < j → j < q →
      M a i j + (τ : Trop) ≤ M a p j + M a i q) :
    linProd M s id p q ≤ (τ : Trop) ↔
      (∀ a, M a p q ≤ (τ : Trop)) ∧
      (∀ a b, a < b → ∀ t, p < t → t < q →
        M a p t + M b t q ≤ (τ : Trop)) := by
  constructor
  · intro h
    exact ⟨fun a => (block_entry_le_linProd hM id a p q).trans h,
      fun a b hab t _ _ => (block_cross_le_linProd hM id hab p t q).trans h⟩
  · rintro ⟨htop, hcross⟩
    have hdel := boundaryDelete_linProd_le_of_cross_le hM hpq id (τ : Trop) hcross
    have heq := boundaryDelete_linProd_context_le_iff hM p q τ htop hdom id isUtri_tone
    simpa only [tmul_tone] using heq.mp (by simpa only [tmul_tone] using hdel)

/-- **All-pairs threshold identity** underlying `lem:ut-neighbors`: positivity
of the actual block product is equivalent to a positive block top entry or a
positive ordered two-block cross. Endpoints are arbitrary distinct ordered
states, and no finiteness assumption is imposed on any matrix entry. -/
theorem linProd_gt_iff_block_cross_gt {s : ℕ} (M : Fin s → TMat k)
    (hM : ∀ a, IsUtri (M a)) {p q : Fin k} (hpq : p < q) (τ : ℝ)
    (hdom : ∀ a i j, p < i → i < j → j < q →
      M a i j + (τ : Trop) ≤ M a p j + M a i q) :
    (τ : Trop) < linProd M s id p q ↔
      (∃ a, (τ : Trop) < M a p q) ∨
      (∃ a b t, a < b ∧ p < t ∧ t < q ∧ (τ : Trop) < M a p t + M b t q) := by
  have h := not_congr (linProd_le_iff_block_cross_le M hM hpq τ hdom)
  classical
  simpa only [not_le, not_and_or, not_forall, not_imp, exists_prop, exists_and_left,
    exists_and_right] using h

end MonoidProduct.Tropical.Deletion
