import MonoidProduct.Tropical.PureTransitionCodes
import MonoidProduct.Tropical.Lower

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.PureTransitionCodes

/-- No transitions have weight zero, even on an empty word. -/
theorem value_zero {n : ℕ} (A : Fin 0 → Fin n → Trop) : value A = 0 := by
  classical
  simp [value, weight, StrictMono]

/-- A positive number of transitions cannot fit in an empty word. -/
theorem value_empty {k : ℕ} (A : Fin (k + 1) → Fin 0 → Trop) : value A = ⊥ := by
  classical
  apply le_bot_iff.mp
  apply value_le
  intro p _
  exact Fin.elim0 (p 0)

private lemma sup_add {α : Type*} (S : Finset α) (f : α → Trop) (b : Trop) :
    S.sup f + b = S.sup fun a => f a + b := by
  classical
  refine Finset.induction_on S (by simp) fun a S _ ih => ?_
  rw [Finset.sup_insert, Finset.sup_insert, ← ih]
  rcases le_total (f a) (S.sup f) with h | h
  · rw [sup_eq_right.2 h, sup_eq_right.2 (add_le_add h le_rfl)]
  · rw [sup_eq_left.2 h, sup_eq_left.2 (add_le_add h le_rfl)]

/-- The last input position is unused or supplies the final transition. -/
theorem value_succ {k n : ℕ} (A : Fin (k + 1) → Fin (n + 1) → Trop) :
    value A = value (fun r i => A r i.castSucc) ⊔
      (value (fun r : Fin k => fun i : Fin n => A r.castSucc i.castSucc) +
        A (Fin.last k) (Fin.last n)) := by
  classical
  apply le_antisymm
  · apply value_le
    intro p hp
    by_cases hlast : p (Fin.last k) = Fin.last n
    · let q : Positions k n := fun r =>
        ⟨(p r.castSucc).val, by
          have := hp (Fin.castSucc_lt_last r)
          rw [hlast] at this
          exact this⟩
      have hq : StrictMono q := fun a b hab => hp hab
      rw [weight, Fin.sum_univ_castSucc]
      apply le_sup_of_le_right
      exact add_le_add (weight_le_value (fun r i => A r.castSucc i.castSucc) q hq)
        (by simp [hlast])
    · have hn : (p (Fin.last k)).val < n := by
        have := (p (Fin.last k)).isLt
        have : (p (Fin.last k)).val ≠ n := fun h => hlast (Fin.ext h)
        omega
      let q : Positions (k + 1) n := fun r =>
        ⟨(p r).val, lt_of_le_of_lt (hp.monotone (Fin.le_last r)) hn⟩
      exact le_sup_of_le_left (weight_le_value (fun r i => A r i.castSucc) q (fun _ _ h => hp h))
  · apply sup_le
    · apply value_le
      intro p hp
      exact weight_le_value A (fun r => (p r).castSucc) (fun _ _ h => hp h)
    · unfold value
      rw [sup_add]
      apply Finset.sup_le
      intro p _
      split_ifs with hp
      · let q : Positions (k + 1) (n + 1) := Fin.lastCases (Fin.last n)
          (fun r => (p r).castSucc)
        have hq : StrictMono q := by
          intro a b
          refine Fin.lastCases ?_ (fun b => ?_) b
          · refine Fin.lastCases ?_ (fun a => ?_) a
            · intro h; exact False.elim (lt_irrefl _ h)
            · intro _; simp [q]
          · refine Fin.lastCases ?_ (fun a => ?_) a
            · intro h; exact False.elim (not_lt_of_ge (Fin.le_last _) h)
            · intro h; simpa [q] using hp h
        have he : weight A q = weight (fun r i => A r.castSucc i.castSucc) p +
            A (Fin.last k) (Fin.last n) := by
          simp [weight, Fin.sum_univ_castSucc, q]
        rw [← he]
        exact weight_le_value A q hq
      · simp

end MonoidProduct.PureTransitionCodes

namespace MonoidProduct

/-- Multiplication by a pure letter reaches a state either by staying or by
advancing from its immediate predecessor. -/
theorem tmul_pure_right_successor {d : ℕ} {M N : TMat d} (hN : IsPure N)
    (s a b : Fin d) (hab : a.val + 1 = b.val) :
    tmul M N s b = M s b ⊔ (M s a + N a b) := by
  unfold tmul
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    by_cases hvb : v = b
    · subst v
      simp [hN.diag]
    by_cases hva : v = a
    · subst v
      exact le_sup_right
    have hn : N v b = ⊥ := by
      by_cases h : b < v
      · exact hN.below v b h
      · apply hN.skip
        have h1 : v.val ≠ b.val := fun h => hvb (Fin.ext h)
        have h2 : v.val ≠ a.val := fun h => hva (Fin.ext h)
        change ¬ b.val < v.val at h
        omega
    simp [hn]
  · apply sup_le
    · simpa [hN.diag] using (Finset.le_sup
        (f := fun v => M s v + N v b) (Finset.mem_univ b))
    · exact Finset.le_sup (f := fun v => M s v + N v b) (Finset.mem_univ a)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Every leading product entry equals the strict ordered sum of the adjacent
fields. The endpoint may be any state, including the initial state. -/
theorem linProd_pure_prefix_eq {d : ℕ} {letter : σ → TMat (d + 1)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ)
    (m : ℕ) (hm : m ≤ d) :
    linProd letter n x 0 ⟨m, by omega⟩ =
      PureTransitionCodes.value (fun r : Fin m => fun i =>
        letter (x i) ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [tone, PureTransitionCodes.value_zero]
    | succ m => simp [tone, PureTransitionCodes.value_empty, Fin.ext_iff]
  | succ n ih =>
    cases m with
    | zero =>
      rw [PureTransitionCodes.value_zero]
      exact (isUtri_linProd (fun a => (hL a).toIsUtri) _ _).diag 0
    | succ m =>
      rw [linProd_succ,
        tmul_pure_right_successor (hL _) 0 ⟨m, by omega⟩ ⟨m + 1, by omega⟩ rfl,
        ih _ _ hm, ih _ _ (show m ≤ d by omega), PureTransitionCodes.value_succ]
      rfl

/-- The extreme entry of an arbitrary-width pure product is exactly the maximum
of the adjacent-field sums at strictly increasing original positions. -/
theorem linProd_pure_top_eq {k : ℕ} {letter : σ → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) :
    linProd letter n x 0 (Fin.last k) =
      PureTransitionCodes.value (fun r : Fin k => fun i =>
        letter (x i) r.castSucc r.succ) :=
  linProd_pure_prefix_eq hL n x k le_rfl

/-- A pure top product is missing exactly when each increasing tuple uses a
missing adjacent field. This includes empty words and width one. -/
theorem linProd_pure_top_eq_bot_iff {k : ℕ} {letter : σ → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) :
    linProd letter n x 0 (Fin.last k) = ⊥ ↔
      ∀ p : PureTransitionCodes.Positions k n, StrictMono p →
        ∃ r, letter (x (p r)) r.castSucc r.succ = ⊥ := by
  rw [linProd_pure_top_eq hL]
  exact PureTransitionCodes.value_eq_bot_iff _

/-- Every finite pure top product is attained by actual strictly increasing
original transition positions, with no assumed optimizer. -/
theorem exists_linProd_pure_top_attaining {k : ℕ} {letter : σ → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ)
    (hne : linProd letter n x 0 (Fin.last k) ≠ ⊥) :
    ∃ p : PureTransitionCodes.Positions k n, StrictMono p ∧
      linProd letter n x 0 (Fin.last k) =
        ∑ r, letter (x (p r)) r.castSucc r.succ := by
  rw [linProd_pure_top_eq hL] at hne ⊢
  exact PureTransitionCodes.exists_attaining _ hne

end MonoidProduct
