import MonoidProduct.Tropical.BlockCross
import MonoidProduct.Tropical.ProperProductInterface
import MonoidProduct.Tropical.DyadicLocalProduct
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! # Full-top optimization split

The "Optimization without a numerical search" paragraph of `constant.tex`.
Erasing just the extreme entry in each block separates paths contained in one
block from paths crossing blocks. No purity or finite-entry hypothesis is used.
-/
namespace MonoidProduct.Tropical.PureOptimizationSplit
variable {k : ℕ}

/-- Replace only the full top entry by bottom. -/
noncomputable def eraseTop (M : TMat (k + 2)) : TMat (k + 2) := fun i j =>
  if i = 0 ∧ j = Fin.last (k + 1) then ⊥ else M i j

/-- The erased top is bottom. -/
@[simp] theorem eraseTop_top (M : TMat (k + 2)) :
    eraseTop M 0 (Fin.last (k + 1)) = ⊥ := by simp [eraseTop]

/-- Proper entries are unchanged. -/
theorem eraseTop_proper (M : TMat (k + 2)) (i j : Fin (k + 2))
    (h : ¬ (i = 0 ∧ j = Fin.last (k + 1))) : eraseTop M i j = M i j := by
  simp [eraseTop, h]

/-- Erasure preserves unitriangularity. -/
theorem isUtri_eraseTop {M : TMat (k + 2)} (hM : IsUtri M) : IsUtri (eraseTop M) where
  diag i := by
    rw [eraseTop_proper, hM.diag]
    rintro ⟨rfl, h⟩
    have := congrArg Fin.val h
    simp at this
  below i j hji := by
    rw [eraseTop_proper, hM.below i j hji]
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge (Fin.zero_le _)) hji

private theorem proper_mul {A B C D : TMat (k + 2)}
    (hA : IsUtri A) (hB : IsUtri B) (hC : IsUtri C) (hD : IsUtri D)
    (hAC : ∀ i j, ¬ (i = 0 ∧ j = Fin.last (k + 1)) → A i j = C i j)
    (hBD : ∀ i j, ¬ (i = 0 ∧ j = Fin.last (k + 1)) → B i j = D i j)
    (i j : Fin (k + 2)) (hij : ¬ (i = 0 ∧ j = Fin.last (k + 1))) :
    tmul A B i j = tmul C D i j := by
  apply Finset.sup_congr rfl
  intro v _
  by_cases hiv : i = 0 ∧ v = Fin.last (k + 1)
  · rcases hiv with ⟨rfl, rfl⟩
    have hj : j < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last j)
      (fun h => hij ⟨rfl, h⟩)
    rw [hB.below _ _ hj, hD.below _ _ hj]
    simp
  by_cases hvj : v = 0 ∧ j = Fin.last (k + 1)
  · rcases hvj with ⟨rfl, rfl⟩
    have hi : 0 < i := lt_of_le_of_ne (Fin.zero_le i)
      (fun h => hij ⟨h.symm, rfl⟩)
    rw [hA.below _ _ hi, hC.below _ _ hi]
    simp
  rw [hAC i v hiv, hBD v j hvj]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Erasing full tops of all factors preserves every proper product entry. -/
theorem linProd_eraseTop_proper (M : σ → TMat (k + 2)) (hM : ∀ a, IsUtri (M a))
    (n : ℕ) (x : Fin n → σ) (i j : Fin (k + 2))
    (hij : ¬ (i = 0 ∧ j = Fin.last (k + 1))) :
    linProd (fun a => eraseTop (M a)) n x i j = linProd M n x i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    exact proper_mul (isUtri_linProd (fun a => isUtri_eraseTop (hM a)) n _)
      (isUtri_eraseTop (hM _)) (isUtri_linProd hM n _) (hM _)
      (fun i j h => ih (fun a => x a.castSucc) i j h)
      (eraseTop_proper _) i j hij

private theorem eraseTop_le (M : TMat (k + 2)) (i j) : eraseTop M i j ≤ M i j := by
  unfold eraseTop
  split <;> simp

private theorem product_mono (A B : σ → TMat (k + 2))
    (h : ∀ a i j, A a i j ≤ B a i j) (n : ℕ) (x : Fin n → σ) :
    ∀ i j, linProd A n x i j ≤ linProd B n x i j := by
  induction n with
  | zero => intros; exact le_rfl
  | succ n ih =>
    intro i j
    rw [linProd_succ, linProd_succ]
    apply Finset.sup_le
    intro v hv
    exact (add_le_add (ih (fun a => x a.castSucc) i v) (h _ v j)).trans
      (Finset.le_sup (f := fun v =>
        linProd B n (fun a => x a.castSucc) i v + B (x (Fin.last n)) v j) hv)

/-- If all original block tops and the erased product top are bounded, so is
 the original product top. This includes bottom-valued bounds and empty words. -/
theorem linProd_top_le (M : σ → TMat (k + 2)) (hM : ∀ a, IsUtri (M a))
    (n : ℕ) (x : Fin n → σ) (z : Trop)
    (hc : linProd (fun a => eraseTop (M a)) n x 0 (Fin.last (k + 1)) ≤ z)
    (ht : ∀ a, M (x a) 0 (Fin.last (k + 1)) ≤ z) :
    linProd M n x 0 (Fin.last (k + 1)) ≤ z := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [linProd_succ]
    apply Finset.sup_le
    intro v _
    by_cases hv0 : v = 0
    · subst v
      rw [(isUtri_linProd hM n _).diag, zero_add]
      exact ht (Fin.last n)
    by_cases hvl : v = Fin.last (k + 1)
    · subst v
      rw [(hM _).diag, add_zero]
      apply ih (fun a => x a.castSucc)
      · calc
          _ = linProd (fun a => eraseTop (M a)) n (fun a => x a.castSucc)
              0 (Fin.last (k + 1)) + eraseTop (M (x (Fin.last n)))
              (Fin.last (k + 1)) (Fin.last (k + 1)) := by
                rw [(isUtri_eraseTop (hM _)).diag, add_zero]
          _ ≤ _ := (Finset.le_sup (f := fun v =>
            linProd (fun a => eraseTop (M a)) n (fun a => x a.castSucc) 0 v +
            eraseTop (M (x (Fin.last n))) v (Fin.last (k + 1)))
            (Finset.mem_univ _)).trans hc
      · exact fun a => ht a.castSucc
    rw [← linProd_eraseTop_proper M hM n (fun a => x a.castSucc) 0 v (by simpa using hvl),
      ← eraseTop_proper (M (x (Fin.last n))) v (Fin.last (k + 1)) (by simpa using hv0)]
    exact (Finset.le_sup (f := fun v =>
      linProd (fun a => eraseTop (M a)) n (fun a => x a.castSucc) 0 v +
      eraseTop (M (x (Fin.last n))) v (Fin.last (k + 1))) (Finset.mem_univ v)).trans hc

/-- Exact optimization decomposition: the maximum of the crossing product and
 the best single block top is the full ordered product top. -/
theorem linProd_top_eq (M : σ → TMat (k + 2)) (hM : ∀ a, IsUtri (M a))
    (n : ℕ) (x : Fin n → σ) :
    linProd M n x 0 (Fin.last (k + 1)) =
      linProd (fun a => eraseTop (M a)) n x 0 (Fin.last (k + 1)) ⊔
        Finset.univ.sup (fun a => M (x a) 0 (Fin.last (k + 1))) := by
  apply le_antisymm
  · exact linProd_top_le M hM n x _ le_sup_left (fun a =>
      (Finset.le_sup (f := fun a => M (x a) 0 (Fin.last (k + 1)))
        (Finset.mem_univ a)).trans le_sup_right)
  · apply sup_le
    · exact product_mono _ M (fun a => eraseTop_le (M a)) n x _ _
    · exact Finset.sup_le fun a _ => Deletion.block_entry_le_linProd hM x a _ _

/-- The crossing erasure is the established proper-entry output interface. -/
theorem eraseTop_eq_properEntries (M : TMat (k + 2)) :
    eraseTop M = LocalQuery.properEntries M := rfl

/-- The two overlapping principal matrices determine the erased block. -/
theorem eraseTop_eq_of_principals {M N : TMat (k + 2)}
    (hM : IsUtri M) (hN : IsUtri N)
    (hl : leadingPrincipal M = leadingPrincipal N)
    (hr : trailingPrincipal M = trailingPrincipal N) : eraseTop M = eraseTop N :=
  LocalQuery.properEntries_eq_of_principals hM hN hl hr

/-- Identical proper block outputs give identical crossing products. -/
theorem crossing_eq_of_principals {n : ℕ} (M N : Fin n → TMat (k + 2))
    (hM : ∀ a, IsUtri (M a)) (hN : ∀ a, IsUtri (N a))
    (hl : ∀ a, leadingPrincipal (M a) = leadingPrincipal (N a))
    (hr : ∀ a, trailingPrincipal (M a) = trailingPrincipal (N a)) :
    linProd (fun a => eraseTop (M a)) n id =
      linProd (fun a => eraseTop (N a)) n id := by
  have h : (fun a => eraseTop (M a)) = (fun a => eraseTop (N a)) :=
    funext fun a => eraseTop_eq_of_principals (hM a) (hN a) (hl a) (hr a)
  rw [h]

/-- A public equal-length block; out-of-range block numbers denote identity. -/
noncomputable def equalBlock {N : ℕ} (M : σ → TMat (k + 2))
    (x : Fin N → σ) (m i : ℕ) : TMat (k + 2) :=
  if h : i * m + m ≤ N then linProd M m (intervalWord x (i * m) m h)
  else tone (k + 2)

/-- Every public block remains unitriangular, including identity sentinels. -/
theorem isUtri_equalBlock {N : ℕ} (M : σ → TMat (k + 2))
    (hM : ∀ a, IsUtri (M a)) (x : Fin N → σ) (m i : ℕ) :
    IsUtri (equalBlock M x m i) := by
  unfold equalBlock
  split
  · exact isUtri_linProd hM _ _
  · exact isUtri_tone

/-- Multiplying the first public equal blocks recovers their exact prefix. -/
theorem equalBlock_prefix {N : ℕ} (M : σ → TMat (k + 2))
    (x : Fin N → σ) (m r : ℕ) (h : r * m ≤ N) :
    linProd (equalBlock M x m) r (fun i => i.val) =
      linProd M (r * m) (intervalWord x 0 (r * m) (by omega)) := by
  induction r with
  | zero =>
    change tone (k + 2) = _
    rw [linProd_intervalWord_congr M x (h' := by omega) rfl (Nat.zero_mul m)]
    rfl
  | succ r ih =>
    have hr : r * m ≤ N := by nlinarith
    have hb : r * m + m ≤ N := by simpa [Nat.succ_mul] using h
    change tmul (linProd (equalBlock M x m) r (fun i => i.val))
      (equalBlock M x m r) = _
    rw [ih hr]
    unfold equalBlock
    rw [dite_eq_left hb]
    symm
    rw [linProd_intervalWord_congr M x (h' := by omega) rfl (Nat.succ_mul r m)]
    have he := linProd_intervalWord_append M x 0 (r * m) m (by omega)
    rw [linProd_intervalWord_congr M x (a := 0 + r * m) (b := r * m)
      (n := m) (h' := hb) (Nat.zero_add _) rfl] at he
    exact he

private theorem linProd_relabel {α β : Type} (M : β → TMat (k + 2))
    (f : α → β) (n : ℕ) (x : Fin n → α) :
    linProd (fun a => M (f a)) n x = linProd M n (fun i => f (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [linProd_succ, ih]

/-- Exact regrouping into any fixed number of consecutive equal public blocks.
Zero blocks and zero block length are included. -/
theorem equalBlock_whole (M : σ → TMat (k + 2)) (b m : ℕ)
    (x : Fin (b * m) → σ) :
    linProd (fun a : Fin b => equalBlock M x m a.val) b id = linProd M (b * m) x := by
  rw [linProd_relabel (equalBlock M x m) (fun a : Fin b => a.val)]
  change linProd (equalBlock M x m) b (fun i => i.val) = _
  rw [equalBlock_prefix M x m b le_rfl]
  congr 1
  funext i
  simp [intervalWord]

/-- The fixed-arity optimization split on actual consecutive blocks, with no
assumed semantic product identity. In particular the arity may be 256. -/
theorem equalBlock_top_eq (M : σ → TMat (k + 2)) (hM : ∀ a, IsUtri (M a))
    (b m : ℕ) (x : Fin (b * m) → σ) :
    linProd M (b * m) x 0 (Fin.last (k + 1)) =
      linProd (fun a : Fin b => eraseTop (equalBlock M x m a.val)) b id
          0 (Fin.last (k + 1)) ⊔
        Finset.univ.sup (fun a : Fin b => equalBlock M x m a.val 0 (Fin.last (k + 1))) := by
  rw [← equalBlock_whole M b m x]
  exact linProd_top_eq (fun a : Fin b => equalBlock M x m a.val)
    (fun a => isUtri_equalBlock M hM x m a.val) b id

end MonoidProduct.Tropical.PureOptimizationSplit
