import MonoidProduct.Tropical.LongProduct.JointStep
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Three consecutive blocks of states

The states are split into blocks L, M, R of sizes a, m, a. A path from
L to R passes a time cut in L, in M or in R. Paths that avoid R, or
avoid L, live in a product of width a + m.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset

variable {a m p q r : ℕ}

/-- The state of the first block with a given index. -/
abbrev iL (m : ℕ) (i : Fin a) : Fin (a + m + a) := (i.castAdd m).castAdd a
/-- The state of the middle block with a given index. -/
abbrev iM (a : ℕ) (s : Fin m) : Fin (a + m + a) := (s.natAdd a).castAdd a
/-- The state of the last block with a given index. -/
abbrev iR (m : ℕ) (j : Fin a) : Fin (a + m + a) := j.natAdd (a + m)
/-- A state of the last two blocks. -/
abbrev iMR (a : ℕ) (i : Fin (m + a)) : Fin (a + m + a) :=
  Fin.cast (Nat.add_assoc a m a).symm (i.natAdd a)

/-- Case distinction on the block of a state. -/
lemma cases3 {P : Fin (a + m + a) → Prop} (hL : ∀ i, P (iL m i)) (hM : ∀ s, P (iM a s))
    (hR : ∀ j, P (iR m j)) (x : Fin (a + m + a)) : P x := by
  refine Fin.addCases (fun z => ?_) hR x
  exact Fin.addCases hL hM z

/-- A maximum over all states is a maximum over the three blocks. -/
lemma sup3 (f : Fin (a + m + a) → Trop) :
    univ.sup f = ((univ.sup fun i => f (iL m i)) ⊔ (univ.sup fun s => f (iM a s))) ⊔
      (univ.sup fun j => f (iR m j)) := by
  rw [split_sup, split_sup (fun i : Fin (a + m) => f (i.castAdd a))]

lemma iMR_left (s : Fin m) : iMR a (s.castAdd a) = iM a s := by
  ext; simp
lemma iMR_right (j : Fin a) : iMR a (j.natAdd m) = iR m j := by
  ext; simp [Nat.add_assoc]

/-- Each term is below the maximum that defines a scalar. -/
lemma le_scalar (u : Fin p → Trop) (A : Fin p → Fin q → Trop) (v : Fin q → Trop)
    (i : Fin p) (j : Fin q) : u i + A i j + v j ≤ scalar u A v :=
  le_trans (Finset.le_sup (f := fun j => u i + A i j + v j) (mem_univ j))
    (Finset.le_sup (f := fun i => univ.sup fun j => u i + A i j + v j) (mem_univ i))

/-- A scalar is at most a bound on all of its terms. -/
lemma scalar_le {u : Fin p → Trop} {A : Fin p → Fin q → Trop} {v : Fin q → Trop} {z : Trop}
    (h : ∀ i j, u i + A i j + v j ≤ z) : scalar u A v ≤ z :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j

/-- Rectangular max-plus product. -/
def rmul (A : Fin p → Fin q → Trop) (B : Fin q → Fin r → Trop) (i : Fin p) (j : Fin r) : Trop :=
  univ.sup fun l => A i l + B l j

/-- A scalar of a product, split at the intermediate state. -/
lemma scalar_rmul (u : Fin p → Trop) (A : Fin p → Fin q → Trop) (B : Fin q → Fin r → Trop)
    (v : Fin r → Trop) :
    scalar u (rmul A B) v = univ.sup fun l => scalar u A (point l) + scalar (point l) B v := by
  simp only [point_scalar, scalar_point]
  apply le_antisymm
  · refine scalar_le fun i j => ?_
    unfold rmul
    rw [plus_sup, sup_plus]
    refine Finset.sup_le fun l _ => ?_
    refine le_trans ?_ (Finset.le_sup (f := fun l => (univ.sup fun i => u i + A i l) +
      univ.sup fun j => B l j + v j) (mem_univ l))
    rw [show u i + (A i l + B l j) + v j = (u i + A i l) + (B l j + v j) by ac_rfl]
    exact add_le_add (Finset.le_sup (f := fun i => u i + A i l) (mem_univ i))
      (Finset.le_sup (f := fun j => B l j + v j) (mem_univ j))
  · refine Finset.sup_le fun l _ => ?_
    rw [sup_plus]
    refine Finset.sup_le fun i _ => ?_
    rw [plus_sup]
    refine Finset.sup_le fun j _ => ?_
    refine le_trans ?_ (le_scalar u (rmul A B) v i j)
    rw [show (u i + A i l) + (B l j + v j) = u i + (A i l + B l j) + v j by ac_rfl]
    exact add_le_add (add_le_add le_rfl
      (Finset.le_sup (f := fun l => A i l + B l j) (mem_univ l))) le_rfl

/-- Decompose a scalar by the first coordinate of the walk. -/
lemma scalar_col (u : Fin p → Trop) (A : Fin p → Fin q → Trop) (v : Fin q → Trop) :
    scalar u A v = univ.sup fun i => u i + scalar (point i) A v := by
  simp only [scalar_point, plus_sup]
  unfold scalar
  simp [add_assoc]

/-- A scalar of a pointwise maximum of matrices. -/
lemma scalar_sup (u : Fin p → Trop) (A B : Fin p → Fin q → Trop) (v : Fin q → Trop) :
    scalar u (fun i j => A i j ⊔ B i j) v = scalar u A v ⊔ scalar u B v := by
  apply le_antisymm
  · refine scalar_le fun i j => ?_
    rcases le_total (A i j) (B i j) with h | h
    · rw [sup_eq_right.mpr h]; exact le_sup_of_le_right (le_scalar u B v i j)
    · rw [sup_eq_left.mpr h]; exact le_sup_of_le_left (le_scalar u A v i j)
  · exact sup_le
      (scalar_le fun i j => le_trans (add_le_add (add_le_add le_rfl le_sup_left) le_rfl)
        (le_scalar u (fun i j => A i j ⊔ B i j) v i j))
      (scalar_le fun i j => le_trans (add_le_add (add_le_add le_rfl le_sup_right) le_rfl)
        (le_scalar u (fun i j => A i j ⊔ B i j) v i j))

/-- Advancing the starting row through the first factor. -/
lemma scalar_mul_left {k : ℕ} (u v : Fin k → Trop) (M N : UTrop k) :
    scalar u (M * N).val v = scalar (advance u M) N.val v := by
  rw [UTrop.val_mul, show tmul M.val N.val = rmul M.val N.val from rfl, scalar_rmul,
    scalar_col (advance u M)]
  rfl

/-- Retreating the terminal column through the second factor. -/
lemma scalar_mul_right {k : ℕ} (u v : Fin k → Trop) (M N : UTrop k) :
    scalar u (M * N).val v = scalar u M.val (retreat v N) := by
  rw [UTrop.val_mul, show tmul M.val N.val = rmul M.val N.val from rfl, scalar_rmul,
    scalar_row u M.val (retreat v N)]
  rfl

/-- The product of a tree of identities. -/
lemma node_ones (k h : ℕ) : node h (fun _ => (1 : UTrop k)) = 1 := by
  induction h <;> simp [node, *]

/-! ## Blocks of one matrix -/

/-- Restriction to the first two blocks. -/
def LMh (a m : ℕ) : UTrop (a + m + a) →* UTrop (a + m) := leftBlock (a + m) a
/-- Restriction to the first block. -/
def Lh (a m : ℕ) : UTrop (a + m + a) →* UTrop a := (leftBlock a m).comp (leftBlock (a + m) a)
/-- Restriction to the last block. -/
def Rh (a m : ℕ) : UTrop (a + m + a) →* UTrop a := rightBlock (a + m) a

/-- Restriction to the last two blocks. -/
def MRh (a m : ℕ) : UTrop (a + m + a) →* UTrop (m + a) where
  toFun M := UTrop.mk (fun i j => M.val (iMR a i) (iMR a j))
    ⟨fun i => M.isUtri.diag _, fun i j h => M.isUtri.below _ _ (by
      have h' : j.val < i.val := h
      change a + j.val < a + i.val
      omega)⟩
  map_one' := by
    ext i j
    change tone _ (iMR a i) (iMR a j) = tone _ i j
    have h : iMR a i = iMR a j ↔ i = j := by
      constructor
      · intro e
        have e' : a + i.val = a + j.val := congrArg Fin.val e
        exact Fin.ext (by omega)
      · rintro rfl
        rfl
    simp only [tone, h]
  map_mul' M N := by
    ext i j
    change (M * N).val (iMR a i) (iMR a j) = tmul _ _ i j
    rw [UTrop.val_mul, tmul, sup3, tmul, split_sup]
    have hz (l : Fin a) : M.val (iMR a i) (iL m l) = ⊥ :=
      M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
    simp only [hz, WithBot.bot_add, Finset.sup_bot, bot_sup_eq]
    simp only [← iMR_left, ← iMR_right]
    rfl

/-- The block from the first to the last block. -/
def LR (M : UTrop (a + m + a)) (i j : Fin a) : Trop := M.val (iL m i) (iR m j)
/-- The block from the first to the middle block. -/
def LMb (M : UTrop (a + m + a)) (i : Fin a) (s : Fin m) : Trop := M.val (iL m i) (iM a s)
/-- The block from the middle to the last block. -/
def MRb (M : UTrop (a + m + a)) (s : Fin m) (j : Fin a) : Trop := M.val (iM a s) (iR m j)

@[simp] lemma Lh_val (M : UTrop (a + m + a)) (i j : Fin a) :
    (Lh a m M).val i j = M.val (iL m i) (iL m j) := rfl
@[simp] lemma Rh_val (M : UTrop (a + m + a)) (i j : Fin a) :
    (Rh a m M).val i j = M.val (iR m i) (iR m j) := rfl
@[simp] lemma LMh_val (M : UTrop (a + m + a)) (i j : Fin (a + m)) :
    (LMh a m M).val i j = M.val (i.castAdd a) (j.castAdd a) := rfl
@[simp] lemma MRh_val (M : UTrop (a + m + a)) (i j : Fin (m + a)) :
    (MRh a m M).val i j = M.val (iMR a i) (iMR a j) := rfl

private lemma below_ML (M : UTrop (a + m + a)) (s : Fin m) (i : Fin a) :
    M.val (iM a s) (iL m i) = ⊥ := M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
private lemma below_RL (M : UTrop (a + m + a)) (j i : Fin a) :
    M.val (iR m j) (iL m i) = ⊥ := M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
private lemma below_RM (M : UTrop (a + m + a)) (j : Fin a) (s : Fin m) :
    M.val (iR m j) (iM a s) = ⊥ := M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)

/-- The crossing block of a product, by the block of the intermediate state. -/
lemma LR_mul (M N : UTrop (a + m + a)) (i j : Fin a) :
    LR (M * N) i j = (rmul (Lh a m M).val (LR N) i j ⊔ rmul (LMb M) (MRb N) i j) ⊔
      rmul (LR M) (Rh a m N).val i j := by
  unfold LR
  rw [UTrop.val_mul, tmul, sup3]
  rfl

/-- A crossing of a product of two factors: the cut state lies in the last
block, in the first block, or in the middle block. -/
theorem cross3 (y y' : Fin a → Trop) (M N : UTrop (a + m + a)) :
    scalar y (LR (M * N)) y' =
      (scalar y (LR M) (retreat y' (Rh a m N)) ⊔ scalar (advance y (Lh a m M)) (LR N) y') ⊔
      univ.sup fun s => scalar y (LMb M) (point s) + scalar (point s) (MRb N) y' := by
  have e : LR (M * N) = fun i j => (rmul (Lh a m M).val (LR N) i j ⊔
      rmul (LMb M) (MRb N) i j) ⊔ rmul (LR M) (Rh a m N).val i j :=
    funext fun i => funext fun j => LR_mul M N i j
  rw [e, scalar_sup, scalar_sup, scalar_rmul, scalar_rmul, scalar_rmul,
    scalar_col (advance y (Lh a m M)), scalar_row y (LR M) (retreat y' (Rh a m N))]
  simp only [advance, retreat]
  ac_rfl

/-! ## Contexts on two blocks -/

/-- Extend a row on the first block by bottom entries on the middle block. -/
def extL (m : ℕ) (y : Fin a → Trop) : Fin (a + m) → Trop := Fin.append y (fun _ => ⊥)
/-- Extend a column on the last block by bottom entries on the middle block. -/
def extR (m : ℕ) (y : Fin a → Trop) : Fin (m + a) → Trop := Fin.append (fun _ => ⊥) y

/-- An entry of a row times the block into the middle, as a scalar of width a + m. -/
lemma mid_left (y : Fin a → Trop) (M : UTrop (a + m + a)) (s : Fin m) :
    scalar y (LMb M) (point s) = scalar (extL m y) (LMh a m M).val (point (s.natAdd a)) := by
  rw [point_scalar, point_scalar, split_sup]
  simp [extL, LMb]

/-- An entry of the block out of the middle times a column, as a scalar of width m + a. -/
lemma mid_right (y' : Fin a → Trop) (N : UTrop (a + m + a)) (s : Fin m) :
    scalar (point s) (MRb N) y' = scalar (point (s.castAdd a)) (MRh a m N).val (extR m y') := by
  rw [scalar_point, scalar_point, split_sup]
  simp [extR, MRb, iMR_left, iMR_right]

/-! ## The three-way split of a scalar and of a row -/

/-- A scalar is the maximum of two scalars of width a + m and a crossing. -/
theorem scalar3 (u v : Fin (a + m + a) → Trop) (M : UTrop (a + m + a)) :
    scalar u M.val v =
      (scalar (fun i => u (i.castAdd a)) (LMh a m M).val (fun i => v (i.castAdd a)) ⊔
       scalar (fun i => u (iMR a i)) (MRh a m M).val (fun i => v (iMR a i))) ⊔
       scalar (fun i => u (iL m i)) (LR M) (fun j => v (iR m j)) := by
  apply le_antisymm
  · have hLM := le_scalar (fun i => u (i.castAdd a)) (LMh a m M).val (fun i => v (i.castAdd a))
    have hLR := le_scalar (fun i => u (iL m i)) (LR M) (fun j => v (iR m j))
    have hMR (z z' : Fin (m + a)) : u (iMR a z) + M.val (iMR a z) (iMR a z') + v (iMR a z') ≤
        scalar (fun i => u (iMR a i)) (MRh a m M).val (fun i => v (iMR a i)) :=
      le_scalar (fun i => u (iMR a i)) (MRh a m M).val (fun i => v (iMR a i)) z z'
    refine scalar_le ?_
    apply cases3 <;> intro i <;> apply cases3 <;> intro i'
    · exact le_sup_of_le_left (le_sup_of_le_left (hLM (i.castAdd m) (i'.castAdd m)))
    · exact le_sup_of_le_left (le_sup_of_le_left (hLM (i.castAdd m) (i'.natAdd a)))
    · exact le_sup_of_le_right (hLR i i')
    · exact le_sup_of_le_left (le_sup_of_le_left (hLM (i.natAdd a) (i'.castAdd m)))
    · exact le_sup_of_le_left (le_sup_of_le_left (hLM (i.natAdd a) (i'.natAdd a)))
    · refine le_sup_of_le_left (le_sup_of_le_right ?_)
      simpa only [iMR_left, iMR_right] using hMR (i.castAdd a) (i'.natAdd m)
    · rw [below_RL]; simp
    · rw [below_RM]; simp
    · refine le_sup_of_le_left (le_sup_of_le_right ?_)
      simpa only [iMR_left, iMR_right] using hMR (i.natAdd m) (i'.natAdd m)
  · exact sup_le (sup_le (scalar_le fun i j => le_scalar u M.val v _ _)
      (scalar_le fun i j => le_scalar u M.val v _ _))
      (scalar_le fun i j => le_scalar u M.val v _ _)

/-- A row on the first two blocks only uses these blocks. -/
lemma advance_LM (u : Fin (a + m + a) → Trop) (M : UTrop (a + m + a)) (z : Fin (a + m)) :
    advance u M (z.castAdd a) = advance (fun i => u (i.castAdd a)) (LMh a m M) z := by
  have he (i : Fin a) : M.val (i.natAdd (a + m)) (z.castAdd a) = ⊥ :=
    M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
  rw [advance, point_scalar, split_sup, advance, point_scalar]
  simp [he]

/-- A row on the last block is a row of the last two blocks or a crossing. -/
lemma advance_R (u : Fin (a + m + a) → Trop) (M : UTrop (a + m + a)) (j : Fin a) :
    advance u M (iR m j) = advance (fun i => u (iMR a i)) (MRh a m M) (j.natAdd m) ⊔
      scalar (fun i => u (iL m i)) (LR M) (point j) := by
  rw [advance, point_scalar, sup3, advance, point_scalar, split_sup, point_scalar]
  simp only [MRh_val, iMR_left, iMR_right, LR]
  ac_rfl

/-! ## Padded restrictions and the virtual two-block letter -/

/-- The first block, with idle middle states. -/
def padL (a m : ℕ) : UTrop (a + m + a) →* UTrop (a + m) where
  toFun M := join (Lh a m M) 1 (fun _ _ => ⊥)
  map_one' := by rw [map_one, join_one]
  map_mul' M N := by rw [map_mul, join_diag_mul, one_mul]

/-- The last block, with idle middle states. -/
def padR (a m : ℕ) : UTrop (a + m + a) →* UTrop (m + a) where
  toFun M := join 1 (Rh a m M) (fun _ _ => ⊥)
  map_one' := by rw [map_one, join_one]
  map_mul' M N := by rw [map_mul, join_diag_mul, one_mul]

private lemma idle_row (w : Fin q → Trop) (i : Fin q) :
    (univ.sup fun k => w k + tone q k i) = w i := by
  rw [singleton_sup i]
  · simp [tone]
  · intro j h
    simp [tone, h]

private lemma idle_col (w : Fin q → Trop) (i : Fin q) :
    (univ.sup fun k => tone q i k + w k) = w i := by
  rw [singleton_sup i]
  · simp [tone]
  · intro j h
    simp [tone, Ne.symm h]

/-- A padded first block moves an extended row to the extended row. -/
lemma advance_padL (y : Fin a → Trop) (M : UTrop (a + m + a)) :
    advance (extL m y) (padL a m M) = extL m (advance y (Lh a m M)) := by
  funext z
  refine Fin.addCases (fun i => ?_) (fun s => ?_) z
  · rw [advance, point_scalar, split_sup]
    simp [padL, extL, advance, point_scalar]
  · rw [advance, point_scalar, split_sup]
    simp [padL, extL]

/-- A padded last block moves an extended column to the extended column. -/
lemma retreat_padR (y' : Fin a → Trop) (M : UTrop (a + m + a)) :
    retreat (extR m y') (padR a m M) = extR m (retreat y' (Rh a m M)) := by
  funext z
  refine Fin.addCases (fun s => ?_) (fun j => ?_) z
  · rw [retreat, scalar_point, split_sup]
    simp [padR, extR]
  · rw [retreat, scalar_point, split_sup]
    simp [padR, extR, retreat, scalar_point]

/-- A two-block letter with the same first block, last block and crossing
block. It is not multiplicative; it is used for single blocks of slots. -/
def twoBlock (M : UTrop (a + m + a)) : UTrop (a + a) := join (Lh a m M) (Rh a m M) (LR M)

@[simp] lemma left_twoBlock (M : UTrop (a + m + a)) : leftBlock a a (twoBlock M) = Lh a m M := by
  ext i j; exact join_ll _ _ _ i j
@[simp] lemma right_twoBlock (M : UTrop (a + m + a)) :
    rightBlock a a (twoBlock M) = Rh a m M := by
  ext i j; exact join_rr _ _ _ i j
@[simp] lemma across_twoBlock (M : UTrop (a + m + a)) : across a a (twoBlock M) = LR M := by
  funext i j; exact join_lr _ _ _ i j

end MonoidProduct.Tropical.LongProduct
