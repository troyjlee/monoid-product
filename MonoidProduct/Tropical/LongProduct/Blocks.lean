import MonoidProduct.Tropical.Unitriangular
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The three blocks of a tropical packing

An opening connects selected sources to one internal state. A closing sends
the selected internal coordinates to their own terminal states. A word on
the internal states acts identically on both sets of external states.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset

variable {s r t m n : ℕ}

/-- Upper triangular block matrix with a prescribed rectangular corner. -/
def join (A : UTrop m) (B : UTrop n) (C : Fin m → Fin n → Trop) : UTrop (m + n) :=
  UTrop.mk (Fin.append (fun i => Fin.append (A.val i) (C i))
    (fun j => Fin.append (fun _ => ⊥) (B.val j))) (by
    constructor
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro u
        simp [Fin.append_left, A.isUtri.diag]
      · intro v
        simp [Fin.append_right, B.isUtri.diag]
    · intro i j
      refine Fin.addCases ?_ ?_ i <;> intro u <;> refine Fin.addCases ?_ ?_ j <;> intro v h <;>
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
      · simp [Fin.append_left, A.isUtri.below u v (by omega)]
      · omega
      · simp [Fin.append_left, Fin.append_right]
      · simp [Fin.append_right, B.isUtri.below u v (by omega)])

/-- The leading principal block of a join is its first matrix. -/
@[simp] lemma join_ll (A : UTrop m) (B : UTrop n) (C : Fin m → Fin n → Trop)
    (i j : Fin m) : (join A B C).val (i.castAdd n) (j.castAdd n) = A.val i j := by
  simp [join, Fin.append_left]

/-- The upper-right block of a join is the prescribed rectangular matrix. -/
@[simp] lemma join_lr (A : UTrop m) (B : UTrop n) (C : Fin m → Fin n → Trop)
    (i : Fin m) (j : Fin n) : (join A B C).val (i.castAdd n) (j.natAdd m) = C i j := by
  simp [join, Fin.append_left, Fin.append_right]

/-- The lower-left block of a join consists of bottom entries. -/
@[simp] lemma join_rl (A : UTrop m) (B : UTrop n) (C : Fin m → Fin n → Trop)
    (i : Fin n) (j : Fin m) : (join A B C).val (i.natAdd m) (j.castAdd n) = ⊥ := by
  simp [join, Fin.append_left, Fin.append_right]

/-- The trailing principal block of a join is its second matrix. -/
@[simp] lemma join_rr (A : UTrop m) (B : UTrop n) (C : Fin m → Fin n → Trop)
    (i j : Fin n) : (join A B C).val (i.natAdd m) (j.natAdd m) = B.val i j := by
  simp [join, Fin.append_right]

/-- Split a finite maximum at a cut in the ordered set of states. -/
lemma split_sup (f : Fin (m + n) → Trop) :
    univ.sup f = (univ.sup fun i : Fin m => f (i.castAdd n)) ⊔
      (univ.sup fun i : Fin n => f (i.natAdd m)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact le_sup_of_le_left (Finset.le_sup (f := fun i : Fin m => f (i.castAdd n)) (mem_univ j))
    · intro j
      exact le_sup_of_le_right (Finset.le_sup (f := fun i : Fin n => f (i.natAdd m)) (mem_univ j))
  · exact sup_le_iff.mpr ⟨Finset.sup_le fun i _ => Finset.le_sup (f := f) (mem_univ _),
      Finset.sup_le fun i _ => Finset.le_sup (f := f) (mem_univ _)⟩

/-- A maximum with only one possibly finite term equals that term. -/
lemma singleton_sup {α : Type} [Fintype α] (i : α) (f : α → Trop)
    (h : ∀ j, j ≠ i → f j = ⊥) : univ.sup f = f i := by
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (mem_univ i))
  by_cases hji : j = i
  · exact hji ▸ le_rfl
  · rw [h j hji]
    exact bot_le

/-- Joining identities without a crossing gives the identity. -/
lemma join_one (m n : ℕ) :
    join (1 : UTrop m) (1 : UTrop n) (fun _ _ => ⊥) = 1 := by
  ext i j
  refine Fin.addCases ?_ ?_ i <;> intro u <;> refine Fin.addCases ?_ ?_ j <;> intro v
  · simp [tone]
  · simp [tone, show u.castAdd n ≠ v.natAdd m by
      simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega]
  · simp [tone, show u.natAdd m ≠ v.castAdd n by
      simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega]
  · simp [tone]

/-- Block diagonal products multiply componentwise. -/
lemma join_diag_mul (A A' : UTrop m) (B B' : UTrop n) :
    join A B (fun _ _ => ⊥) * join A' B' (fun _ _ => ⊥) =
      join (A * A') (B * B') (fun _ _ => ⊥) := by
  ext i j
  rw [UTrop.val_mul]
  unfold tmul
  rw [split_sup]
  refine Fin.addCases ?_ ?_ i <;> intro u <;> refine Fin.addCases ?_ ?_ j <;> intro v <;>
    simp [tmul, WithBot.bot_add, WithBot.add_bot]

/-- Place an internal word on the middle states and keep all other states idle. -/
def internal (s t : ℕ) : UTrop r →* UTrop (s + (r + t)) where
  toFun A := join 1 (join A 1 (fun _ _ => ⊥)) (fun _ _ => ⊥)
  map_one' := by rw [join_one, join_one]
  map_mul' A B := by rw [join_diag_mul, join_diag_mul, one_mul, one_mul]

/-- Source state of the outer rectangle. -/
abbrev src (r t : ℕ) (i : Fin s) := i.castAdd (r + t)
/-- Internal state of the shared word. -/
abbrev mid (s t : ℕ) (u : Fin r) := (u.castAdd t).natAdd s
/-- Destination state of the outer rectangle. -/
abbrev dst (s r : ℕ) (j : Fin t) := (j.natAdd r).natAdd s

/-- The opening letter of a packet. -/
def opening (t : ℕ) (on : Fin s → Prop) [DecidablePred on] (a : Fin r) (p : ℝ) :
    UTrop (s + (r + t)) :=
  join 1 1 fun i j => if on i ∧ j = a.castAdd t then ↑p else ⊥

/-- The closing letter, which may collect several coordinates simultaneously. -/
def closing (s : ℕ) (on : Fin t → Prop) [DecidablePred on] (z : Fin t → Fin r) (p : ℝ) :
    UTrop (s + (r + t)) :=
  join 1 (join 1 1 fun i j => if on j ∧ i = z j then ↑(-p) else ⊥) fun _ _ => ⊥

private lemma idle (w : Fin n → Trop) (i : Fin n) :
    (univ.sup fun k => w k + tone n k i) = w i := by
  rw [singleton_sup i]
  · simp [tone]
  · intro j h
    simp [tone, h]

private lemma left_idle (M : UTrop (m + n)) (B : UTrop n) (C : Fin m → Fin n → Trop)
    (x : Fin (m + n)) (i : Fin m) :
    (M * join 1 B C).val x (i.castAdd n) = M.val x (i.castAdd n) := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [join_ll, join_rl, UTrop.val_one, WithBot.add_bot, Finset.sup_bot, sup_bot_eq]
  exact idle (fun k => M.val x (k.castAdd n)) i

variable (M : UTrop (s + (r + t))) (i : Fin s) (j : Fin t)
  (en : Fin s → Prop) [DecidablePred en] (a : Fin r)
  (ex : Fin t → Prop) [DecidablePred ex] (z : Fin t → Fin r) (p : ℝ)

/-- A packet never changes a previously accumulated source column. -/
lemma keep_source (A : UTrop r) (i' : Fin s) :
    (M * opening t en a p * internal s t A * closing s ex z p).val (src r t i) (src r t i') =
      M.val (src r t i) (src r t i') := by
  simp [src, closing, internal, opening, left_idle]

/-- An enabled opening adds a candidate at the designated internal state. -/
lemma open_core (u : Fin r)
    (h : ∀ i', M.val (src r t i) (src r t i') = tone s i i') :
    (M * opening t en a p).val (src r t i) (mid s t u) =
      (if en i ∧ u = a then (↑p : Trop) else ⊥) ⊔ M.val (src r t i) (mid s t u) := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [opening, mid, join_lr, join_rr, UTrop.val_one, Fin.castAdd_inj]
  rw [idle (fun k : Fin (r + t) => M.val (src r t i) (k.natAdd s)) (u.castAdd t)]
  rw [singleton_sup i]
  · simp [← show ∀ l : Fin s, src r t l = l.castAdd (r + t) from fun _ => rfl, h, tone]
  · intro l hl
    change M.val (src r t i) (src r t l) + _ = ⊥
    simp [h, tone, Ne.symm hl]

/-- An internal letter evolves just the weights on the shared states. -/
lemma internal_core (A : UTrop r) (u : Fin r) :
    (M * internal s t A).val (src r t i) (mid s t u) =
      univ.sup fun v => M.val (src r t i) (mid s t v) + A.val v u := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [mid, internal, MonoidHom.coe_mk, OneHom.coe_mk, join_lr, join_rr,
    WithBot.add_bot, Finset.sup_bot, bot_sup_eq]
  rw [split_sup]
  simp

/-- An opening cannot change a previously recorded output. -/
lemma open_out :
    (M * opening t en a p).val (src r t i) (dst s r j) =
      M.val (src r t i) (dst s r j) := by
  rw [UTrop.val_mul, tmul, split_sup]
  have hn : j.natAdd r ≠ a.castAdd t := by
    simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [dst, opening, join_lr, join_rr, hn, and_false, ↓reduceIte, WithBot.add_bot,
    Finset.sup_bot, bot_sup_eq, UTrop.val_one]
  exact idle (fun k => M.val (src r t i) (k.natAdd s)) _

/-- Internal letters leave the output coordinates unchanged. -/
lemma internal_out (A : UTrop r) :
    (M * internal s t A).val (src r t i) (dst s r j) = M.val (src r t i) (dst s r j) := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [dst, internal, MonoidHom.coe_mk, OneHom.coe_mk, join_lr, join_rr,
    WithBot.add_bot, Finset.sup_bot, bot_sup_eq]
  rw [split_sup]
  simp only [join_lr, join_rr, WithBot.add_bot, Finset.sup_bot, bot_sup_eq, UTrop.val_one]
  exact idle (fun k => M.val (src r t i) (dst s r k)) j

/-- An enabled closing transfers an internal value to an output. -/
lemma close_out :
    (M * closing s ex z p).val (src r t i) (dst s r j) =
      (if ex j then M.val (src r t i) (mid s t (z j)) + ↑(-p) else ⊥) ⊔
      M.val (src r t i) (dst s r j) := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [dst, closing, join_lr, join_rr, WithBot.add_bot, Finset.sup_bot, bot_sup_eq]
  rw [split_sup]
  simp only [join_lr, join_rr, UTrop.val_one]
  rw [idle (fun k => M.val (src r t i) (dst s r k)) j, singleton_sup (z j)]
  · by_cases hj : ex j <;> simp [hj, mid, dst]
  · intro l hl
    simp [hl]

/-! ## Integer entries -/

/-- A tropical number that is `-∞` or an integer. -/
def IsInt (x : Trop) : Prop := x = ⊥ ∨ ∃ z : ℤ, x = ((z : ℝ) : Trop)

lemma IsInt.bot : IsInt ⊥ := Or.inl rfl

lemma IsInt.zero : IsInt 0 := Or.inr ⟨0, by simp⟩

lemma IsInt.int (z : ℤ) : IsInt ((z : ℝ) : Trop) := Or.inr ⟨z, rfl⟩

lemma IsInt.sup {x y : Trop} (hx : IsInt x) (hy : IsInt y) : IsInt (x ⊔ y) := by
  rcases le_total x y with h | h
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

/-- Every finite entry of the matrix is an integer. -/
def Integral (M : UTrop m) : Prop := ∀ i j, IsInt (M.val i j)

lemma integral_one : Integral (1 : UTrop m) := by
  intro i j
  simp only [UTrop.val_one, tone]
  split_ifs
  exacts [IsInt.zero, IsInt.bot]

lemma integral_join {A : UTrop m} {B : UTrop n} {C : Fin m → Fin n → Trop}
    (hA : Integral A) (hB : Integral B) (hC : ∀ i j, IsInt (C i j)) :
    Integral (join A B C) := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> intro u <;> refine Fin.addCases ?_ ?_ j <;> intro v
  · rw [join_ll]; exact hA u v
  · rw [join_lr]; exact hC u v
  · rw [join_rl]; exact IsInt.bot
  · rw [join_rr]; exact hB u v

lemma integral_internal {A : UTrop r} (hA : Integral A) : Integral (internal s t A) :=
  integral_join integral_one (integral_join hA integral_one fun _ _ => IsInt.bot)
    fun _ _ => IsInt.bot

/-- An opening with an integer clock has integer entries. -/
lemma integral_opening (t : ℕ) (on : Fin s → Prop) [DecidablePred on] (a : Fin r) {p : ℝ}
    (hp : ∃ z : ℤ, p = z) : Integral (opening t on a p) := by
  obtain ⟨z, rfl⟩ := hp
  refine integral_join integral_one integral_one fun i j => ?_
  split_ifs
  exacts [IsInt.int z, IsInt.bot]

/-- A closing with an integer clock has integer entries. -/
lemma integral_closing (s : ℕ) (on : Fin t → Prop) [DecidablePred on] (z : Fin t → Fin r)
    {p : ℝ} (hp : ∃ z : ℤ, p = z) : Integral (closing s on z p) := by
  obtain ⟨c, rfl⟩ := hp
  refine integral_join integral_one (integral_join integral_one integral_one fun i j => ?_)
    fun _ _ => IsInt.bot
  split_ifs
  · exact Or.inr ⟨-c, by rw [Int.cast_neg]⟩
  · exact IsInt.bot

end MonoidProduct.Tropical.LongProduct
