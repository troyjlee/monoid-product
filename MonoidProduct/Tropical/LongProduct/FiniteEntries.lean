import MonoidProduct.Tropical.LongProduct.WeightedBounds
import MonoidProduct.Tropical.LongProduct.AllLengths
import QuantumQueryComplexity.Quantum.Relabel
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Finite nonnegative entries (`lb:finite`)

The alphabets of the lower bounds contain matrices with entries `-∞` and with
negative entries.  Neither is needed.  For a letter `X` whose finite entries are
bounded by `ϖ` in absolute value, and `H = 2kϖ + 1`, the letter `φ(X)` has the
entry `X[u,v] + (v-u)H` where `X[u,v]` is finite and `0` where it is `-∞`
(`u < v`).  Then `φ` is injective (`phi_injOn`), the entries of `φ(X)` above
the diagonal are integers between `0` and `kH` when those of `X` are integers
(`phi_entries`), and every entry of a product `X₁ ⋯ Xₙ` is an explicit function
(`decodeEntry`) of the same entry of `φ(X₁) ⋯ φ(Xₙ)` (`phi_prod_entry`,
`phi_product_entry`).

The proof keeps, for a product `P` and the product `P'` of the shifted letters,
the relation `Tracks`: a finite entry `P[u,v]` has absolute value at most
`(v-u)ϖ` and `P'[u,v] ≥ P[u,v] + (v-u)H`, and
`P'[u,v] ≤ max (P[u,v] + (v-u)H, (v-u)H - H + (v-u-1)ϖ)`.  The relation holds
for a letter and its shift and is closed under products.

Consequences for query complexity: `qQuery_le_shiftEntries` (an output of the
product over `F` is no harder than the output of the product over the shifted
alphabet from which it is decoded), and the lower bounds
`weighted_lower_bounds_nonneg`, `weighted_corner_lower_nonneg`,
`all_lengths_lower_nonneg`, `all_lengths_row_lower_nonneg` for alphabets all of
whose entries above the diagonal are nonnegative integers.  The alphabets of
the original lower bounds have integer finite entries (`Integral`, a field of
`Valid`), so they have a bound `ϖ` (`exists_intEntries`) and `φ` applies.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {k n : ℕ}

/-! ## The map `φ` -/

/-- Every finite entry of `X` is an integer of absolute value at most `ϖ`. -/
def IntEntries (ϖ : ℕ) (X : UTrop k) : Prop :=
  ∀ u v : Fin k, ∀ r : ℝ, X.val u v = (r : Trop) →
    ∃ z : ℤ, r = (z : ℝ) ∧ |z| ≤ (ϖ : ℤ)

/-- Every finite entry of `X` above the diagonal has absolute value at most
the real number `ϖ`. -/
def EntryBound (ϖ : ℝ) (X : UTrop k) : Prop :=
  ∀ u v : Fin k, u < v → ∀ r : ℝ, X.val u v = (r : Trop) → |r| ≤ ϖ

/-- The shift by `H`: zero diagonal, `-∞` below the diagonal, and for `u < v`
the entry `X[u,v] + (v-u)H` if `X[u,v]` is finite and `0` otherwise. -/
def shiftEntries (H : ℝ) (X : UTrop k) : UTrop k :=
  UTrop.mk (fun u v => if u = v then 0 else if v < u then ⊥ else
      if X.val u v = ⊥ then 0
      else X.val u v + (((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H : ℝ) : Trop))
    ⟨fun s => by simp, fun s t h => by simp [h, ne_of_gt h]⟩

/-- **The map `φ` of `lb:finite`**: the shift by `H = 2kϖ + 1`. -/
def phi (ϖ : ℕ) (X : UTrop k) : UTrop k := shiftEntries (2 * (k : ℝ) * (ϖ : ℝ) + 1) X

/-- **The decoding function of `lb:finite`** for an entry at distance `d = v-u`:
the number `y - dH` if it is at least `-(k-1)ϖ`, and `-∞` otherwise. -/
def decodeEntry (ϖ H : ℝ) (k : ℕ) (d : ℝ) (y : Trop) : Trop :=
  if ((-(((k : ℝ) - 1) * ϖ) : ℝ) : Trop) ≤ y + ((-(d * H) : ℝ) : Trop)
  then y + ((-(d * H) : ℝ) : Trop) else ⊥

/-- An entry of the shift above the diagonal. -/
lemma shiftEntries_val_of_lt (H : ℝ) (X : UTrop k) {u v : Fin k} (h : u < v) :
    (shiftEntries H X).val u v = if X.val u v = ⊥ then 0
      else X.val u v + (((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H : ℝ) : Trop) := by
  simp [shiftEntries, ne_of_lt h, not_lt_of_gt h]

/-- Integer entries bounded by `ϖ` are real entries bounded by `ϖ`. -/
lemma IntEntries.entryBound {ϖ : ℕ} {X : UTrop k} (h : IntEntries ϖ X) :
    EntryBound (ϖ : ℝ) X := by
  intro u v _ r hr
  obtain ⟨z, rfl, hz⟩ := h u v r hr
  exact_mod_cast hz

private lemma dist_ge_one {u v : Fin k} (h : u < v) :
    (1 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ) := by
  have : (u : ℕ) + 1 ≤ (v : ℕ) := h
  have : (((u : ℕ) : ℝ)) + 1 ≤ ((v : ℕ) : ℝ) := by exact_mod_cast this
  linarith

private lemma dist_nonneg {u v : Fin k} (h : u ≤ v) :
    (0 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ) := by
  have : (u : ℕ) ≤ (v : ℕ) := h
  have : (((u : ℕ) : ℝ)) ≤ ((v : ℕ) : ℝ) := by exact_mod_cast this
  linarith

private lemma dist_le (u v : Fin k) :
    ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
  have h1 : (v : ℕ) + 1 ≤ k := v.isLt
  have h2 : (((v : ℕ) : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ ((u : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- **`lb:finite`, injectivity, real form**: the shift by any `H > ϖ` is
injective on the matrices whose finite entries are bounded by `ϖ`. -/
theorem shiftEntries_injOn {ϖ H : ℝ} (hH : ϖ < H) :
    Set.InjOn (shiftEntries (k := k) H) {X | EntryBound ϖ X} := by
  have key : ∀ (X Y : UTrop k), EntryBound ϖ Y → ∀ u v : Fin k, u < v →
      (shiftEntries H X).val u v = (shiftEntries H Y).val u v → X.val u v = ⊥ → Y.val u v = ⊥ := by
    intro X Y hY u v huv e hx
    by_contra hy
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hy
    have hr' : Y.val u v ≠ ⊥ := hy
    rw [shiftEntries_val_of_lt H X huv, shiftEntries_val_of_lt H Y huv] at e
    simp only [hx, hr', ite_true, ite_false] at e
    rw [← hr, ← WithBot.coe_add] at e
    have e' : (0 : ℝ) = r + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H := by exact_mod_cast e
    have hd := dist_ge_one huv
    have hr2 := abs_le.mp (hY u v huv r hr.symm)
    have h0 : 0 ≤ ϖ := le_trans (abs_nonneg r) (hY u v huv r hr.symm)
    nlinarith
  intro X hX Y hY he
  apply UTrop.ext
  funext u v
  rcases lt_trichotomy u v with huv | huv | huv
  · have e : (shiftEntries H X).val u v = (shiftEntries H Y).val u v := by rw [he]
    by_cases hx : X.val u v = ⊥
    · rw [hx, key X Y hY u v huv e hx]
    · have hy : Y.val u v ≠ ⊥ := fun hy => hx (key Y X hX u v huv e.symm hy)
      obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hx
      obtain ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.mp hy
      rw [shiftEntries_val_of_lt H X huv, shiftEntries_val_of_lt H Y huv] at e
      simp only [hx, hy, ite_false] at e
      rw [← hr, ← hs, ← WithBot.coe_add, ← WithBot.coe_add] at e
      have e' : r + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H
          = s + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H := by exact_mod_cast e
      rw [← hr, ← hs, show r = s by linarith]
  · subst huv
    rw [X.isUtri.diag, Y.isUtri.diag]
  · rw [X.isUtri.below u v huv, Y.isUtri.below u v huv]

/-- **`lb:finite`, first claim**: `φ` is injective on the matrices whose finite
entries are integers of absolute value at most `ϖ`. -/
theorem phi_injOn (ϖ : ℕ) : Set.InjOn (phi (k := k) ϖ) {X | IntEntries ϖ X} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro X _ Y _ _
    apply UTrop.ext
    funext u
    exact u.elim0
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hw : (0 : ℝ) ≤ (ϖ : ℝ) := Nat.cast_nonneg _
    have hH : (ϖ : ℝ) < 2 * (k : ℝ) * (ϖ : ℝ) + 1 := by nlinarith
    intro X hX Y hY he
    exact shiftEntries_injOn hH (Set.mem_ofPred.mpr (IntEntries.entryBound hX))
      (Set.mem_ofPred.mpr (IntEntries.entryBound hY)) he

/-- Above the diagonal the shift by `H ≥ ϖ` has finite nonnegative entries. -/
theorem shiftEntries_nonneg {ϖ H : ℝ} (hH : ϖ ≤ H) {X : UTrop k} (hX : EntryBound ϖ X)
    {u v : Fin k} (huv : u < v) :
    ∃ r : ℝ, 0 ≤ r ∧ (shiftEntries H X).val u v = (r : Trop) := by
  rw [shiftEntries_val_of_lt H X huv]
  by_cases hx : X.val u v = ⊥
  · exact ⟨0, le_rfl, by simp [hx]⟩
  · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hx
    have hr2 := abs_le.mp (hX u v huv r hr.symm)
    have h0 : 0 ≤ ϖ := le_trans (abs_nonneg r) (hX u v huv r hr.symm)
    have hd := dist_ge_one huv
    refine ⟨r + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H, by nlinarith, ?_⟩
    simp only [hx, ite_false]
    rw [← hr, ← WithBot.coe_add]

/-- **`lb:finite`, second claim**: the entries of `φ(X)` above the diagonal are
integers between `0` and `kH`, where `H = 2kϖ + 1`. -/
theorem phi_entries {ϖ : ℕ} {X : UTrop k} (hX : IntEntries ϖ X) {u v : Fin k}
    (huv : u < v) :
    ∃ z : ℤ, (phi ϖ X).val u v = (((z : ℤ) : ℝ) : Trop) ∧ 0 ≤ z ∧
      z ≤ (k : ℤ) * (2 * (k : ℤ) * (ϖ : ℤ) + 1) := by
  unfold phi
  rw [shiftEntries_val_of_lt _ X huv]
  have hu : (u : ℕ) + 1 ≤ (v : ℕ) := huv
  have hv : (v : ℕ) + 1 ≤ k := v.isLt
  have hd1 : (1 : ℤ) ≤ ((v : ℕ) : ℤ) - ((u : ℕ) : ℤ) := by omega
  have hd2 : ((v : ℕ) : ℤ) - ((u : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hk : (1 : ℤ) ≤ (k : ℤ) := by omega
  have hw : (0 : ℤ) ≤ (ϖ : ℤ) := Int.natCast_nonneg _
  have hkw : (ϖ : ℤ) ≤ (k : ℤ) * (ϖ : ℤ) := by nlinarith
  by_cases hx : X.val u v = ⊥
  · refine ⟨0, by simp [hx], le_rfl, ?_⟩
    nlinarith
  · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hx
    obtain ⟨z, rfl, hz⟩ := hX u v r hr.symm
    have hz2 := abs_le.mp hz
    refine ⟨z + (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) * (2 * (k : ℤ) * (ϖ : ℤ) + 1),
      ?_, ?_, ?_⟩
    · simp only [hx, ite_false]
      rw [← hr, ← WithBot.coe_add]
      push_cast
      rfl
    · nlinarith
    · nlinarith

/-! ## The relation between a product and the product of the shifted letters -/

/-- The relation kept between a product `A` and the product `A'` of the shifted
letters.  With `d = v - u`: a finite entry `A[u,v]` has absolute value at most
`dϖ`; a finite entry satisfies `A[u,v] + dH ≤ A'[u,v]`; and
`A'[u,v] ≤ max (A[u,v] + dH, dH - H + (d-1)ϖ)`. -/
structure Tracks (ϖ H : ℝ) (A A' : UTrop k) : Prop where
  /-- A finite entry at distance `d` is the weight of at most `d` strict steps. -/
  abs : ∀ u v : Fin k, u ≤ v → ∀ r : ℝ, A.val u v = (r : Trop) →
    |r| ≤ (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * ϖ
  /-- A path of finite steps keeps its weight, shifted by `dH`. -/
  lower : ∀ u v : Fin k, u ≤ v → ∀ r : ℝ, A.val u v = (r : Trop) →
    ((r + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H : ℝ) : Trop) ≤ A'.val u v
  /-- Every other path loses at least `H` and gains at most `(d-1)ϖ`. -/
  upper : ∀ u v : Fin k, u ≤ v → A'.val u v ≤
    (A.val u v + (((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H : ℝ) : Trop)) ⊔
      (((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H - H
        + ((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) - 1) * ϖ : ℝ) : Trop)

/-- The empty product. -/
lemma Tracks.one (ϖ H : ℝ) : Tracks ϖ H (1 : UTrop k) 1 where
  abs u v _ r hr := by
    rw [UTrop.val_one, tone] at hr
    by_cases h : u = v
    · subst h
      have : r = 0 := by simpa using hr.symm
      simp [this]
    · simp [h] at hr
  lower u v _ r hr := by
    rw [UTrop.val_one, tone] at hr
    by_cases h : u = v
    · subst h
      have : r = 0 := by simpa using hr.symm
      simp [this, tone]
    · simp [h] at hr
  upper u v _ := by
    by_cases h : u = v
    · subst h
      exact le_sup_of_le_left (by simp [tone])
    · simp [tone, h]

/-- A letter and its shift. -/
lemma tracks_shiftEntries {ϖ H : ℝ} (hϖ : 0 ≤ ϖ) (hH : 0 ≤ H) {X : UTrop k}
    (hX : EntryBound ϖ X) :
    Tracks ϖ H X (shiftEntries H X) where
  abs u v huv r hr := by
    rcases eq_or_lt_of_le huv with h | h
    · subst h
      rw [X.isUtri.diag] at hr
      have : r = 0 := by exact_mod_cast hr.symm
      simp [this]
    · have h1 := hX u v h r hr
      have hd := dist_ge_one h
      have h0 : 0 ≤ ϖ := le_trans (abs_nonneg r) h1
      nlinarith
  lower u v huv r hr := by
    rcases eq_or_lt_of_le huv with h | h
    · subst h
      rw [X.isUtri.diag] at hr
      have : r = 0 := by exact_mod_cast hr.symm
      rw [(shiftEntries H X).isUtri.diag]
      simp [this]
    · rw [shiftEntries_val_of_lt H X h, hr]
      simp [WithBot.coe_add]
  upper u v huv := by
    rcases eq_or_lt_of_le huv with h | h
    · subst h
      rw [(shiftEntries H X).isUtri.diag, X.isUtri.diag]
      exact le_sup_of_le_left (by simp)
    · rw [shiftEntries_val_of_lt H X h]
      by_cases hx : X.val u v = ⊥
      · simp only [hx, ite_true]
        refine le_sup_of_le_right ?_
        have hd := dist_ge_one h
        have : (0 : ℝ) ≤ (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H - H
            + ((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) - 1) * ϖ := by nlinarith
        exact_mod_cast this
      · simp only [hx, ite_false]
        exact le_sup_left

/-- A finite entry of a product of two matrices splits at a middle state. -/
lemma exists_split (A B : UTrop k) (u v : Fin k) (r : ℝ)
    (h : (A * B).val u v = (r : Trop)) :
    ∃ (w : Fin k) (a b : ℝ), u ≤ w ∧ w ≤ v ∧ A.val u w = (a : Trop) ∧
      B.val w v = (b : Trop) ∧ a + b = r := by
  rw [UTrop.val_mul, tmul] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin k)) ⟨u, mem_univ u⟩
    (fun w => A.val u w + B.val w v)
  rw [h] at hw
  obtain ⟨a, b, ha, hb, hab⟩ := WithBot.add_eq_coe.mp hw.symm
  refine ⟨w, a, b, ?_, ?_, ha.symm, hb.symm, hab⟩
  · by_contra hlt
    rw [A.isUtri.below u w (lt_of_not_ge hlt)] at ha
    exact WithBot.coe_ne_bot ha
  · by_contra hlt
    rw [B.isUtri.below w v (lt_of_not_ge hlt)] at hb
    exact WithBot.coe_ne_bot hb

private lemma sup_add_sup_le (a x : Trop) (α β b₁ b₂ b : ℝ) (h12 : b₁ + b₂ ≤ b)
    (ha : ∀ r : ℝ, a = (r : Trop) → r + α + b₂ ≤ b)
    (hx : ∀ s : ℝ, x = (s : Trop) → b₁ + s + β ≤ b) :
    (a + ((α : ℝ) : Trop)) ⊔ ((b₁ : ℝ) : Trop)
        + ((x + ((β : ℝ) : Trop)) ⊔ ((b₂ : ℝ) : Trop))
      ≤ (a + x + (((α + β : ℝ)) : Trop)) ⊔ ((b : ℝ) : Trop) := by
  induction a using WithBot.recBotCoe with
  | bot =>
    induction x using WithBot.recBotCoe with
    | bot =>
      simp only [WithBot.bot_add, bot_sup_eq]
      exact_mod_cast h12
    | coe s =>
      have h := hx s rfl
      simp only [WithBot.bot_add, bot_sup_eq]
      rw [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_add, WithBot.coe_le_coe]
      rcases max_cases (s + β) b₂ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  | coe r =>
    have h1 := ha r rfl
    induction x using WithBot.recBotCoe with
    | bot =>
      simp only [WithBot.bot_add, WithBot.add_bot, bot_sup_eq]
      rw [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_add, WithBot.coe_le_coe]
      rcases max_cases (r + α) b₁ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    | coe s =>
      have h2 := hx s rfl
      rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
        ← WithBot.coe_sup, ← WithBot.coe_sup, ← WithBot.coe_sup, ← WithBot.coe_add,
        WithBot.coe_le_coe]
      rcases max_cases (r + α) b₁ with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases max_cases (s + β) b₂ with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e']
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)

/-- The relation is closed under products. -/
lemma Tracks.mul {ϖ H : ℝ} (hϖ : 0 ≤ ϖ) (hH : 0 ≤ H) {A A' B B' : UTrop k}
    (hA : Tracks ϖ H A A') (hB : Tracks ϖ H B B') : Tracks ϖ H (A * B) (A' * B') where
  abs u v _ r hr := by
    obtain ⟨w, a, b, huw, hwv, ha, hb, rfl⟩ := exists_split A B u v r hr
    have h1 := hA.abs u w huw a ha
    have h2 := hB.abs w v hwv b hb
    have h3 := abs_add_le a b
    linarith
  lower u v _ r hr := by
    obtain ⟨w, a, b, huw, hwv, ha, hb, rfl⟩ := exists_split A B u v r hr
    have h1 := hA.lower u w huw a ha
    have h2 := hB.lower w v hwv b hb
    have h3 : A'.val u w + B'.val w v ≤ (A' * B').val u v :=
      Finset.le_sup (f := fun w => A'.val u w + B'.val w v) (mem_univ w)
    refine le_trans ?_ (le_trans (add_le_add h1 h2) h3)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    linarith
  upper u v _ := by
    rw [UTrop.val_mul A' B', tmul]
    refine Finset.sup_le fun w _ => ?_
    by_cases huw : u ≤ w
    swap
    · rw [A'.isUtri.below u w (lt_of_not_ge huw), WithBot.bot_add]
      exact bot_le
    by_cases hwv : w ≤ v
    swap
    · rw [B'.isUtri.below w v (lt_of_not_ge hwv), WithBot.add_bot]
      exact bot_le
    have h3 : A.val u w + B.val w v ≤ (A * B).val u v :=
      Finset.le_sup (f := fun w => A.val u w + B.val w v) (mem_univ w)
    have hd1 := dist_nonneg huw
    have hd2 := dist_nonneg hwv
    refine le_trans (add_le_add (hA.upper u w huw) (hB.upper w v hwv)) ?_
    refine le_trans (sup_add_sup_le _ _ _ _ _ _
      ((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H - H
        + ((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) - 1) * ϖ) ?_ ?_ ?_) ?_
    · nlinarith
    · intro r hr
      have h := (abs_le.mp (hA.abs u w huw r hr)).2
      nlinarith
    · intro s hs
      have h := (abs_le.mp (hB.abs w v hwv s hs)).2
      nlinarith
    · refine sup_le_sup_right ?_ _
      have e : ((((w : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H
            + (((v : ℕ) : ℝ) - ((w : ℕ) : ℝ)) * H)
          = (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H := by ring
      rw [e]
      exact add_le_add h3 le_rfl

/-- A product of letters and the product of their shifts. -/
lemma tracks_prod {ϖ H : ℝ} (hϖ : 0 ≤ ϖ) (hH : 0 ≤ H) :
    ∀ l : List (UTrop k), (∀ X ∈ l, EntryBound ϖ X) →
      Tracks ϖ H l.prod (l.map (shiftEntries H)).prod
  | [], _ => by simpa using Tracks.one ϖ H
  | X :: l, h => by
      rw [List.map_cons, List.prod_cons, List.prod_cons]
      exact Tracks.mul hϖ hH (tracks_shiftEntries hϖ hH (h X List.mem_cons_self))
        (tracks_prod hϖ hH l fun Y hY => h Y (List.mem_cons_of_mem _ hY))

/-- Decoding one entry above the diagonal from the relation. -/
lemma Tracks.decode {ϖ H : ℝ} (hϖ : 0 ≤ ϖ) (hH : 2 * ((k : ℝ) - 1) * ϖ < H)
    {A A' : UTrop k} (h : Tracks ϖ H A A') {u v : Fin k} (huv : u < v) :
    A.val u v = decodeEntry ϖ H k (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) (A'.val u v) := by
  have hd1 := dist_ge_one huv
  have hd2 := dist_le u v
  have hup := h.upper u v huv.le
  unfold decodeEntry
  by_cases hx : A.val u v = ⊥
  · rw [hx, WithBot.bot_add, bot_sup_eq] at hup
    rw [hx, ite_eq_right_of_eq_false]
    refine eq_false fun hc => ?_
    have h2 := le_trans hc (add_le_add hup le_rfl)
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at h2
    nlinarith
  · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hx
    have habs := abs_le.mp (h.abs u v huv.le r hr.symm)
    have hlo := h.lower u v huv.le r hr.symm
    rw [← hr, ← WithBot.coe_add, ← WithBot.coe_sup, max_eq_left (by nlinarith)] at hup
    have e : A'.val u v = ((r + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H : ℝ) : Trop) :=
      le_antisymm hup hlo
    rw [e, ← hr, ← WithBot.coe_add]
    have e2 : r + (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H
        + -((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * H) = r := by ring
    rw [e2, ite_eq_left_of_eq_true]
    refine eq_true (WithBot.coe_le_coe.mpr ?_)
    nlinarith

/-- **`lb:finite`, third claim, real form**: for letters whose finite entries
above the diagonal are bounded by `ϖ`, and `H > 2(k-1)ϖ`, every entry above
the diagonal of a product is decoded from the same entry of the product of the
shifted letters. -/
theorem shiftEntries_prod_entry {ϖ H : ℝ} (hϖ : 0 ≤ ϖ) (hH : 2 * ((k : ℝ) - 1) * ϖ < H)
    (l : List (UTrop k)) (hl : ∀ X ∈ l, EntryBound ϖ X) {u v : Fin k} (huv : u < v) :
    l.prod.val u v = decodeEntry ϖ H k (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ))
      ((l.map (shiftEntries H)).prod.val u v) := by
  have hk : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ k := Nat.one_le_of_lt v.isLt
    exact_mod_cast this
  exact (tracks_prod hϖ (by nlinarith) l hl).decode hϖ hH huv

/-- **`lb:finite`, third claim**: for all `X₁, …, Xₙ` whose finite entries are
integers of absolute value at most `ϖ`, and `u < v`, the entry
`(X₁ ⋯ Xₙ)[u,v]` is the decoding of `y = (φ(X₁) ⋯ φ(Xₙ))[u,v]`: it is
`y - (v-u)H` if this number is at least `-(k-1)ϖ`, and `-∞` otherwise, where
`H = 2kϖ + 1`. -/
theorem phi_prod_entry (ϖ : ℕ) (l : List (UTrop k)) (hl : ∀ X ∈ l, IntEntries ϖ X)
    {u v : Fin k} (huv : u < v) :
    l.prod.val u v = decodeEntry (ϖ : ℝ) (2 * (k : ℝ) * (ϖ : ℝ) + 1) k
      (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) ((l.map (phi ϖ)).prod.val u v) := by
  have hw : (0 : ℝ) ≤ (ϖ : ℝ) := Nat.cast_nonneg _
  exact shiftEntries_prod_entry hw (by nlinarith) l (fun X hX => (hl X hX).entryBound) huv

/-- **`lb:finite`, third claim, for words** over a finite alphabet `F`, in the
form of `product`: the word `x` is replaced letter by letter by `φ`. -/
theorem phi_product_entry (ϖ : ℕ) (F : Finset (UTrop k)) (hF : ∀ X ∈ F, IntEntries ϖ X)
    (x : Fin n → ↥F) {u v : Fin k} (huv : u < v) :
    (product F n x).val u v = decodeEntry (ϖ : ℝ) (2 * (k : ℝ) * (ϖ : ℝ) + 1) k
      (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ))
      ((List.ofFn fun i => phi ϖ (x i).val).prod.val u v) := by
  have h := phi_prod_entry ϖ (List.ofFn fun i => (x i).val)
    (fun X hX => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
      exact hF _ (x i).property) huv
  rw [List.map_ofFn] at h
  exact h

/-! ## Query complexity: the shifted alphabet is at least as hard -/

/-- Decoding of a whole matrix, entry by entry above the diagonal. -/
def decodeMat (ϖ H : ℝ) (Y : UTrop k) : UTrop k :=
  UTrop.mk (fun u v => if u = v then 0 else if v < u then ⊥ else
      decodeEntry ϖ H k (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) (Y.val u v))
    ⟨fun s => by simp, fun s t h => by simp [h, ne_of_gt h]⟩

/-- Decoding of the first row. -/
def decodeRow [NeZero k] (ϖ H : ℝ) (y : Fin k → Trop) : Fin k → Trop :=
  fun v => if v = 0 then 0 else
    decodeEntry ϖ H k (((v : ℕ) : ℝ) - (((0 : Fin k) : ℕ) : ℝ)) (y v)

/-- The whole product is the decoding of the product of the shifted letters. -/
theorem shiftEntries_prod_eq {ϖ H : ℝ} (hϖ : 0 ≤ ϖ) (hH : 2 * ((k : ℝ) - 1) * ϖ < H)
    (l : List (UTrop k)) (hl : ∀ X ∈ l, EntryBound ϖ X) :
    l.prod = decodeMat ϖ H (l.map (shiftEntries H)).prod := by
  apply UTrop.ext
  funext u v
  rcases lt_trichotomy u v with huv | huv | huv
  · rw [shiftEntries_prod_entry hϖ hH l hl huv]
    simp [decodeMat, ne_of_lt huv, not_lt_of_gt huv]
  · subst huv
    rw [l.prod.isUtri.diag]
    simp [decodeMat]
  · rw [l.prod.isUtri.below u v huv]
    simp [decodeMat, huv, ne_of_gt huv]

/-- The first row of the product is the decoding of the first row of the
product of the shifted letters. -/
theorem shiftEntries_prod_row [NeZero k] {ϖ H : ℝ} (hϖ : 0 ≤ ϖ)
    (hH : 2 * ((k : ℝ) - 1) * ϖ < H)
    (l : List (UTrop k)) (hl : ∀ X ∈ l, EntryBound ϖ X) :
    l.prod.val 0 = decodeRow ϖ H ((l.map (shiftEntries H)).prod.val 0) := by
  funext v
  by_cases hv : v = 0
  · subst hv
    rw [l.prod.isUtri.diag]
    simp [decodeRow]
  · have h0 : (0 : Fin k) < v := (Fin.pos_iff_ne_zero' v).mpr hv
    rw [shiftEntries_prod_entry hϖ hH l hl h0]
    simp [decodeRow, hv]

/-- The general comparison: if an output `out` of the product over `F` is a
function of an output `out'` of the product of the shifted letters, then `out`
of the product over `F` needs no more queries than `out'` of the product over
the shifted alphabet. -/
theorem qQuery_le_shiftEntries {O O' : Type} [DecidableEq O] [DecidableEq O'] [Nonempty O']
    {ϖ H ε : ℝ} (hε : 0 ≤ ε) (hH : ϖ < H)
    (F : Finset (UTrop k)) (hF : ∀ X ∈ F, EntryBound ϖ X) (n : ℕ)
    (out : UTrop k → O) (out' : UTrop k → O') (D : O' → O)
    (hD : ∀ l : List (UTrop k), (∀ X ∈ l, X ∈ F) →
      out l.prod = D (out' (l.map (shiftEntries H)).prod)) :
    qQuery (fun x => out (product F n x)) ε ≤
      qQuery (fun x => out' (product (F.image (shiftEntries H)) n x)) ε := by
  let e₀ : ↥F → ↥(F.image (shiftEntries H)) :=
    fun X => ⟨shiftEntries H X.val, mem_image_of_mem _ X.property⟩
  have hbij : Function.Bijective e₀ := by
    constructor
    · intro X Y h
      exact Subtype.ext (shiftEntries_injOn hH (Set.mem_ofPred.mpr (hF _ X.property))
        (Set.mem_ofPred.mpr (hF _ Y.property)) (congrArg Subtype.val h))
    · rintro ⟨Y, hY⟩
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
      exact ⟨⟨X, hX⟩, rfl⟩
  let e : ↥F ≃ ↥(F.image (shiftEntries H)) := Equiv.ofBijective e₀ hbij
  let g : (Fin n → ↥F) → O' := fun x => out' (product (F.image (shiftEntries H)) n fun i => e (x i))
  have hfg : (fun x : Fin n → ↥F => out (product F n x)) = fun x => D (g x) := by
    funext x
    have h := hD (List.ofFn fun i => (x i).val) (fun X hX => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
      exact (x i).property)
    rw [List.map_ofFn] at h
    exact h
  have hne1 : (QueryCounts (X := Fin n → ↥F) id g ε).Nonempty :=
    queryCounts_nonempty (fun _ _ h => congrArg g h) hε
  have hne2 : (QueryCounts (fun (x : Fin n → ↥F) i => e (x i)) g ε).Nonempty :=
    queryCounts_nonempty (fun x y h => by
      have : x = y := by
        funext i
        exact e.injective (congrFun h i)
      rw [this]) hε
  have hne3 : (QueryCounts (X := Fin n → ↥(F.image (shiftEntries H))) id
      (fun x => out' (product (F.image (shiftEntries H)) n x)) ε).Nonempty :=
    queryCounts_nonempty
      (fun _ _ h => congrArg (fun x => out' (product (F.image (shiftEntries H)) n x)) h) hε
  have h1 : qQueryOn (X := Fin n → ↥F) id (fun x => D (g x)) ε ≤ qQueryOn id g ε :=
    qQueryOn_postcomp_le D hne1
  have h2 := qQueryOn_relabel_le e.symm (fun (x : Fin n → ↥F) i => e (x i)) g hne2
  have hid : (fun (x : Fin n → ↥F) i => e.symm (e (x i))) = id := by
    funext x i
    simp
  rw [hid] at h2
  have h3 := qQueryOn_comp_read_le_qQuery (fun (x : Fin n → ↥F) i => e (x i))
    (fun x => out' (product (F.image (shiftEntries H)) n x)) hne3
  rw [qQuery, hfg]
  exact h1.trans (h2.trans h3)

/-- Every finite alphabet has a real bound on its finite entries. -/
lemma exists_entryBound (F : Finset (UTrop k)) :
    ∃ ϖ : ℝ, 0 ≤ ϖ ∧ ∀ X ∈ F, EntryBound ϖ X := by
  refine ⟨∑ X ∈ F, ∑ u : Fin k, ∑ v : Fin k, |(X.val u v).unbotD 0|,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro X hX u v _ r hr
  have h1 : |r| = |(X.val u v).unbotD 0| := by rw [hr]; rfl
  rw [h1]
  refine le_trans ?_ (Finset.single_le_sum (f := fun X : UTrop k =>
    ∑ u : Fin k, ∑ v : Fin k, |(X.val u v).unbotD 0|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hX)
  refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin k =>
    ∑ v : Fin k, |(X.val u v).unbotD 0|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u))
  exact Finset.single_le_sum (f := fun v : Fin k => |(X.val u v).unbotD 0|)
    (fun _ _ => abs_nonneg _) (mem_univ v)

/-- All entries of `Y` above the diagonal are finite and nonnegative. -/
def NonnegEntries (Y : UTrop k) : Prop :=
  ∀ u v : Fin k, u < v → ∃ r : ℝ, 0 ≤ r ∧ Y.val u v = (r : Trop)

/-- All entries of `Y` above the diagonal are nonnegative integers. -/
def NonnegIntEntries (Y : UTrop k) : Prop :=
  ∀ u v : Fin k, u < v → ∃ z : ℤ, 0 ≤ z ∧ Y.val u v = (((z : ℤ) : ℝ) : Trop)

/-- **Replacing an alphabet by one with finite nonnegative entries.**  For every
finite alphabet `F` there is an alphabet `F'` with the same number of letters,
all of whose entries above the diagonal are finite and nonnegative, such that
the product over `F'`, and its first row, need at least as many queries as
over `F`. -/
theorem exists_nonneg_alphabet (F : Finset (UTrop k)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ F' : Finset (UTrop k), F'.card = F.card ∧ (∀ Y ∈ F', NonnegEntries Y) ∧
      qQuery (product F n) ε ≤ qQuery (product F' n) ε ∧
      ∀ [NeZero k], qQuery (fun x => (product F n x).val 0) ε ≤
        qQuery (fun x => (product F' n x).val 0) ε := by
  obtain ⟨ϖ, hϖ, hF⟩ := exists_entryBound F
  have hk : ∀ u : Fin k, (1 : ℝ) ≤ (k : ℝ) := fun u => by
    have : 1 ≤ k := Nat.one_le_of_lt u.isLt
    exact_mod_cast this
  let H : ℝ := 2 * (k : ℝ) * ϖ + 1
  have hH1 : 2 * ((k : ℝ) - 1) * ϖ < H := by
    change 2 * ((k : ℝ) - 1) * ϖ < 2 * (k : ℝ) * ϖ + 1
    nlinarith
  have hl : ∀ l : List (UTrop k), (∀ X ∈ l, X ∈ F) → ∀ X ∈ l, EntryBound ϖ X :=
    fun l h X hX => hF X (h X hX)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨F, rfl, fun Y _ u => u.elim0, le_rfl, ?_⟩
    intro h
    exact absurd rfl (NeZero.ne 0)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hH2 : ϖ < H := by
    change ϖ < 2 * (k : ℝ) * ϖ + 1
    nlinarith
  refine ⟨F.image (shiftEntries H), ?_, ?_, ?_, ?_⟩
  · refine Finset.card_image_of_injOn fun X hX Y hY h => ?_
    exact shiftEntries_injOn hH2 (Set.mem_ofPred.mpr (hF X hX)) (Set.mem_ofPred.mpr (hF Y hY)) h
  · intro Y hY u v huv
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
    exact shiftEntries_nonneg hH2.le (hF X hX) huv
  · exact qQuery_le_shiftEntries hε hH2 F hF n id id (decodeMat ϖ H)
      fun l h => shiftEntries_prod_eq hϖ hH1 l (hl l h)
  · intro _
    exact qQuery_le_shiftEntries hε hH2 F hF n (fun M => M.val 0) (fun M => M.val 0) (decodeRow ϖ H)
      fun l h => shiftEntries_prod_row hϖ hH1 l (hl l h)

/-- **Replacing an integer alphabet by one with nonnegative integer entries.**
The same as `exists_nonneg_alphabet` for an alphabet whose finite entries are
integers of absolute value at most `ϖ`: the new alphabet is the image of `φ`,
and its entries above the diagonal are nonnegative integers. -/
theorem exists_nonneg_int_alphabet (ϖ : ℕ) (F : Finset (UTrop k))
    (hF : ∀ X ∈ F, IntEntries ϖ X) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (F.image (phi ϖ)).card = F.card ∧ (∀ Y ∈ F.image (phi ϖ), NonnegIntEntries Y) ∧
      qQuery (product F n) ε ≤ qQuery (product (F.image (phi ϖ)) n) ε ∧
      ∀ [NeZero k], qQuery (fun x => (product F n x).val 0) ε ≤
        qQuery (fun x => (product (F.image (phi ϖ)) n x).val 0) ε := by
  have hw : (0 : ℝ) ≤ (ϖ : ℝ) := Nat.cast_nonneg _
  have hF' : ∀ X ∈ F, EntryBound (ϖ : ℝ) X := fun X hX => (hF X hX).entryBound
  have hH1 : 2 * ((k : ℝ) - 1) * (ϖ : ℝ) < 2 * (k : ℝ) * (ϖ : ℝ) + 1 := by nlinarith
  have hl : ∀ l : List (UTrop k), (∀ X ∈ l, X ∈ F) →
      ∀ X ∈ l, EntryBound (ϖ : ℝ) X :=
    fun l h X hX => hF' X (h X hX)
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn fun X hX Y hY h =>
      phi_injOn ϖ (Set.mem_ofPred.mpr (hF X hX)) (Set.mem_ofPred.mpr (hF Y hY)) h
  · intro Y hY u v huv
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
    obtain ⟨z, hz, hz0, -⟩ := phi_entries (hF X hX) huv
    exact ⟨z, hz0, hz⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨?_, by intro h; exact absurd rfl (NeZero.ne 0)⟩
    have e : F.image (phi ϖ) = F := by
      ext X
      have hX : ∀ Y : UTrop 0, phi ϖ Y = Y := fun Y => UTrop.ext (funext fun u => u.elim0)
      simp [hX]
    rw [e]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hH2 : (ϖ : ℝ) < 2 * (k : ℝ) * (ϖ : ℝ) + 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · exact qQuery_le_shiftEntries hε hH2 F hF' n id id (decodeMat _ _)
      fun l h => shiftEntries_prod_eq hw hH1 l (hl l h)
  · intro _
    exact qQuery_le_shiftEntries hε hH2 F hF' n (fun M => M.val 0) (fun M => M.val 0)
      (decodeRow _ _)
      fun l h => shiftEntries_prod_row hw hH1 l (hl l h)

/-- The first-to-last entry of the product over an integer alphabet needs no
more queries than the same entry over the image of `φ`. -/
theorem corner_le_phi [NeZero k] (ϖ : ℕ) (F : Finset (UTrop k))
    (hF : ∀ X ∈ F, IntEntries ϖ X) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    qQuery (fun x => (product F n x).val 0 ⊤) ε ≤
      qQuery (fun x => (product (F.image (phi ϖ)) n x).val 0 ⊤) ε := by
  have hw : (0 : ℝ) ≤ (ϖ : ℝ) := Nat.cast_nonneg _
  have hF' : ∀ X ∈ F, EntryBound (ϖ : ℝ) X := fun X hX => (hF X hX).entryBound
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast NeZero.one_le (n := k)
  have hH1 : 2 * ((k : ℝ) - 1) * (ϖ : ℝ) < 2 * (k : ℝ) * (ϖ : ℝ) + 1 := by nlinarith
  have hH2 : (ϖ : ℝ) < 2 * (k : ℝ) * (ϖ : ℝ) + 1 := by nlinarith
  have hl : ∀ l : List (UTrop k), (∀ X ∈ l, X ∈ F) →
      ∀ X ∈ l, EntryBound (ϖ : ℝ) X :=
    fun l h X hX => hF' X (h X hX)
  by_cases h0 : (0 : Fin k) < ⊤
  · exact qQuery_le_shiftEntries hε hH2 F hF' n (fun M => M.val 0 ⊤) (fun M => M.val 0 ⊤)
      (decodeEntry (ϖ : ℝ) (2 * (k : ℝ) * (ϖ : ℝ) + 1) k
        ((((⊤ : Fin k) : ℕ) : ℝ) - (((0 : Fin k) : ℕ) : ℝ)))
      fun l h => shiftEntries_prod_entry hw hH1 l (hl l h) h0
  · have e : (⊤ : Fin k) = 0 := le_antisymm (not_lt.mp h0) (Fin.le_def.mpr (Nat.zero_le _))
    refine qQuery_le_shiftEntries hε hH2 F hF' n (fun M => M.val 0 ⊤) (fun M => M.val 0 ⊤)
      (fun _ => 0) fun l h => ?_
    rw [e]
    exact l.prod.isUtri.diag 0

/-- A finite alphabet whose finite entries are integers has a bound on their
absolute values. -/
lemma exists_intEntries (F : Finset (UTrop k)) (hF : ∀ X ∈ F, Integral X) :
    ∃ ϖ : ℕ, ∀ X ∈ F, IntEntries ϖ X := by
  refine ⟨⌈∑ X ∈ F, ∑ u : Fin k, ∑ v : Fin k, |(X.val u v).unbotD 0|⌉₊, ?_⟩
  intro X hX u v r hr
  rcases hF X hX u v with h | ⟨z, hz⟩
  · rw [h] at hr
    exact absurd hr WithBot.bot_ne_coe
  have hrz : r = z := (WithBot.coe_injective (hz.symm.trans hr)).symm
  refine ⟨z, hrz, ?_⟩
  have h1 : |r| = |(X.val u v).unbotD 0| := by rw [hr]; rfl
  have h2 : |r| ≤ ∑ X ∈ F, ∑ u : Fin k, ∑ v : Fin k, |(X.val u v).unbotD 0| := by
    rw [h1]
    refine le_trans ?_ (Finset.single_le_sum (f := fun X : UTrop k =>
      ∑ u : Fin k, ∑ v : Fin k, |(X.val u v).unbotD 0|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hX)
    refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin k =>
      ∑ v : Fin k, |(X.val u v).unbotD 0|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u))
    exact Finset.single_le_sum (f := fun v : Fin k => |(X.val u v).unbotD 0|)
      (fun _ _ => abs_nonneg _) (mem_univ v)
  have h3 := h2.trans (Nat.le_ceil _)
  rw [hrz] at h3
  exact_mod_cast h3

/-! ## The lower bounds for alphabets with nonnegative integer entries -/

/-- **`weighted_lower_bounds` for nonnegative integer entries**: both weighted
lower bounds hold, with the same constants and the same bound `3k` on the
number of letters, for alphabets all of whose entries above the diagonal are
nonnegative integers. -/
theorem weighted_lower_bounds_nonneg :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
      (∀ k n : ℕ, k₀ ≤ k → k ^ 3 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ Y ∈ F, NonnegIntEntries Y) ∧
          c * √((n : ℝ) * k ^ 3) * (2 : ℝ) ^ (c * gain 3 k n) ≤
            (qQuery (product F n) (1 / 3) : ℝ)) ∧
      (∀ (k n : ℕ) [NeZero k], k₀ ≤ k → k ^ 2 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ Y ∈ F, NonnegIntEntries Y) ∧
          c * √((n : ℝ) * k ^ 2) * (2 : ℝ) ^ (c * gain 2 k n) ≤
            (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ)) := by
  obtain ⟨c, k₀, hc, hf, hr⟩ := weighted_lower_bounds
  refine ⟨c, k₀, hc, ?_, ?_⟩
  · intro k n hk hn
    obtain ⟨F, hF, hi, hq⟩ := hf k n hk hn
    obtain ⟨ϖ, hϖ⟩ := exists_intEntries F hi
    obtain ⟨hc', hnn, hfull, -⟩ := exists_nonneg_int_alphabet ϖ F hϖ n (ε := 1 / 3) (by norm_num)
    exact ⟨_, hc'.le.trans hF, hnn, hq.trans (Nat.cast_le.mpr hfull)⟩
  · intro k n _ hk hn
    obtain ⟨F, hF, hi, hq⟩ := hr k n hk hn
    obtain ⟨ϖ, hϖ⟩ := exists_intEntries F hi
    obtain ⟨hc', hnn, -, hrow⟩ := exists_nonneg_int_alphabet ϖ F hϖ n (ε := 1 / 3) (by norm_num)
    exact ⟨_, hc'.le.trans hF, hnn, hq.trans (Nat.cast_le.mpr hrow)⟩

/-- **`weighted_corner_lower` for nonnegative integer entries.** -/
theorem weighted_corner_lower_nonneg :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ (k n : ℕ) [NeZero k], k₀ ≤ k → k ≤ n →
      ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ Y ∈ F, NonnegIntEntries Y) ∧
        c * √((n : ℝ) * k) * (2 : ℝ) ^ (c * gain 1 k n) ≤
          (qQuery (fun x => (product F n x).val 0 ⊤) (1 / 3) : ℝ) := by
  obtain ⟨c, k₀, hc, h⟩ := weighted_corner_lower
  refine ⟨c, k₀, hc, ?_⟩
  intro k n _ hk hn
  obtain ⟨F, hF, hi, hq⟩ := h k n hk hn
  obtain ⟨ϖ, hϖ⟩ := exists_intEntries F hi
  obtain ⟨hc', hnn, -, -⟩ := exists_nonneg_int_alphabet ϖ F hϖ n (ε := 1 / 3) (by norm_num)
  exact ⟨_, hc'.le.trans hF, hnn,
    hq.trans (Nat.cast_le.mpr (corner_le_phi ϖ F hϖ n (by norm_num)))⟩

/-- **`all_lengths_lower` for nonnegative integer entries.** -/
theorem all_lengths_lower_nonneg (hk : 12 ≤ k) (hn : 8 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ Y ∈ F, NonnegIntEntries Y) ∧
      min (n : ℝ) (√((n : ℝ) * k ^ 3)) / 1000000 ≤
        (qQuery (product F n) (1 / 3) : ℝ) := by
  obtain ⟨F, hF, hi, hq⟩ := all_lengths_lower hk hn
  obtain ⟨ϖ, hϖ⟩ := exists_intEntries F hi
  obtain ⟨hc', hnn, hfull, -⟩ := exists_nonneg_int_alphabet ϖ F hϖ n (ε := 1 / 3) (by norm_num)
  exact ⟨_, hc'.le.trans hF, hnn, hq.trans (Nat.cast_le.mpr hfull)⟩

/-- **`all_lengths_row_lower` for nonnegative integer entries.** -/
theorem all_lengths_row_lower_nonneg [NeZero k] (hk : 12 ≤ k) (hn : 8 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ Y ∈ F, NonnegIntEntries Y) ∧
      min (n : ℝ) (√((n : ℝ) * k ^ 2)) / 100000 ≤
        (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ) := by
  obtain ⟨F, hF, hi, hq⟩ := all_lengths_row_lower hk hn
  obtain ⟨ϖ, hϖ⟩ := exists_intEntries F hi
  obtain ⟨hc', hnn, -, hrow⟩ := exists_nonneg_int_alphabet ϖ F hϖ n (ε := 1 / 3) (by norm_num)
  exact ⟨_, hc'.le.trans hF, hnn, hq.trans (Nat.cast_le.mpr hrow)⟩

end MonoidProduct.Tropical.LongProduct
