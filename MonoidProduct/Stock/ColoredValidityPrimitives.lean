import MonoidProduct.Stock.ColoredSummary
import MonoidProduct.Stock.ColoredPrimaryDefs
import QuantumQueryComplexity.HasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact low-cost extrema data for label validity

These are exact adversary duals for the Boolean verifiers, not error-prone
verification calls in the recursive algorithm. Empty queried sets are handled
without queries, and all costs are governed by the physical subset size.
-/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- Combining two heterogeneous exact outputs costs twice the sum of costs.
Injective sum recoding does not add a postcomposition penalty. -/
theorem hasDual_pair {I S A B : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [DecidableEq A] [DecidableEq B]
    {f : (I → S) → A} {g : (I → S) → B} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : HasDual f a) (hg : HasDual g b) :
    HasDual (fun x => (f x, g x)) (2 * (a + b)) := by
  have hf' : HasDual (fun x => (Sum.inl (f x) : A ⊕ B)) a :=
    hf.ofKer (fun _ _ => by simp)
  have hg' : HasDual (fun x => (Sum.inr (g x) : A ⊕ B)) b :=
    hg.ofKer (fun _ _ => by simp)
  exact (HasDual.combine₂ Prod.mk ha hb hf' hg').ofKer (fun _ _ => by simp)

/-- Maximum score on a known physical subset, with bottom for the empty set. -/
noncomputable def subsetMaximum {A : Type} [LinearOrder A] [OrderBot A]
    (score : CRecord V → A) (S : Finset (Fin n)) (x : CWord n V) : A :=
  if hS : S.Nonempty then
    letI : Nonempty S := hS.to_subtype
    maxFun (fun i : S => score (x i))
  else ⊥

/-- Every score of a queried record is below the subset maximum. -/
theorem score_le_subsetMaximum {A : Type} [LinearOrder A] [OrderBot A]
    (score : CRecord V → A) (S : Finset (Fin n)) (x : CWord n V) {i : Fin n} (hi : i ∈ S) :
    score (x i) ≤ subsetMaximum score S x := by
  have hS : S.Nonempty := ⟨i, hi⟩
  letI : Nonempty S := hS.to_subtype
  rw [subsetMaximum, dif_pos hS]
  exact le_maxFun (fun j : S => score (x j)) (⟨i, hi⟩ : S)

/-- A nonempty queried subset has an actual record attaining its maximum. -/
theorem subsetMaximum_attained {A : Type} [LinearOrder A] [OrderBot A]
    (score : CRecord V → A) (S : Finset (Fin n)) (x : CWord n V) (hS : S.Nonempty) :
    ∃ i ∈ S, subsetMaximum score S x = score (x i) := by
  letI : Nonempty S := hS.to_subtype
  rw [subsetMaximum, dif_pos hS]
  obtain ⟨i, hi⟩ := exists_eq_maxFun (fun i : S => score (x i))
  exact ⟨i, i.property, hi.symm⟩

/-- Exact subset extrema have physical-query dual cost at most `24 sqrt(|S|)`. -/
theorem hasDual_subsetMaximum {A : Type} [Fintype A] [LinearOrder A] [OrderBot A]
    (score : CRecord V → A) (S : Finset (Fin n)) :
    HasDual (subsetMaximum score S) (24 * Real.sqrt (S.card : ℝ)) := by
  classical
  by_cases hS : S.Nonempty
  · letI : Nonempty S := hS.to_subtype
    have h := hasDual_maxMap_block (ι := Fin n) (σ := CRecord V)
      (e := fun i : S => (i : Fin n)) Subtype.val_injective score
    have h' : HasDual (fun x : CWord n V => maxFun (fun i : S => score (x i)))
        (24 * Real.sqrt (S.card : ℝ)) := by simpa only [Fintype.card_coe] using h
    exact h'.ofEq (fun x => by simp [subsetMaximum, hS])
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    have h := hasDual_const (f := fun _ : CWord n V => (⊥ : A)) (fun _ _ => rfl)
    simpa only [Finset.card_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero] using
      h.ofEq (fun x => by simp [subsetMaximum])

/-- Exact red-minimum and blue-maximum score data, allowing absent colors. -/
noncomputable def extremaData (S : Finset (Fin n)) (x : CWord n V) :
    OrderDual (WithTop V) × WithBot V :=
  (subsetMaximum redMinimumScore S x, subsetMaximum blueMaximumScore S x)

/-- Both extrema are available in one exact dual at uniform physical subset cost. -/
theorem hasDual_extremaData (S : Finset (Fin n)) :
    HasDual (extremaData (V := V) S) (96 * Real.sqrt (S.card : ℝ)) := by
  have h := hasDual_pair (by positivity) (by positivity)
    (hasDual_subsetMaximum (V := V) redMinimumScore S)
    (hasDual_subsetMaximum (V := V) blueMaximumScore S)
  convert h using 1 <;> first | rfl | ring

/-- A red-minimum score is finite exactly when a red record is present;
its finite value is no greater than every red value in the subset. -/
theorem redMinimum_finite (S : Finset (Fin n)) (x : CWord n V)
    {i : Fin n} {a : V} (hi : i ∈ S) (ha : x i = .red a) :
    ∃ j ∈ S, ∃ b : V, x j = .red b ∧
      subsetMaximum redMinimumScore S x = OrderDual.toDual (b : WithTop V) ∧ b ≤ a := by
  obtain ⟨j, hj, he⟩ := subsetMaximum_attained redMinimumScore S x ⟨i, hi⟩
  have hl := score_le_subsetMaximum redMinimumScore S x hi
  rw [ha, he] at hl
  cases hxj : x j with
  | idle => simp [redMinimumScore, hxj] at hl
  | red b =>
      refine ⟨j, hj, b, hxj, ?_, ?_⟩
      · simpa [hxj, redMinimumScore] using he
      · simpa [redMinimumScore, hxj] using hl
  | blue b => simp [redMinimumScore, hxj] at hl

/-- A blue-maximum score is finite exactly when a blue record is present;
its finite value is no smaller than every blue value in the subset. -/
theorem blueMaximum_finite (S : Finset (Fin n)) (x : CWord n V)
    {i : Fin n} {a : V} (hi : i ∈ S) (ha : x i = .blue a) :
    ∃ j ∈ S, ∃ b : V, x j = .blue b ∧
      subsetMaximum blueMaximumScore S x = (b : WithBot V) ∧ a ≤ b := by
  obtain ⟨j, hj, he⟩ := subsetMaximum_attained blueMaximumScore S x ⟨i, hi⟩
  have hl := score_le_subsetMaximum blueMaximumScore S x hi
  rw [ha, he] at hl
  cases hxj : x j with
  | idle => simp [blueMaximumScore, hxj] at hl
  | blue b =>
      refine ⟨j, hj, b, hxj, ?_, ?_⟩
      · simpa [hxj, blueMaximumScore] using he
      · simpa [blueMaximumScore, hxj] using hl
  | red b => simp [blueMaximumScore, hxj] at hl

/-- Two inputs with identical extrema data have identical compatibility. -/
theorem compatible_determined (S : Finset (Fin n)) (x y : CWord n V)
    (he : extremaData S x = extremaData S y) : Compatible x S ↔ Compatible y S := by
  suffices h : ∀ a b : CWord n V, extremaData S a = extremaData S b → Compatible a S → Compatible b S from
    ⟨h x y he, h y x he.symm⟩
  intro a b hab hca i hi j hj u v hri hbj
  obtain ⟨kr, hkr, ar, hkar, her, hru⟩ := redMinimum_finite S b hi hri
  obtain ⟨kb, hkb, ab, hkab, heb, hvb⟩ := blueMaximum_finite S b hj hbj
  have hS : S.Nonempty := ⟨i, hi⟩
  obtain ⟨ir, hir, hmr⟩ := subsetMaximum_attained redMinimumScore S a hS
  obtain ⟨ib, hib, hmb⟩ := subsetMaximum_attained blueMaximumScore S a hS
  have hred := congrArg Prod.fst hab
  have hblue := congrArg Prod.snd hab
  change subsetMaximum redMinimumScore S a = subsetMaximum redMinimumScore S b at hred
  change subsetMaximum blueMaximumScore S a = subsetMaximum blueMaximumScore S b at hblue
  rw [hmr, her] at hred
  rw [hmb, heb] at hblue
  have har : a ir = .red ar := by
    cases h : a ir with
    | idle =>
        rw [h] at hred
        change (⊤ : WithTop V) = (ar : WithTop V) at hred
        exact (WithTop.top_ne_coe hred).elim
    | red z =>
        rw [h] at hred
        change (z : WithTop V) = (ar : WithTop V) at hred
        exact congrArg CRecord.red (WithTop.coe_injective hred)
    | blue z =>
        rw [h] at hred
        change (⊤ : WithTop V) = (ar : WithTop V) at hred
        exact (WithTop.top_ne_coe hred).elim
  have hab' : a ib = .blue ab := by
    cases h : a ib <;> simp_all [blueMaximumScore]
  exact hvb.trans ((hca ir hir ib hib ar ab har hab').trans hru)

/-- Boolean compatibility, with its classical finite decision procedure. -/
noncomputable def compatibleBool (S : Finset (Fin n)) (x : CWord n V) : Bool := by
  classical
  exact decide (Compatible x S)

/-- Compatibility of any known subset has an exact Boolean dual at
`192 sqrt(|S|)`, independent of alphabet size and price precision. -/
theorem hasDual_compatible (S : Finset (Fin n)) :
    HasDual (compatibleBool (V := V) S) (192 * Real.sqrt (S.card : ℝ)) := by
  classical
  have h := (hasDual_extremaData (V := V) S).postcomp_of_determined
    (by positivity) (g := compatibleBool S)
    (fun x y hxy => by simp only [compatibleBool, Bool.decide_congr (compatible_determined S x y hxy)])
  convert h using 1 <;> first | rfl | ring

/-- A finite red-minimum score identifies precisely that red record. -/
theorem red_score_eq_iff (z : CRecord V) (a : V) :
    redMinimumScore z = OrderDual.toDual (a : WithTop V) ↔ z = .red a := by
  cases z with
  | idle => change ((⊤ : WithTop V) = (a : WithTop V)) ↔ _; simp
  | red b => change ((b : WithTop V) = (a : WithTop V)) ↔ _; simp
  | blue b => change ((⊤ : WithTop V) = (a : WithTop V)) ↔ _; simp

/-- A finite blue-maximum score identifies precisely that blue record. -/
theorem blue_score_eq_iff (z : CRecord V) (a : V) :
    blueMaximumScore z = (a : WithBot V) ↔ z = .blue a := by
  cases z <;> simp [blueMaximumScore]

/-- Equal extrema determine whether a red value lies strictly below a supplied value. -/
theorem red_below_determined (S : Finset (Fin n)) (x y : CWord n V)
    (he : extremaData S x = extremaData S y) (b : V) :
    (∃ i ∈ S, ∃ a, x i = .red a ∧ a < b) ↔
      (∃ i ∈ S, ∃ a, y i = .red a ∧ a < b) := by
  suffices h : ∀ x y : CWord n V, extremaData S x = extremaData S y →
      (∃ i ∈ S, ∃ a, x i = .red a ∧ a < b) → (∃ i ∈ S, ∃ a, y i = .red a ∧ a < b) from
    ⟨h x y he, h y x he.symm⟩
  intro x y he
  rintro ⟨i, hi, a, ha, hab⟩
  obtain ⟨j, hj, m, hm, hmax, hma⟩ := redMinimum_finite S x hi ha
  obtain ⟨k, hk, hkmax⟩ := subsetMaximum_attained redMinimumScore S y ⟨i, hi⟩
  have hemax := congrArg Prod.fst he
  change subsetMaximum redMinimumScore S x = subsetMaximum redMinimumScore S y at hemax
  have hscore : redMinimumScore (y k) = OrderDual.toDual (m : WithTop V) :=
    hkmax.symm.trans (hemax.symm.trans hmax)
  exact ⟨k, hk, m, (red_score_eq_iff _ _).mp hscore, hma.trans_lt hab⟩

/-- Equal extrema determine whether a blue value lies strictly above a supplied value. -/
theorem blue_above_determined (S : Finset (Fin n)) (x y : CWord n V)
    (he : extremaData S x = extremaData S y) (a : V) :
    (∃ i ∈ S, ∃ b, x i = .blue b ∧ a < b) ↔
      (∃ i ∈ S, ∃ b, y i = .blue b ∧ a < b) := by
  suffices h : ∀ x y : CWord n V, extremaData S x = extremaData S y →
      (∃ i ∈ S, ∃ b, x i = .blue b ∧ a < b) → (∃ i ∈ S, ∃ b, y i = .blue b ∧ a < b) from
    ⟨h x y he, h y x he.symm⟩
  intro x y he
  rintro ⟨i, hi, b, hb, hab⟩
  obtain ⟨j, hj, m, hm, hmax, hbm⟩ := blueMaximum_finite S x hi hb
  obtain ⟨k, hk, hkmax⟩ := subsetMaximum_attained blueMaximumScore S y ⟨i, hi⟩
  have hemax := congrArg Prod.snd he
  change subsetMaximum blueMaximumScore S x = subsetMaximum blueMaximumScore S y at hemax
  have hscore : blueMaximumScore (y k) = (m : WithBot V) :=
    hkmax.symm.trans (hemax.symm.trans hmax)
  exact ⟨k, hk, m, (blue_score_eq_iff _ _).mp hscore, hab.trans_le hbm⟩

end MonoidProduct.ColoredInversion
