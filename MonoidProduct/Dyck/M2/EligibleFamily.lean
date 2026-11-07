import MonoidProduct.Dyck.M2.BoundaryFamily
import MonoidProduct.Dyck.M2.EligibleSeparatorDefs
import MonoidProduct.Dyck.M2.ScalarEligible

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Finite eligible-existence families on the original physical query coordinates -/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- Physical eligible-reset count in the public recursive window. -/
noncomputable abbrev localResetCount {n : ℕ} (x : M2Word n) (J : Window) (S : Finset ℕ) : ℕ :=
  eligibleResetCount (extendWord x) J S

/-- Physical active-eligible count in the public recursive window. -/
abbrev localActiveCount {n : ℕ} (x : M2Word n) (J : Window) (S : Finset ℕ) : ℕ :=
  activeEligibleCount (extendWord x) J S

/-- Local sentinel outgoing-gap volume in the original physical coordinates. -/
noncomputable abbrev localVolume {n : ℕ} (x : M2Word n) (J : Window) (S : Finset ℕ) : ℕ :=
  eligibleVolume (extendWord x) J S

/-- The local eligible-existence predicate is true exactly when an eligible reset exists. -/
noncomputable def eligiblePredicate {n : ℕ} (J : Window) (S : Finset ℕ) (x : M2Word n) : Bool :=
  decide (0 < localResetCount x J S)

/-- Positive eligible-existence is exactly positive reset count. -/
@[simp] theorem eligiblePredicate_true {n : ℕ} {J : Window} {S : Finset ℕ} {x : M2Word n} :
    eligiblePredicate J S x = true ↔ 0 < localResetCount x J S := by simp [eligiblePredicate]

/-- Negative eligible-existence is exactly zero reset count. -/
@[simp] theorem eligiblePredicate_false {n : ℕ} {J : Window} {S : Finset ℕ} {x : M2Word n} :
    eligiblePredicate J S x = false ↔ localResetCount x J S = 0 := by simp [eligiblePredicate]

/-- Exact physical validity of a retained-endpoint opposite-sign separator. -/
def EligibleSplitValid {n : ℕ} (x : M2Word n) (J : Window) (S : Finset ℕ)
    (i j : Fin n) : Prop :=
  i.val ∈ eligible J S ∧ j.val ∈ J.positions ∧
    ConsecutiveActive (extendWord x) i.val j.val ∧ x i ≠ x j

/-- Exact local validity of the operational eligible-separator output alphabet. -/
noncomputable def EligibleLabel.LocalValid {n : ℕ} (J : Window) (S : Finset ℕ) (M : ℕ)
    (x : M2Word n) : EligibleLabel n → Prop
  | .pair i j b => i.val ∈ eligible J S ∧ j.val ∈ J.positions ∧
      ConsecutiveActive (extendWord x) i.val j.val ∧ x i = some b ∧ x j = some b
  | .split i j => EligibleSplitValid x J S i j
  | .zero => localActiveCount x J S < M ∧ localResetCount x J S = 0
  | .fail => False

/-- Public density is required throughout the physical recursion, not just at its root. -/
def EligibleDensity (b : ℕ) (J : Window) (S : Finset ℕ) : Prop :=
  1 ≤ b ∧ ∀ H : Window, H.Within J → 0 < eligibleSize H S → H.length ≤ 4 * b * eligibleSize H S

/-- Public density automatically restricts to each recursive subwindow. -/
theorem EligibleDensity.restrict {b : ℕ} {J H : Window} {S : Finset ℕ}
    (hD : EligibleDensity b J S) (hH : H.Within J) : EligibleDensity b H S := by
  refine ⟨hD.1, fun K hK hk => hD.2 K ⟨hH.1.trans hK.1, hK.2.trans hH.2⟩ hk⟩

/-- A valid local split satisfies the exact physical `r,s,k,V` conservation rules. -/
theorem eligibleSplit_geometry {n : ℕ} {x : M2Word n} {J : Window} {S : Finset ℕ}
    {i j : Fin n} (h : EligibleSplitValid x J S i j) :
    localResetCount x (J.leftChild i.val) S + localResetCount x (J.rightChild j.val) S =
      localResetCount x J S ∧
    localActiveCount x (J.leftChild i.val) S + localActiveCount x (J.rightChild j.val) S =
      localActiveCount x J S ∧
    eligibleSize (J.leftChild i.val) S + eligibleSize (J.rightChild j.val) S ≤ eligibleSize J S ∧
    localVolume x (J.leftChild i.val) S + localVolume x (J.rightChild j.val) S ≤ localVolume x J S :=
  opposite_split_conservation (Finset.mem_inter.mp h.1).2 h.2.1 h.2.2.1 (by simpa using h.2.2.2)

/-- Both retained-endpoint split children are genuine, strictly shorter physical subwindows. -/
theorem eligibleSplit_windows {n : ℕ} {x : M2Word n} {J : Window} {S : Finset ℕ}
    {i j : Fin n} (h : EligibleSplitValid x J S i j) :
    (J.leftChild i.val).Within J ∧ (J.rightChild j.val).Within J ∧
      (J.leftChild i.val).length < J.length ∧ (J.rightChild j.val).length < J.length := by
  have hi := (mem_eligible.mp h.1).2
  have hj := mem_positions.mp h.2.1
  have hij := h.2.2.1.1
  dsimp [Window.Within, Window.leftChild, Window.rightChild, Window.length]
  omega

/-- A common valid pair label is positive, so it has zero overlap on opposite outputs. -/
theorem eligible_pair_positive {n M : ℕ} {J : Window} {S : Finset ℕ} {x : M2Word n}
    {i j : Fin n} {b : Bool} (h : (EligibleLabel.pair i j b).LocalValid J S M x) :
    eligiblePredicate J S x = true := by
  apply eligiblePredicate_true.mpr
  apply Finset.card_pos.mpr
  refine ⟨i.val, mem_eligibleResets.mpr ⟨h.1, j.val, h.2.1, h.2.2.1, ?_⟩⟩
  simpa using h.2.2.2.1.trans h.2.2.2.2.symm

/-- The local predicate has one finite oriented vector family on the original coordinates. -/
structure EligibleFamily (n : ℕ) (J : Window) (S : Finset ℕ) where
  dim : Type
  fintypeDim : Fintype dim
  vec : M2Word n → Fin n → dim → ℝ

attribute [instance] EligibleFamily.fintypeDim

/-- Exact positive-to-negative filtered constraints for eligible existence. -/
def EligibleFamily.Feasible {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) : Prop :=
  ∀ x y, eligiblePredicate J S x = true → eligiblePredicate J S y = false →
    filteredSum F.vec F.vec x y = 1

/-- Actual physical-query vector load on one source input. -/
def EligibleFamily.load {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (x : M2Word n) : ℝ := ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Eligible family loads are nonnegative. -/
theorem EligibleFamily.load_nonneg {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (x : M2Word n) : 0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The finite PSD query Gram of a one-family eligible witness. -/
noncomputable def EligibleFamily.gram {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) :
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ :=
  let V := Matrix.of fun (z : GramIdxOn (M2Word n) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  V * Vᴴ

/-- Every explicit eligible-family Gram is positive semidefinite. -/
theorem EligibleFamily.gram_posSemidef {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) : F.gram.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

/-- Gram entries are the finite workspace inner products. -/
theorem EligibleFamily.gram_apply {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (z w : GramIdxOn (M2Word n) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [EligibleFamily.gram, Matrix.mul_apply]

/-- The filtered Gram is exactly the family constraint. -/
theorem EligibleFamily.gramROn {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (x y : M2Word n) :
    gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, EligibleFamily.gram_apply, filteredSum, id_eq]

/-- Either Gram side has exactly the actual input load. -/
theorem EligibleFamily.gramCostOn {n : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (b : Bool) (x : M2Word n) : gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, EligibleFamily.gram_apply, EligibleFamily.load]

/-- Convert a finite oriented Gram to one family without losing its asymmetric input loads. -/
theorem exists_eligibleFamily_of_gram {n : ℕ} (J : Window) (S : Finset ℕ)
    {G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, eligiblePredicate J S x = true →
      eligiblePredicate J S y = false → gramROn id G x y = 1) :
    ∃ F : EligibleFamily n J S, F.Feasible ∧ ∀ x,
      F.load x = if eligiblePredicate J S x then gramCostOn G false x else gramCostOn G true x := by
  obtain ⟨d, u, v, hf, hu, hv⟩ := Purification.exists_kernel_vectors
    (id : M2Word n → Fin n → LazyLetter) hG
  let F : EligibleFamily n J S :=
    ⟨Fin d, inferInstance, fun x i a => if eligiblePredicate J S x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hf x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : eligiblePredicate J S x
    · simpa only [F, EligibleFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, EligibleFamily.load, hx, ite_true] using hu x

/-- An empty public eligible set has a zero family and needs no query. -/
noncomputable def emptyEligibleFamily (n : ℕ) (J : Window) (S : Finset ℕ) : EligibleFamily n J S :=
  ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- The zero eligible family has no load. -/
theorem emptyEligibleFamily_load (n : ℕ) (J : Window) (S : Finset ℕ) (x : M2Word n) :
    (emptyEligibleFamily n J S).load x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  cases a

/-- Public size zero makes the eligible predicate constantly false. -/
theorem eligiblePredicate_of_size_zero {n : ℕ} (J : Window) (S : Finset ℕ)
    (hk : eligibleSize J S = 0) (x : M2Word n) : eligiblePredicate J S x = false := by
  apply eligiblePredicate_false.mpr
  obtain ⟨hrs, hsk⟩ := reset_active_public_bounds (extendWord x) J S
  change localResetCount x J S ≤ localActiveCount x J S at hrs
  change localActiveCount x J S ≤ eligibleSize J S at hsk
  omega

/-- Public size zero makes the zero family's feasibility vacuous. -/
theorem emptyEligibleFamily_feasible (n : ℕ) (J : Window) (S : Finset ℕ)
    (hk : eligibleSize J S = 0) : (emptyEligibleFamily n J S).Feasible := by
  intro x y hx hy
  rw [eligiblePredicate_of_size_zero J S hk x] at hx
  contradiction

end MonoidProduct.M2
