import MonoidProduct.Dyck.FixedHeight.EligibleLiftGeometry
import MonoidProduct.Dyck.FixedHeight.MultiplicityProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # One physical-query family for both asymmetric eligible-lift profiles -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- Actual eligible source-event count on the original physical word. -/
noncomputable abbrev liftCount {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) : ℕ := eventCount (extendWord x) J S.starts q

/-- The negative continuation volume includes every lower event level. -/
noncomputable abbrev liftVolume {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) : ℕ := lowerEventVolume (extendWord x) J S.starts q

/-- Event starts are among the public carrier, even after eligibility deletion. -/
theorem liftCount_le_carrierSize {n q : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) :
    liftCount q J S x ≤ carrierSize J S := eventCount_le_carrierSize (extendWord x) J S q

/-- A positive event count forces positive public carrier size. -/
theorem carrierSize_pos_of_liftCount {n q : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    (h : 0 < liftCount q J S x) : 0 < carrierSize J S :=
  h.trans_le (liftCount_le_carrierSize J S x)

/-- The local predicate has one finite oriented vector family on the original coordinates. -/
structure EligibleLiftFamily (n q : ℕ) (J : Window) (S : PublicMask) where
  dim : Type
  fintypeDim : Fintype dim
  vec : M2Word n → Fin n → dim → ℝ

attribute [instance] EligibleLiftFamily.fintypeDim

/-- Exact positive-to-negative filtered constraints for eligible existence. -/
def EligibleLiftFamily.Feasible {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) : Prop :=
  ∀ x y, eventPredicate q J S x = true → eventPredicate q J S y = false →
    filteredSum F.vec F.vec x y = 1

/-- Actual physical-query vector load on one source input. -/
def EligibleLiftFamily.load {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (x : M2Word n) : ℝ := ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Eligible family loads are nonnegative. -/
theorem EligibleLiftFamily.load_nonneg {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (x : M2Word n) : 0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The finite PSD query Gram of a one-family eligible witness. -/
noncomputable def EligibleLiftFamily.gram {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) :
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ :=
  let V := Matrix.of fun (z : GramIdxOn (M2Word n) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  V * Vᴴ

/-- Every explicit eligible-family Gram is positive semidefinite. -/
theorem EligibleLiftFamily.gram_posSemidef {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) : F.gram.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Gram entries are the finite workspace inner products. -/
theorem EligibleLiftFamily.gram_apply {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (z w : GramIdxOn (M2Word n) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [EligibleLiftFamily.gram, Matrix.mul_apply]

/-- The filtered Gram is exactly the family constraint. -/
theorem EligibleLiftFamily.gramROn {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (x y : M2Word n) :
    gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, EligibleLiftFamily.gram_apply, filteredSum, id_eq]

/-- Either Gram side has exactly the actual input load. -/
theorem EligibleLiftFamily.gramCostOn {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (b : Bool) (x : M2Word n) :
    gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, EligibleLiftFamily.gram_apply,
    EligibleLiftFamily.load]

/-- Convert a finite oriented Gram to one family without losing its asymmetric input loads. -/
theorem exists_eligibleLiftFamily_of_gram {n q : ℕ} (J : Window) (S : PublicMask)
    {G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, eventPredicate q J S x = true →
      eventPredicate q J S y = false → gramROn id G x y = 1) :
    ∃ F : EligibleLiftFamily n q J S, F.Feasible ∧ ∀ x,
      F.load x = if eventPredicate q J S x then gramCostOn G false x else gramCostOn G true x := by
  obtain ⟨d, u, v, hf, hu, hv⟩ := Purification.exists_kernel_vectors
    (id : M2Word n → Fin n → LazyLetter) hG
  let F : EligibleLiftFamily n q J S :=
    ⟨Fin d, inferInstance, fun x i a => if eventPredicate q J S x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hf x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : eventPredicate q J S x
    · simpa only [F, EligibleLiftFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, EligibleLiftFamily.load, hx, ite_true] using hu x


/-- Empty workspace used for terminal branches and empty public eligibility. -/
noncomputable def emptyEligibleLiftFamily (n q : ℕ) (J : Window) (S : PublicMask) :
    EligibleLiftFamily n q J S := ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- Empty workspace contributes zero physical-query load. -/
@[simp] theorem emptyEligibleLiftFamily_load (n q : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) : (emptyEligibleLiftFamily n q J S).load x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  cases a

/-- Empty eligible starts make the target predicate constantly negative. -/
theorem eventPredicate_of_starts_empty {n q : ℕ} (J : Window) (S : PublicMask)
    (hS : S.starts = ∅) (x : M2Word n) : eventPredicate q J S x = false := by
  simp [eventPredicate, eventCount, eligibleEventStarts, hS]

/-- The empty family is exact when no eligible start remains. -/
theorem emptyEligibleLiftFamily_feasible (n q : ℕ) (J : Window) (S : PublicMask)
    (hS : S.starts = ∅) : (emptyEligibleLiftFamily n q J S).Feasible := by
  intro x y hx hy
  rw [eventPredicate_of_starts_empty J S hS x] at hx
  contradiction

/-- One family, rather than separately optimized sides, obeys both bounds.
The fixed public prefactors allow the advertised powers and polylogarithms of b. -/
def EligibleLiftFamily.Profile {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n (q + 1) J S) (b : ℕ) (N P ε A B : ℝ) : Prop :=
  (∀ x, eventPredicate (q + 1) J S x = false → F.load x ≤
    N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume (q + 1) J S x) *
      countProfile ε A B (liftCount q J S x)) ∧
  (∀ x, eventPredicate (q + 1) J S x = true → F.load x ≤
    P * Real.sqrt ((b : ℝ) * carrierSize J S) *
      multiplicityProfile ε A B (liftCount q J S x) (liftCount (q + 1) J S x))

/-- A uniformly bounded one-family witness gives the ordinary exact Boolean dual. -/
theorem EligibleLiftFamily.hasDual {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) {c : ℝ}
    (hc : 0 ≤ c) (hl : ∀ x, F.load x ≤ c) : HasDual (eventPredicate q J S : M2Word n → Bool) c := by
  have h := hasDual_of_oriented _ F.vec F.vec hF hc hc (fun x _ => hl x) (fun x _ => hl x)
  simpa only [Real.sqrt_mul_self hc] using h

end MonoidProduct.FixedHeight
