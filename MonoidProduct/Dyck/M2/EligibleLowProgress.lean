import MonoidProduct.Dyck.M2.EligibleLowPair
import MonoidProduct.Dyck.M2.EligibleListGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Semantic correctness of the low eligible separator branch

The comparison label is only a proof specification. The implemented branch
uses capped physical searches and retains all outputs, including error paths.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- The canonical classification has the same pair bit as the canonical
reset predicate used by the total ZERO verifier. -/
theorem canonicalEligibleLabel_isPair {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) :
    (canonicalEligibleLabel x i).isPair = resetAt x i := by
  unfold canonicalEligibleLabel resetAt
  split_ifs <;> rfl

/-- Whenever a canonical physical successor classification is a pair, its
signed label passes the exact physical-gap validity test. -/
theorem canonicalEligibleLabel_pair_valid {n M : ℕ} (x : Fin n → LazyLetter)
    (S : Finset ℕ) (i : Fin n) (hi : i.val ∈ S)
    (hp : (canonicalEligibleLabel x i).isPair = true) :
    (canonicalEligibleLabel x i).Valid S M x := by
  unfold canonicalEligibleLabel at hp ⊢
  split_ifs at hp ⊢ with hn
  · let j : Fin n := ⟨nextCoordinate x i, hn⟩
    have hg (t : Fin n) (hit : i < t) (htj : t < j) : x t = none := by
      simpa using nextCoordinate_gap x i t.val hit htj
    have hs := nextCoordinate_spec x i
    have hij : i < j := hs.1
    change (classifyEligible i j (x i) (x j)).Valid S M x
    change (classifyEligible i j (x i) (x j)).isPair = true at hp
    unfold classifyEligible at hp ⊢
    simp only [hij, ite_true] at hp ⊢
    cases hxi : x i with
    | none => simp [hxi, EligibleLabel.isPair] at hp
    | some a =>
      cases hxj : x j with
      | none => simp [hxi, hxj, EligibleLabel.isPair] at hp
      | some b =>
        simp only [hxi, hxj] at hp ⊢
        split_ifs at hp ⊢ with hab
        · subst b
          exact ⟨hi, hij, hxi, hxj, hg⟩
        · simp [EligibleLabel.isPair] at hp
  · simp [EligibleLabel.isPair] at hp

/-- The canonical low list returns only a signed pair or ZERO. -/
theorem canonicalLowLabel_pair_or_zero {n : ℕ} (x : Fin n → LazyLetter) (xs : List (Fin n)) :
    (canonicalLowLabel x xs).isPair = true ∨ canonicalLowLabel x xs = .zero := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons i xs ih =>
    unfold canonicalLowLabel
    split_ifs with hi
    · exact Or.inl hi
    · exact ih

/-- A canonical low-list pair is a valid signed physical witness from the supplied mask. -/
theorem canonicalLowLabel_pair_valid {n M : ℕ} (x : Fin n → LazyLetter)
    (S : Finset ℕ) (xs : List (Fin n)) (hS : ∀ i ∈ xs, i.val ∈ S)
    (hp : (canonicalLowLabel x xs).isPair = true) :
    (canonicalLowLabel x xs).Valid S M x := by
  induction xs with
  | nil => simp [canonicalLowLabel, EligibleLabel.isPair] at hp
  | cons i xs ih =>
    unfold canonicalLowLabel at hp ⊢
    split_ifs at hp ⊢ with hi
    · exact canonicalEligibleLabel_pair_valid x S i (hS i (by simp)) hi
    · exact ih (fun j hj => hS j (by simp [hj])) hp

/-- The canonical low-list pair bit is exactly the OR of its true eligible resets. -/
theorem canonicalLowLabel_isPair {n : ℕ} (x : Fin n → LazyLetter) (xs : List (Fin n)) :
    (canonicalLowLabel x xs).isPair = listResetTruth x xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [canonicalLowLabel, listResetTruth, List.any_cons]
    split_ifs with hi
    · rw [hi, ← canonicalEligibleLabel_isPair x i, hi]
      rfl
    · have hf : (canonicalEligibleLabel x i).isPair = false := Bool.eq_false_of_not_eq_true hi
      rw [ih, ← canonicalEligibleLabel_isPair x i, hf]
      rfl

/-- A complete small-count enumeration has a valid canonical low output. -/
theorem canonicalLowLabel_complete_valid {n k M : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (x : Fin n → LazyLetter) (F : Finset (Fin k))
    (hF : F = activeListSet e x) (hs : activeListCount e x < M) :
    (canonicalLowLabel x (F.toList.map e)).Valid (listMask e) M x := by
  have hS : ∀ i ∈ F.toList.map e, i.val ∈ listMask e := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  rcases canonicalLowLabel_pair_or_zero x (F.toList.map e) with hp | hz
  · exact canonicalLowLabel_pair_valid x (listMask e) _ hS hp
  · rw [hz]
    refine ⟨?_, ?_⟩
    · rwa [← activeListCount_eq_geometry e he]
    · have hbit := canonicalLowLabel_isPair x (F.toList.map e)
      rw [hz] at hbit
      have hl : listResetTruth x (F.toList.map e) = anyEligibleReset e x := by
        subst F
        exact listResetTruth_complete e x _ rfl
      rw [hl] at hbit
      have hf : anyEligibleReset e x = false := hbit.symm
      have hn : ¬ 0 < eligibleResetCount (extendWord x) (hostWindow n) (listMask e) := by
        intro hr
        have ht := (anyEligibleReset_true_iff e x).mpr hr
        simp [hf] at ht
      omega

/-- No actual low-list execution emits a split, including erroneous searches. -/
theorem lowPairList_no_split {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter) (i j : Fin n) :
    (lowPairList xs).prob x (.split i j) = 0 := by
  induction xs with
  | nil => simp [lowPairList, pure_prob]
  | cons a xs ih =>
    rw [lowPairList, bind_prob]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · rw [pure_prob]
      have hne : p ≠ .split i j := by intro he; subst p; simp [EligibleLabel.isPair] at hp
      simp [hne]
    · rw [ih, mul_zero]

/-- Fewer than the fixed enumeration cap prohibits any emitted split, not only
valid splits. This supplies the low-count recursion base interface. -/
theorem eligibleSeparator_no_small_split {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (hs : activeListCount e x < 128) (i j : Fin n) :
    (eligibleSeparator hk e).prob x (.split i j) = 0 := by
  rw [eligibleSeparator, bind_prob, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  apply Finset.sum_eq_zero
  intro F _
  rw [eligibleCollect_no_full hk e 128 x hs F, lowPairList_no_split]
  simp

end MonoidProduct.M2
