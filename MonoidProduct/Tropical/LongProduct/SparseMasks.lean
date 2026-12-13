import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Deterministic masks for all sparse improvement sets

Encode items by polynomials over a finite field. A mask tests membership
in one fibre of evaluation at a field element. For any s other items,
at most s times the degree many evaluations fail to separate a given
item from all of them. The same masks serve all columns and all inputs.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset Polynomial

variable {α : Type} [Fintype α] [DecidableEq α] {s L n : ℕ}

/-- A family separating each item from every set of at most s other items. -/
def Separating (mask : Fin n → Finset α) (s : ℕ) : Prop :=
  ∀ (a : α) (T : Finset α), T.card ≤ s → a ∉ T →
    ∃ i, a ∈ mask i ∧ ∀ b ∈ T, b ∉ mask i

/-- A fixed polynomial number of masks in the logarithm of the item
count and the sparsity cap suffices, without a probability of error. -/
theorem separating_masks (s : ℕ) (h : Fintype.card α ≤ 2 ^ L) :
    ∃ n ≤ (2 * (s * L + 1)) ^ 2, ∃ mask : Fin n → Finset α, Separating mask s := by
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (s * L + 1) (by omega)
  have hq0 : NeZero q := ⟨hq.ne_zero⟩
  have hqp : Fact q.Prime := ⟨hq⟩
  have hcard : Fintype.card α ≤ Fintype.card (Fin L → ZMod q) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact h.trans (Nat.pow_le_pow_left hq.two_le _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let p (a : α) := (degreeLTEquiv (ZMod q) L).symm (e a)
  let val (a : α) := (p a).val
  have hin : Function.Injective val := by
    intro a b he
    exact e.injective ((degreeLTEquiv (ZMod q) L).symm.injective (Subtype.ext he))
  let J := ZMod q × ZMod q
  let index := (Fintype.equivFin J).symm
  let M (i : Fin (Fintype.card J)) :=
    univ.filter fun a => (val a).eval (index i).1 = (index i).2
  refine ⟨Fintype.card J, ?_, M, ?_⟩
  · simp only [J, Fintype.card_prod, ZMod.card, ← sq]
    exact Nat.pow_le_pow_left hhi _
  intro a T ht ha
  let bad (b : α) := (val a - val b).roots.toFinset
  have hbad (b : α) (hb : b ∈ T) : (bad b).card ≤ L := by
    have hne : val a - val b ≠ 0 := sub_ne_zero.mpr (hin.ne (by rintro rfl; contradiction))
    have hdeg : (val a - val b).degree < L := mem_degreeLT.mp
      ((degreeLT (ZMod q) L).sub_mem (p a).property (p b).property)
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_lt_iff_degree_lt hne).mpr hdeg).le)
  have hsize : (T.biUnion bad).card < (univ : Finset (ZMod q)).card := by
    rw [card_univ, ZMod.card]
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum hbad)) ?_
    rw [sum_const, smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) (by omega)
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hsize
  refine ⟨index.symm (z, (val a).eval z), by simp [M], ?_⟩
  intro b hb he
  have hne : val a - val b ≠ 0 := sub_ne_zero.mpr (hin.ne (by rintro rfl; contradiction))
  apply hz
  refine mem_biUnion.mpr ⟨b, hb, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_)⟩
  simp only [M, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at he
  exact show (val a - val b).eval z = 0 by rw [eval_sub, he, sub_self]

/-- On sparse sets the full transcript of mask answers is injective. -/
theorem Separating.distinguishes {mask : Fin n → Finset α} (hm : Separating mask s)
    {T U : Finset α} (ht : T.card ≤ s) (hu : U.card ≤ s)
    (he : ∀ i, (∃ a ∈ mask i, a ∈ T) ↔ ∃ a ∈ mask i, a ∈ U) : T = U := by
  have sub (T U : Finset α) (hu : U.card ≤ s)
      (he : ∀ i, (∃ a ∈ mask i, a ∈ T) → ∃ a ∈ mask i, a ∈ U) : T ⊆ U := by
    intro a ha
    by_contra hau
    obtain ⟨i, hi, hi'⟩ := hm a U hu hau
    obtain ⟨b, hb, hb'⟩ := he i ⟨a, hi, ha⟩
    exact hi' b hb' hb
  exact Subset.antisymm (sub T U hu fun i => (he i).mp) (sub U T ht fun i => (he i).mpr)

end MonoidProduct.Tropical.LongProduct
