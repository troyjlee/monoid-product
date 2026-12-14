import MonoidProduct.Aperiodic.Sharp.AlgebraBase

set_option linter.style.header false

/-!
# Separating simple matrix coordinates

Lifting a matrix through a single coordinate can be done inside the
span of its apex class. This gives pairwise separation and then simultaneous
lifting of matrix units through the joint map. The lifts are not assumed
to obey matrix-unit identities in the original algebra.
-/

namespace MonoidProduct.Sharp

open PrincipalFactor

noncomputable section

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
variable {t : ℕ}

private theorem lift_cell (a : M) (F : RankFactorization (sandwichMat M a))
    (i : RIdx M a) (l : LIdx M a) :
    ∃ z : JType M a, compressedRep F (rowColAction M a) z.1 =
      F.D * Matrix.single i l (1 : ℚ) * F.C := by
  obtain ⟨z, hz⟩ := cellMap_surjective a (i, l)
  have h1 : rIdx M z = i := congrArg Prod.fst hz
  have h2 : lIdx M z = l := congrArg Prod.snd hz
  exact ⟨z, by rw [compressedRep_cell_of_mem F z, h1, h2]⟩

private theorem separate_ordered (i j : Fin (idemIdeals M).card)
    (h : ¬twoIdeal (jointApex M j) ⊆ twoIdeal (jointApex M i)) :
    ∃ z, jointAlgHom M z i = 1 ∧ jointAlgHom M z j = 0 := by
  let F := jointFactor M i
  let X := F.Dinv * (1 : Matrix (Fin F.d) (Fin F.d) ℚ) * F.Cinv
  choose z hz using lift_cell (jointApex M i) F
  refine ⟨∑ r, ∑ l, X r l • MonoidAlgebra.of ℚ M (z r l).1, ?_, ?_⟩
  · simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, jointAlgHom_of,
      jointCoord_rep]
    change ∑ r, ∑ l, X r l • compressedRep F (rowColAction M (jointApex M i))
      (z r l).1 = 1
    calc
      _ = ∑ r, ∑ l, F.D * Matrix.single r l (X r l) * F.C := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hz, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single,
          smul_eq_mul, mul_one]
      _ = F.D * X * F.C := by
        conv_rhs => rw [Matrix.matrix_eq_sum_single X]
        simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := reconstruct_of_rankFactorization F 1
  · simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, jointAlgHom_of,
      jointCoord_rep]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
    have he := mem_jClass.mp (z r l).2
    have hzj := compressedRep_eq_zero_of_not_subset (jointFactor M j) (z r l).1
      (by rw [he]; exact h)
    exact (congrArg (fun w : Matrix (Fin (jointFactor M j).d) (Fin (jointFactor M j).d) ℚ =>
      X r l • w) hzj).trans (smul_zero _)

private theorem separate_pair (i j : Fin (idemIdeals M).card) (hij : i ≠ j) :
    ∃ z, jointAlgHom M z i = 1 ∧ jointAlgHom M z j = 0 := by
  by_cases h : twoIdeal (jointApex M j) ⊆ twoIdeal (jointApex M i)
  · have h' : ¬twoIdeal (jointApex M i) ⊆ twoIdeal (jointApex M j) :=
      fun e => hij (jointCoord_disjoint i j (Finset.Subset.antisymm e h))
    obtain ⟨z, hj, hi⟩ := separate_ordered j i h'
    refine ⟨1 - z, ?_, ?_⟩
    · rw [map_sub, Pi.sub_apply, hi, sub_zero, map_one]; rfl
    · rw [map_sub, Pi.sub_apply, hj, map_one, Pi.one_apply, sub_self]
  · exact separate_ordered i j h

private theorem isolate_on (i : Fin (idemIdeals M).card) (s : Finset (Fin (idemIdeals M).card)) :
    ∃ z, jointAlgHom M z i = 1 ∧ ∀ j ∈ s, i ≠ j → jointAlgHom M z j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by rw [map_one]; rfl, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨z,hi,hz⟩ := ih
    by_cases he : i = j
    · refine ⟨z,hi,fun k hk hne => hz k ?_ hne⟩
      exact (Finset.mem_insert.mp hk).resolve_left (fun e => hne (he.trans e.symm))
    obtain ⟨w,hw,hj⟩ := separate_pair i j he
    refine ⟨z*w, by rw [map_mul, Pi.mul_apply, hi, hw, one_mul], ?_⟩
    intro k hk hne
    rw [map_mul, Pi.mul_apply]
    rcases Finset.mem_insert.mp hk with rfl | hks
    · rw [hj, mul_zero]
    · rw [hz k hks hne, zero_mul]

/-- Every matrix with support on one simple coordinate can be lifted to the monoid
algebra, with all the other coordinates zero. -/
theorem isolated_lift (i : Fin (idemIdeals M).card)
    (Y : Matrix (Fin (jointCoord M i).degree) (Fin (jointCoord M i).degree) ℚ) :
    ∃ z, jointAlgHom M z = Pi.single i Y := by
  obtain ⟨e, hi, he⟩ := isolate_on i Finset.univ
  obtain ⟨x, hx⟩ := coordAlgHom_surjective (jointFactor M i) Y
  refine ⟨e * x, ?_⟩
  funext j
  rw [map_mul, Pi.mul_apply]
  by_cases h : j = i
  · subst j
    rw [hi, one_mul, Pi.single_eq_same]
    exact (jointAlgHom_apply_coord x i).trans hx
  rw [Pi.single_eq_of_ne h, he _ (Finset.mem_univ _) (Ne.symm h), zero_mul]

end

end MonoidProduct.Sharp
