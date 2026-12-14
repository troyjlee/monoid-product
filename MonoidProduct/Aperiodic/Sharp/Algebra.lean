import MonoidProduct.Aperiodic.Sharp.AlgebraCoordinates
import MonoidProduct.Aperiodic.Sharp.AlgebraMatrix

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Nilpotence bound for the uncertainty in free chunks

Write `K` for the stable power of the small-coordinate kernel and `U` for the
span of the free ideal. The ideal `F = K U K` acts by zero in every simple
coordinate. Its positive powers are supported on both sides by `K`, so
each nonzero layer of its power filtration costs at least `(t + 1) ^ 2`
dimensions. All those dimensions are charged to `U`. Idempotence of `K`
then gives the bound for `U K` with one additional factor.
-/

namespace MonoidProduct.Sharp

open PrincipalFactor

noncomputable section

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
variable {t : ℕ}

private theorem freeSpan_le_span :
    (freeSpan t M).restrictScalars ℚ ≤ Submodule.span ℚ (Set.range
      (fun m : ↥(freeIdeal t M) => MonoidAlgebra.of ℚ M m.val)) := by
  intro x hx
  change x ∈ freeSpan t M at hx
  rw [repr_eq x]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hg : m ∈ freeIdeal t M := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hm) (hx m h)
  have hb := Submodule.subset_span (R := ℚ) (s := Set.range
    (fun m : ↥(freeIdeal t M) => MonoidAlgebra.of ℚ M m.val))
    (a := MonoidAlgebra.of ℚ M m) ⟨⟨m,hg⟩,rfl⟩
  have h := Submodule.smul_mem _ (x.coeff m) hb
  rwa [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one] at h

private theorem freeSpan_dim : idim (freeSpan t M) ≤ (freeIdeal t M).card := by
  refine (Submodule.finrank_mono freeSpan_le_span).trans ?_
  have h := finrank_range_le_card (R := ℚ)
    (fun m : ↥(freeIdeal t M) => MonoidAlgebra.of ℚ M m.val)
  rw [Fintype.card_coe] at h
  exact h

private theorem free_large_zero (x : MonoidAlgebra ℚ M) (hx : x ∈ freeSpan t M)
    (i : Fin (idemIdeals M).card) (hi : t < (jointCoord M i).degree) :
    jointAlgHom M x i = 0 := by
  refine Submodule.span_induction (p := fun z _ => jointAlgHom M z i = 0)
    ?_ ?_ ?_ ?_ (freeSpan_le_span hx)
  · rintro _ ⟨⟨m, hm⟩, rfl⟩
    rw [jointAlgHom_of, jointCoord_rep]
    apply compressedRep_eq_zero_of_not_subset
    intro h
    exact mem_free.mp hm _ (h (self_mem_twoIdeal _))
      ⟨(IsIdempotentElem.isVonNeumannRegular (jointApex_idem M i)).isRegularClass,
        (Nat.pow_le_pow_left hi 2).trans (jointCoord M i).degree_sq_le⟩
  · rw [map_zero]; rfl
  · intro x y _ _ hx hy
    rw [map_add, Pi.add_apply, hx, hy, zero_add]
  · intro a x _ hx
    rw [map_smul, Pi.smul_apply, hx, smul_zero]

private theorem stable_free_le_ker :
    stableKer t M * freeSpan t M ≤ RingHom.ker (jointAlgHom M).toRingHom := by
  refine Ideal.mul_le.mpr fun k hk x hx => RingHom.mem_ker.mpr ?_
  change jointAlgHom M (k * x) = 0
  funext i
  rw [map_mul, Pi.mul_apply, Pi.zero_apply]
  rcases le_or_gt (jointCoord M i).degree t with h | h
  · rw [mem_smallKer.mp (stableKer_le hk) i h, zero_mul]
  · rw [free_large_zero x hx i h, mul_zero]

/-- The stable kernel is idempotent. -/
theorem stableKer_mul : stableKer t M * stableKer t M = stableKer t M :=
  pow_mul_eq_of_dim finrank_monoidAlgebra.le

section Powers

variable {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
variable {K U F R : Ideal A} [K.IsTwoSided] [U.IsTwoSided] [F.IsTwoSided] [R.IsTwoSided]

private theorem nil_of_le {n : ℕ} (h : F ≤ R) (hn : R ^ n = ⊥) : F ^ n = ⊥ := by
  have he (j : ℕ) : F ^ j ≤ R ^ j := by
    induction j with
    | zero => rw [Submodule.pow_zero, Submodule.pow_zero]
    | succ j ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      exact Ideal.mul_mono ih h
  exact le_bot_iff.mp ((he n).trans hn.le)

private theorem supported_pow (hK : K * K = K) (j : ℕ) :
    K * (K * U * K) ^ (j + 1) * K = (K * U * K) ^ (j + 1) := by
  let F := K * U * K
  have hkf : K * F = F := by
    unfold F
    rw [← Ideal.mul_assoc, ← Ideal.mul_assoc, hK]
  have hfk : F * K = F := by
    unfold F
    rw [Ideal.mul_assoc, hK]
  have he : K * F ^ (j + 1) = F ^ (j + 1) := by
    rw [Ideal.IsTwoSided.pow_succ, ← Ideal.mul_assoc, hkf]
  change K * F ^ (j + 1) * K = F ^ (j + 1)
  rw [he, Submodule.pow_succ, Ideal.mul_assoc, hfk]

private theorem tail_pow (hK : K * K = K) (j : ℕ) :
    (U * K) ^ (j + 1) = U * K * (K * U * K) ^ j := by
  induction j with
  | zero => rw [Submodule.pow_one, Submodule.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
  | succ j ih =>
    have he : U * K * (K * U * K) = U * K * (U * K) := by
      rw [Ideal.mul_assoc (I := K), ← Ideal.mul_assoc,
        Ideal.mul_assoc (I := U) (J := K) (K := K), hK]
    rw [Ideal.IsTwoSided.pow_succ (j + 1), ih, ← Ideal.mul_assoc, ← he,
      Ideal.mul_assoc, ← Ideal.IsTwoSided.pow_succ]

private theorem nil_of_drop {q n k : ℕ} (hq : 0 < q) (hn : F ^ n = ⊥)
    (hsize : idim F ≤ k)
    (hdrop : ∀ j : ℕ, F ^ (j + 1 + 1) < F ^ (j + 1) →
      idim (F ^ (j + 1 + 1)) + q ≤ idim (F ^ (j + 1))) :
    F ^ (k / q + 1) = ⊥ := by
  have step (j : ℕ) (hj : F ^ (j + 1) ≠ ⊥) :
      idim (F ^ (j + 1 + 1)) + q ≤ idim (F ^ (j + 1)) :=
    hdrop j (lt_of_le_of_ne (Ideal.pow_le_pow_right (by omega))
      (fun he => hj (pow_eq_bot_of_pow_succ_eq he hn)))
  have count (j : ℕ) (hj : F ^ (j + 1) ≠ ⊥) : idim (F ^ (j + 1)) + j * q ≤ k := by
    induction j with
    | zero => simpa only [zero_add, zero_mul, add_zero, Submodule.pow_one] using hsize
    | succ j ih =>
      have h : F ^ (j + 1) ≠ ⊥ := by
        intro he
        apply hj
        exact le_bot_iff.mp ((Ideal.pow_le_pow_right (by omega)).trans he.le)
      have := step j h
      specialize ih h
      rw [Nat.succ_mul]
      omega
  by_contra hj
  have := count _ hj
  have := step _ hj
  have := Nat.lt_div_mul_add (a := k) hq
  omega

end Powers

/-- The tail ideal is nilpotent with exponent bounded by the size of the free
ideal divided by the minimum large square degree, plus two. -/
theorem tail_nil (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M]
    [IsAperiodicMonoid M] :
    (tailIdeal t M) ^ ((freeIdeal t M).card / (t + 1) ^ 2 + 2) = ⊥ := by
  let K := stableKer t M
  let U := freeSpan t M
  let F := K * U * K
  let R := RingHom.ker (jointAlgHom M).toRingHom
  have hK : K * K = K := stableKer_mul
  have hR : R ^ Fintype.card M = ⊥ := ker_jointAlgHom_pow_card
  have hF : F ^ Fintype.card M = ⊥ :=
    nil_of_le (Ideal.mul_le_left.trans stable_free_le_ker) hR
  have hU : F ≤ U := Ideal.mul_le_left.trans Ideal.mul_le_right
  have hsize : idim F ≤ (freeIdeal t M).card :=
    (Submodule.finrank_mono (Submodule.restrictScalars_mono ℚ hU)).trans freeSpan_dim
  have hn : F ^ ((freeIdeal t M).card / (t + 1) ^ 2 + 1) = ⊥ := by
    refine nil_of_drop (by positivity) hF hsize ?_
    intro j hj
    choose E hE using fun i (a b : Fin (jointCoord M i).degree) =>
      isolated_lift i (Matrix.single a b 1)
    exact matrix_drop (jointAlgHom M) E hE
      (fun k hk => mem_smallKer.mp (stableKer_le hk)) (supported_pow hK j) hj hR
  change (U * K) ^ ((freeIdeal t M).card / (t + 1) ^ 2 + 1 + 1) = ⊥
  rw [tail_pow hK, hn, Ideal.mul_bot]

end

end MonoidProduct.Sharp
