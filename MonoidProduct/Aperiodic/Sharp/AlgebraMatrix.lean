import MonoidProduct.Aperiodic.Sharp.AlgebraIdeal

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Dimension of a surviving two-sided layer

We work directly with lifts of the matrix units modulo a nilpotent ideal.
On a nonzero layer annihilated by that ideal, a pair of diagonal units
supporting a nonzero component yields an independent rectangle of vectors.
This argument needs no choice of a splitting homomorphism.
-/

namespace MonoidProduct.Sharp

noncomputable section

variable {A : Type} [Ring A] [Algebra ℚ A]
variable {L J K D : Ideal A} [L.IsTwoSided] [J.IsTwoSided] [K.IsTwoSided] [D.IsTwoSided]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {t : ℕ}
variable (π : A →ₐ[ℚ] ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℚ)
variable (E : (i : ι) → Fin (d i) → Fin (d i) → A)
variable (hE : ∀ i a b, π (E i a b) = Pi.single i (Matrix.single a b 1))
variable (hK : ∀ k ∈ K, ∀ i, d i ≤ t → π k i = 0)
variable (hleft : RingHom.ker π.toRingHom * L ≤ D) (hright : L * RingHom.ker π.toRingHom ≤ D)

include hleft hright in
private theorem action_congr {x a b a' b' : A} (hx : x ∈ L)
    (ha : π a = π a') (hb : π b = π b') :
    a * x * b - a' * x * b' ∈ D := by
  have ha' : a - a' ∈ RingHom.ker π.toRingHom :=
    RingHom.mem_ker.mpr (show π (a - a') = 0 by rw [map_sub, ha, sub_self])
  have hb' : b - b' ∈ RingHom.ker π.toRingHom :=
    RingHom.mem_ker.mpr (show π (b - b') = 0 by rw [map_sub, hb, sub_self])
  have h1 := Ideal.mul_mem_right b D (hleft (Ideal.mul_mem_mul ha' hx))
  have h2 := D.mul_mem_left a' (hright (Ideal.mul_mem_mul hx hb'))
  rw [sub_mul, sub_mul] at h1
  rw [← mul_assoc, mul_sub] at h2
  have hm := D.add_mem h1 h2
  rwa [sub_add_sub_cancel] at hm

private def largeId (t : ℕ) : A :=
  ∑ i ∈ Finset.univ.filter (fun i => t < d i), ∑ a, E i a a

include hE in
private theorem largeId_apply (i : ι) (hi : t < d i) : π (largeId E t) i = 1 := by
  rw [largeId, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [map_sum, Finset.sum_apply]
    simp only [hE, Pi.single_eq_same]
    rw [Matrix.sum_single_eq_diagonal, Matrix.diagonal_one]
  · intro j _ hj
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ => by rw [hE, Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)).elim

include hK hE in
private theorem large_action (k : A) (hk : k ∈ K) :
    π (largeId E t * k) = π k ∧ π (k * largeId E t) = π k := by
  constructor <;> funext i <;> rw [map_mul, Pi.mul_apply]
  · rcases le_or_gt (d i) t with h | h
    · rw [hK k hk i h, mul_zero]
    · rw [largeId_apply π E hE i h, one_mul]
  · rcases le_or_gt (d i) t with h | h
    · rw [hK k hk i h, zero_mul]
    · rw [largeId_apply π E hE i h, mul_one]

include hK hE hleft hright in
private theorem exists_corner (hstable : K * L * K = L) (hlt : D < L) :
    ∃ (i : ι) (_ : t < d i) (j : ι) (_ : t < d j) (a : Fin (d i)) (b : Fin (d j)) (x : A),
      x ∈ L ∧ E i a a * x * E j b b ∉ D := by
  by_contra! hn
  have he (x : A) (hx : x ∈ L) : largeId E t * x * largeId E t ∈ D := by
    unfold largeId
    rw [Finset.sum_mul, Finset.sum_mul]
    refine D.sum_mem fun i hi => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine D.sum_mem fun a _ => ?_
    rw [Finset.mul_sum]
    refine D.sum_mem fun j hj => ?_
    rw [Finset.mul_sum]
    exact D.sum_mem fun b _ => hn i (Finset.mem_filter.mp hi).2 j
      (Finset.mem_filter.mp hj).2 a b x hx
  apply hlt.not_ge
  rw [← hstable]
  refine Ideal.mul_le.mpr fun z hz => ?_
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro k hk x hx l hl
    have hmem : k * x * l ∈ L := Ideal.mul_mem_right l L (L.mul_mem_left k hx)
    have h1 := action_congr π hleft hright hx (large_action π E hE hK k hk).1
      (large_action π E hE hK l hl).2
    have h2 := he _ hmem
    rw [← mul_assoc, ← mul_assoc] at h2
    rw [← mul_assoc] at h1
    have hm := D.sub_mem h2 h1
    rwa [sub_sub_cancel] at hm
  · intro a b ha hb l hl
    rw [add_mul]
    exact D.add_mem (ha l hl) (hb l hl)

include hE in
private theorem proj_mul (i : ι) (a b c : Fin (d i)) :
    π (E i a b * E i b c) = π (E i a c) := by
  rw [map_mul, hE, hE, hE, ← Pi.single_mul, Matrix.single_mul_single_same, one_mul]

include hE in
private theorem proj_mul_ne (i : ι) (a b c e : Fin (d i)) (h : b ≠ c) :
    π (E i a b * E i c e) = π 0 := by
  rw [map_mul, hE, hE, ← Pi.single_mul, Matrix.single_mul_single_of_ne _ _ _ _ h,
    Pi.single_zero, map_zero]

include hE hleft hright in
private theorem isolate (i j : ι) (a : Fin (d i)) (b : Fin (d j)) {x : A} (hx : x ∈ L)
    (p q : Fin (d i) × Fin (d j)) :
    E i a p.1 * (E i q.1 a * x * E j b q.2) * E j p.2 b -
      (if q = p then E i a a * x * E j b b else 0) ∈ D := by
  by_cases he : q = p
  · rw [ite_eq_left he, he]
    simpa only [mul_assoc] using action_congr π hleft hright hx
      (proj_mul π E hE i a p.1 a) (proj_mul π E hE j b p.2 b)
  rw [ite_eq_right he, sub_zero]
  by_cases h : p.1 = q.1
  · have h' : q.2 ≠ p.2 := fun h' => he (Prod.ext h.symm h')
    simpa only [mul_assoc, mul_zero, sub_zero] using action_congr π hleft hright hx
      (rfl : π (E i a p.1 * E i q.1 a) = _) (proj_mul_ne π E hE j b q.2 p.2 b h')
  · simpa only [mul_assoc, zero_mul, sub_zero] using action_congr π hleft hright hx
      (proj_mul_ne π E hE i a p.1 q.1 a h) (rfl : π (E j b q.2 * E j p.2 b) = _)

include hE hleft hright in
private theorem rectangle_drop [FiniteDimensional ℚ A] (hlt : D < L)
    (i j : ι) (a : Fin (d i)) (b : Fin (d j)) {x : A} (hx : x ∈ L)
    (hc : E i a a * x * E j b b ∉ D) :
    idim D + d i * d j ≤ idim L := by
  let z (q : Fin (d i) × Fin (d j)) := E i q.1 a * x * E j b q.2
  have hz (q) : z q ∈ L := Ideal.mul_mem_right _ L (L.mul_mem_left _ hx)
  rw [← Fintype.card_fin (d i), ← Fintype.card_fin (d j), ← Fintype.card_prod]
  refine idim_drop hlt.le z hz ?_
  intro g hg p
  have hh := Ideal.mul_mem_right (E j p.2 b) D (D.mul_mem_left (E i a p.1) hg)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, z] at hh
  have hm := (D.restrictScalars ℚ).sum_mem (t := Finset.univ) fun q _ =>
    (D.restrictScalars ℚ).smul_mem (g q) (isolate π E hE hleft hright i j a b hx p q)
  simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hm
  have hmem := D.sub_mem hh hm
  rw [sub_sub_cancel] at hmem
  by_contra hn
  have h := (D.restrictScalars ℚ).smul_mem (g p)⁻¹ hmem
  rw [inv_smul_smul₀ hn] at h
  exact hc h

include hE hK in
/-- Every strict two-sided layer supported on the large factors on both
sides has dimension at least the square of the minimum large degree. -/
theorem matrix_drop [FiniteDimensional ℚ A] {n : ℕ}
    (hstable : K * L * K = L) (hlt : J < L)
    (hn : RingHom.ker π.toRingHom ^ n = ⊥) :
    idim J + (t + 1) ^ 2 ≤ idim L := by
  let R := RingHom.ker π.toRingHom
  let D := J ⊔ R * L ⊔ L * R
  let _ := sup_twosided J (R * L)
  let _ := sup_twosided (J ⊔ R * L) (L * R)
  have hd : D < L := strict_mod_nil hn hlt
  have hleft : R * L ≤ D := le_sup_right.trans le_sup_left
  have hright : L * R ≤ D := le_sup_right
  obtain ⟨i, hi, j, hj, a, b, x, hx, hc⟩ :=
    exists_corner π E hE hK hleft hright hstable hd
  have hle : J ≤ D := le_sup_left.trans le_sup_left
  have hdim : idim J ≤ idim D := Submodule.finrank_mono (Submodule.restrictScalars_mono ℚ hle)
  rw [sq]
  exact (Nat.add_le_add hdim (Nat.mul_le_mul hi hj)).trans
    (rectangle_drop π E hE hleft hright hd i j a b hx hc)

end

end MonoidProduct.Sharp
