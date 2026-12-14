import MonoidProduct.Aperiodic.Sharp.AlgebraBase

set_option linter.style.header false

/-!
# Finite-dimensional two-sided ideals

The stable power of an ideal is idempotent. A nonzero quotient of two
two-sided ideals remains nonzero when a nilpotent ideal is made to act
trivially on both sides. The last estimate measures a drop by counting
vectors independent modulo the smaller ideal.
-/

namespace MonoidProduct.Sharp

noncomputable section

variable {A : Type} [Ring A] [Algebra ℚ A]
variable {L J K D R : Ideal A} [L.IsTwoSided] [J.IsTwoSided] [K.IsTwoSided] [D.IsTwoSided]
  [R.IsTwoSided]

/-- Rational dimension of an ideal. -/
def idim (L : Ideal A) : ℕ := Module.finrank ℚ (L.restrictScalars ℚ)

omit [Algebra ℚ A] in
/-- Stabilization of consecutive powers persists. -/
private theorem stable_of_eq {i : ℕ} (h : K ^ (i + 1) = K ^ i) (d : ℕ) :
    K ^ (i + d) = K ^ i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Ideal.IsTwoSided.pow_succ, ih, ← Ideal.IsTwoSided.pow_succ, h]

/-- The power at the ambient dimension is idempotent. -/
theorem pow_mul_eq_of_dim [FiniteDimensional ℚ A] {n : ℕ} (h : Module.finrank ℚ A ≤ n) :
    K ^ n * K ^ n = K ^ n := by
  have he : ∃ i ≤ n, K ^ (i + 1) = K ^ i := by
    by_contra! hh
    have all (i : ℕ) (hi : i ≤ n + 1) : idim (K ^ i) + i ≤ n := by
      induction i with
      | zero => exact (Submodule.finrank_le _).trans h
      | succ i ih =>
        have hlt : K ^ (i + 1) < K ^ i :=
          lt_of_le_of_ne (Ideal.pow_le_pow_right (by omega)) (hh i (by omega))
        have hi' : idim (K ^ (i + 1)) < idim (K ^ i) :=
          Submodule.finrank_lt_finrank_of_lt ((Submodule.restrictScalars_lt ℚ).mpr hlt)
        specialize ih (by omega)
        omega
    have := all _ le_rfl
    omega
  obtain ⟨i, hi, hst⟩ := he
  rw [← Ideal.IsTwoSided.pow_add]
  have aux (j : ℕ) (hj : i ≤ j) : K ^ j = K ^ i := by
    simpa [Nat.add_sub_of_le hj] using stable_of_eq hst (j - i)
  exact (aux _ (by omega)).trans (aux _ hi).symm

omit [Algebra ℚ A] in
/-- The sum of two-sided ideals is two-sided. -/
theorem sup_twosided (X Y : Ideal A) [X.IsTwoSided] [Y.IsTwoSided] :
    (X ⊔ Y).IsTwoSided := by
  refine ⟨fun c hx => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_mul]
  exact Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_right c X ha, _, Ideal.mul_mem_right c Y hb, rfl⟩

omit [Algebra ℚ A] in
private theorem nil_right {n : ℕ} (hn : R ^ n = ⊥) (h : L ≤ D ⊔ L * R) : L ≤ D := by
  have step (i : ℕ) : L ≤ D ⊔ L * R ^ i := by
    induction i with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
      exact le_sup_right
    | succ i ih =>
      apply ih.trans
      refine sup_le le_sup_left ?_
      refine (Ideal.mul_mono h le_rfl).trans ?_
      rw [Ideal.sup_mul, Ideal.mul_assoc, ← Ideal.IsTwoSided.pow_succ]
      exact sup_le_sup Ideal.mul_le_left le_rfl
  simpa [hn, Ideal.mul_bot] using step n

omit [Algebra ℚ A] in
/-- Passing to the two-sided quotient on which a nilpotent ideal acts by zero
preserves nonvanishing. -/
theorem strict_mod_nil {n : ℕ} (hn : R ^ n = ⊥) (h : J < L) : J ⊔ R * L ⊔ L * R < L := by
  refine lt_of_le_not_ge (sup_le (sup_le h.le Ideal.mul_le_right) Ideal.mul_le_left) ?_
  intro hh
  let _ := sup_twosided J (R * L)
  have h' : L ≤ J ⊔ R * L := nil_right hn hh
  have step (i : ℕ) : L ≤ J ⊔ R ^ i * L := by
    induction i with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.top_mul]
      exact le_sup_right
    | succ i ih =>
      apply ih.trans
      refine sup_le le_sup_left ?_
      refine (Ideal.mul_mono le_rfl h').trans ?_
      rw [Ideal.mul_sup, ← Ideal.mul_assoc, ← Submodule.pow_succ]
      exact sup_le_sup Ideal.mul_le_right le_rfl
  exact h.not_ge (by simpa [hn, Ideal.bot_mul] using step n)

omit [L.IsTwoSided] [D.IsTwoSided] in
/-- Independent vectors modulo a subideal measure the dimension drop. -/
theorem idim_drop [FiniteDimensional ℚ A] {ι : Type} [Fintype ι]
    (h : D ≤ L) (z : ι → A) (hz : ∀ i, z i ∈ L)
    (hi : ∀ g : ι → ℚ, (∑ i, g i • z i) ∈ D → ∀ i, g i = 0) :
    idim D + Fintype.card ι ≤ idim L := by
  let U := L.restrictScalars ℚ
  let V := D.restrictScalars ℚ
  let W := V.comap U.subtype
  let w : ι → U := fun i => ⟨z i, hz i⟩
  have hlin : LinearIndependent ℚ (fun i => W.mkQ (w i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    simp only [← map_smul, ← map_sum] at hg
    have hm : U.subtype (∑ i, g i • w i) ∈ V := (Submodule.Quotient.mk_eq_zero W).mp hg
    rw [map_sum] at hm
    simp only [map_smul, Submodule.subtype_apply, w] at hm
    exact hi g hm
  have he : Module.finrank ℚ W = idim D := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    dsimp only [W]
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr (show V ≤ U from
      Submodule.restrictScalars_mono ℚ h)]
    rfl
  have hdim := W.finrank_quotient_add_finrank
  rw [he] at hdim
  exact add_comm (idim D) (Fintype.card ι) ▸
    (Nat.add_le_add_right hlin.fintype_card_le_finrank _).trans hdim.le

end

end MonoidProduct.Sharp
