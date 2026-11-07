import MonoidProduct.Stock.ColoredGeometry

/-!
# Guarded compatible erasure preserves the colored-inversion predicate

The authentic-record formulation of the two strict guard inequalities is
exactly the extrema formulation in Lemma (Erasure), including absent colors.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- A blue left neighbor strictly above some red record of the compatible band. -/
def LeftGuard (x : CWord n V) (l r : ℕ) : Prop :=
  ∀ _ : 0 < l, ∃ g : Fin n, g.val = l - 1 ∧
    ∃ k ∈ interval n l r, ∃ a b, x g = .blue b ∧ x k = .red a ∧ a < b

/-- A red right neighbor strictly below some blue record of the compatible band. -/
def RightGuard (x : CWord n V) (l r : ℕ) : Prop :=
  ∀ _ : r < n, ∃ g : Fin n, g.val = r ∧
    ∃ k ∈ interval n l r, ∃ a b, x g = .red a ∧ x k = .blue b ∧ a < b

/-- A nonempty compatible interval with the outward-colored strict guards of
Lemma (Erasure). Boundary guards are vacuous at the physical endpoints. -/
structure Guarded (x : CWord n V) (l r : ℕ) : Prop where
  nonempty : l < r
  endpoint : r ≤ n
  compatible : Compatible x (interval n l r)
  left : LeftGuard x l r
  right : RightGuard x l r

/-- In a negative set, a red no later than a blue has value at least that blue. -/
theorem red_blue_order_of_negative {x : CWord n V} {S : Finset (Fin n)}
    (hneg : ¬ HasInversion x S) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≤ j) {a b : V} (ha : x i = .red a) (hb : x j = .blue b) : b ≤ a := by
  apply le_of_not_gt
  intro hab
  have hne : i ≠ j := by intro he; subst j; rw [ha] at hb; cases hb
  exact hneg ⟨i, hi, j, hj, lt_of_le_of_ne hij hne, a, b, ha, hb, hab⟩

/-- A guarded compatible band can be erased without changing the OR of its two children.
This proves the semantic identity in Lemma (Erasure). -/
theorem guarded_erasure (x : CWord n V) {l r : ℕ} (h : Guarded x l r) :
    (∃ i j, IsWitness x i j) ↔
      HasInversion x (interval n 0 l) ∨ HasInversion x (interval n r n) := by
  constructor
  · intro hw
    by_contra hn
    have hleft : ¬ HasInversion x (interval n 0 l) := fun hL => hn (Or.inl hL)
    have hright : ¬ HasInversion x (interval n r n) := fun hR => hn (Or.inr hR)
    obtain ⟨i, j, hij, a, b, ha, hb, hab⟩ := hw
    have hijv : i.val < j.val := hij
    by_cases hir : r ≤ i.val
    · exact hright ⟨i, by simp; omega, j, by simp; omega,
        hij, a, b, ha, hb, hab⟩
    by_cases hjl : j.val < l
    · exact hleft ⟨i, by simp; omega, j, by simp; omega,
        hij, a, b, ha, hb, hab⟩
    by_cases hil : i.val < l
    · obtain ⟨g, hg, k, hk, a₀, b₀, hgb, hkr, ha₀b₀⟩ := h.left (by omega)
      have hb₀a : b₀ ≤ a := red_blue_order_of_negative hleft
        (by simp; omega) (by simp; omega) (by change i.val ≤ g.val; omega) ha hgb
      by_cases hjr : j.val < r
      · have hba₀ := h.compatible k hk j (by simp; omega) a₀ b hkr hb
        exact (not_lt_of_ge (hba₀.trans (ha₀b₀.le.trans hb₀a))) hab
      · obtain ⟨g', hg', k', hk', a₁, b₁, hgr, hkb, ha₁b₁⟩ := h.right (by have := j.isLt; omega)
        have hba₁ : b ≤ a₁ := red_blue_order_of_negative hright
          (by simp; omega) (by simp; omega)
          (by change g'.val ≤ j.val; omega) hgr hb
        have hb₁a₀ := h.compatible k hk k' hk' a₀ b₁ hkr hkb
        exact (not_lt_of_ge (hba₁.trans (ha₁b₁.le.trans (hb₁a₀.trans
          (ha₀b₀.le.trans hb₀a))))) hab
    · by_cases hjr : j.val < r
      · exact (not_lt_of_ge (h.compatible i (by simp; omega) j (by simp; omega) a b ha hb)) hab
      · obtain ⟨g, hg, k, hk, a₀, b₀, hgr, hkb, ha₀b₀⟩ := h.right (by have := j.isLt; omega)
        have hba₀ : b ≤ a₀ := red_blue_order_of_negative hright
          (by simp; omega) (by simp; omega)
          (by change g.val ≤ j.val; omega) hgr hb
        have hb₀a := h.compatible i (by simp; omega) k hk a b₀ ha hkb
        exact (not_lt_of_ge (hba₀.trans (ha₀b₀.le.trans hb₀a))) hab
  · rintro (⟨i, _, j, _, hw⟩ | ⟨i, _, j, _, hw⟩) <;> exact ⟨i, j, hw⟩

/-- Guarded erasure expressed directly as Boolean OR on shorter physical words. -/
theorem guarded_erasure_cip (x : CWord n V) {l r : ℕ} (h : Guarded x l r) :
    CIP n x = (CIP l (subword x 0 l (h.nonempty.le.trans h.endpoint)) ||
      CIP (n - r) (subword x r n le_rfl)) := by
  apply Bool.eq_iff_iff.mpr
  have hL := subword_cip x 0 l (h.nonempty.le.trans h.endpoint)
  simp only [Nat.sub_zero] at hL
  rw [Bool.or_eq_true, cip_eq_true, hL, subword_cip]
  exact guarded_erasure x h

end MonoidProduct.ColoredInversion
