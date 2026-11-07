import MonoidProduct.Stock.ColoredGeometryCanonical

/-!
# Average square root of the canonical compatible-band size

A discrete reflection proof obtains the constant 2 in place of the source's
sharper 3/2. All constants remain independent of the value alphabet.
-/
namespace MonoidProduct.ColoredInversion

/-- Reflection in a finite plateau gives the discrete square-root lower bound.
This avoids the integral estimate in the source and loses only a fixed constant. -/
theorem plateau_sqrt_sum (d t : ℕ) (ht : t ≤ d) :
    (t : ℝ) * Real.sqrt d ≤ 2 * ∑ u ∈ Finset.range t, Real.sqrt (d - u : ℕ) := by
  have hpoint : ∀ u ∈ Finset.range t,
      Real.sqrt (d : ℝ) ≤ Real.sqrt (d - u : ℕ) + Real.sqrt (d - (t - 1 - u) : ℕ) := by
    intro u hu
    have hu' := Finset.mem_range.mp hu
    have hnat : d ≤ (d - u) + (d - (t - 1 - u)) := by omega
    have hreal : (d : ℝ) ≤ (d - u : ℕ) + (d - (t - 1 - u) : ℕ) := by exact_mod_cast hnat
    have hs := Real.sq_sqrt (Nat.cast_nonneg d (α := ℝ))
    have hs₁ := Real.sq_sqrt (Nat.cast_nonneg (d - u) (α := ℝ))
    have hs₂ := Real.sq_sqrt (Nat.cast_nonneg (d - (t - 1 - u)) (α := ℝ))
    have hn := Real.sqrt_nonneg (d : ℝ)
    have hn₁ := Real.sqrt_nonneg (d - u : ℕ)
    have hn₂ := Real.sqrt_nonneg (d - (t - 1 - u) : ℕ)
    nlinarith [mul_nonneg hn₁ hn₂]
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun u => Real.sqrt (d - u : ℕ)) t] at hsum
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, two_mul] using hsum

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- Every position with this endpoint is at least the canonical plateau start. -/
theorem bandStart_le_of_rightEnd_eq (x : CWord n V) (p : Fin n) {q : ℕ}
    (he : rightEnd x n q = bandEnd x p) : bandStart x p ≤ q := by
  by_cases hqp : q ≤ p.val
  · exact bandStart_le x p hqp he
  · exact (bandStart_spec x p).1.trans (by omega)

/-- The canonical left endpoint is constant on each right-endpoint plateau. -/
theorem bandStart_eq_of_bandEnd_eq (x : CWord n V) {p q : Fin n}
    (he : bandEnd x p = bandEnd x q) : bandStart x p = bandStart x q := by
  apply Nat.le_antisymm
  · exact bandStart_le_of_rightEnd_eq x p ((bandStart_spec x q).2.trans he.symm)
  · exact bandStart_le_of_rightEnd_eq x q ((bandStart_spec x p).2.trans he)

/-- The canonical band size is constant on each right-endpoint plateau. -/
theorem bandSize_eq_of_bandEnd_eq (x : CWord n V) {p q : Fin n}
    (he : bandEnd x p = bandEnd x q) : bandSize x p = bandSize x q := by
  unfold bandSize
  rw [he, bandStart_eq_of_bandEnd_eq x he]

/-- All pivot positions sharing a fixed canonical right endpoint. -/
noncomputable def plateau (x : CWord n V) (e : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun p => bandEnd x p = e

@[simp] theorem mem_plateau (x : CWord n V) (e : ℕ) (p : Fin n) :
    p ∈ plateau x e ↔ bandEnd x p = e := by
  classical
  simp [plateau]

/-- The last position with a specified maximal compatible-prefix endpoint. -/
noncomputable def plateauLast (x : CWord n V) (e : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun q => q < n ∧ rightEnd x n q = e) n

/-- A realized plateau has a last member in the physical word. -/
theorem plateauLast_spec (x : CWord n V) (p : Fin n) :
    plateauLast x (bandEnd x p) < n ∧
      rightEnd x n (plateauLast x (bandEnd x p)) = bandEnd x p := by
  classical
  exact Nat.findGreatest_spec (P := fun q => q < n ∧ rightEnd x n q = bandEnd x p)
    p.isLt.le ⟨p.isLt, rfl⟩

/-- Every plateau member is no later than its last member. -/
theorem le_plateauLast (x : CWord n V) {p q : Fin n}
    (he : bandEnd x q = bandEnd x p) : q.val ≤ plateauLast x (bandEnd x p) := by
  classical
  exact Nat.le_findGreatest q.isLt.le ⟨q.isLt, he⟩

/-- A right-endpoint plateau is exactly a consecutive interval. -/
theorem plateau_eq_interval (x : CWord n V) (p : Fin n) :
    plateau x (bandEnd x p) =
      interval n (bandStart x p) (plateauLast x (bandEnd x p) + 1) := by
  ext q
  rw [mem_plateau, mem_interval]
  constructor
  · intro he
    exact ⟨bandStart_le_of_rightEnd_eq x p he, Nat.lt_add_one_of_le (le_plateauLast x he)⟩
  · rintro ⟨hl, hr⟩
    have h₁ := rightEnd_mono x hl q.isLt.le
    have h₂ := rightEnd_mono x (show q.val ≤ plateauLast x (bandEnd x p) by omega)
      (plateauLast_spec x p).1.le
    rw [(bandStart_spec x p).2] at h₁
    rw [(plateauLast_spec x p).2] at h₂
    exact Nat.le_antisymm h₂ h₁

/-- The number of pivots in a plateau is no larger than their canonical band. -/
theorem plateau_length_le (x : CWord n V) (p : Fin n) :
    plateauLast x (bandEnd x p) + 1 - bandStart x p ≤ bandSize x p := by
  have hspec := plateauLast_spec x p
  have hpos := radiusAt_pos x hspec.1
  have he := hspec.2
  dsimp [rightEnd] at he
  dsimp [bandSize]
  omega

/-- The average-band bound holds separately on each endpoint plateau. -/
theorem plateau_band_sum_le (x : CWord n V) (p : Fin n) :
    (∑ q ∈ plateau x (bandEnd x p), Real.sqrt (bandSize x q)) ≤
      2 * ∑ q ∈ plateau x (bandEnd x p), Real.sqrt (radiusAt x n q.val) := by
  have hstopn : plateauLast x (bandEnd x p) + 1 ≤ n := (plateauLast_spec x p).1
  have hsizes : (∑ q ∈ plateau x (bandEnd x p), Real.sqrt (bandSize x q)) =
      (plateauLast x (bandEnd x p) + 1 - bandStart x p : ℕ) * Real.sqrt (bandSize x p) := by
    calc
      _ = ∑ _ ∈ plateau x (bandEnd x p), Real.sqrt (bandSize x p) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [bandSize_eq_of_bandEnd_eq x (mem_plateau x _ q |>.mp hq)]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, plateau_eq_interval, card_interval hstopn]
  have hradii : (∑ q ∈ plateau x (bandEnd x p), Real.sqrt (radiusAt x n q.val)) =
      ∑ u ∈ Finset.range (plateauLast x (bandEnd x p) + 1 - bandStart x p),
        Real.sqrt (bandSize x p - u : ℕ) := by
    rw [plateau_eq_interval, sum_interval_eq (fun q => Real.sqrt (radiusAt x n q)) hstopn]
    apply Finset.sum_congr rfl
    intro u hu
    have hu' := Finset.mem_range.mp hu
    let q : Fin n := ⟨bandStart x p + u, by omega⟩
    have hq : q ∈ plateau x (bandEnd x p) := by
      rw [plateau_eq_interval, mem_interval]
      dsimp [q]
      omega
    have he := (mem_plateau x _ q).mp hq
    change q.val + radiusAt x n q.val = bandEnd x p at he
    dsimp [q] at he
    have hrad : radiusAt x n (bandStart x p + u) = bandSize x p - u := by
      unfold bandSize
      omega
    rw [hrad]
  rw [hsizes, hradii]
  exact plateau_sqrt_sum _ _ (plateau_length_le x p)

/-- The sum of square roots of canonical band sizes is at most twice the
compatible-prefix potential. This replaces Lemma (Average compatible-band size)
with the harmless absolute constant 2 instead of 3/2. -/
theorem average_band_size (x : CWord n V) :
    (∑ p : Fin n, Real.sqrt (bandSize x p)) ≤ 2 * potential x := by
  classical
  let es := Finset.univ.image (bandEnd x)
  have hsplit (f : Fin n → ℝ) :
      (∑ e ∈ es, ∑ p ∈ plateau x e, f p) = ∑ p : Fin n, f p := by
    exact Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := es) (g := bandEnd x)
      (fun p hp => Finset.mem_image_of_mem (bandEnd x) hp) f
  have hI : interval n 0 n = Finset.univ := by ext i; simp [i.isLt]
  calc
    _ = ∑ e ∈ es, ∑ p ∈ plateau x e, Real.sqrt (bandSize x p) := (hsplit _).symm
    _ ≤ ∑ e ∈ es, 2 * ∑ p ∈ plateau x e, Real.sqrt (radiusAt x n p.val) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact plateau_band_sum_le x p
    _ = 2 * ∑ p : Fin n, Real.sqrt (radiusAt x n p.val) := by
      rw [← Finset.mul_sum, hsplit]
    _ = _ := by simp only [potential, intervalPotential, hI]

end MonoidProduct.ColoredInversion
