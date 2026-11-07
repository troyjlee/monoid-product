import MonoidProduct.Stock.ColoredDefs

/-!
# Compatible-prefix radii and the restriction potential

Section 3 of `colored_inversion_stock_root_proof.tex`. The ambient-coordinate
formulation keeps both children inside the original word. `intervalPotential`
uses the child's physical right endpoint, so it is an actual restricted radius,
not a potential inherited unchanged from the parent.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The maximal compatible-prefix length at `p`, capped at endpoint `r`.
It is zero when `p ≥ r`. -/
noncomputable def radiusAt (x : CWord n V) (r p : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun d => Compatible x (interval n p (p + d))) (r - p)

/-- Sum of square roots of the maximal compatible-prefix lengths in `[l,r)`. -/
noncomputable def intervalPotential (x : CWord n V) (l r : ℕ) : ℝ :=
  ∑ p ∈ interval n l r, Real.sqrt (radiusAt x r p.val)

/-- The compatible-prefix potential of the entire input. -/
noncomputable def potential (x : CWord n V) : ℝ := intervalPotential x 0 n

/-- The maximal compatible prefix never exceeds the available suffix. -/
theorem radiusAt_le (x : CWord n V) (r p : ℕ) : radiusAt x r p ≤ r - p := by
  classical
  exact Nat.findGreatest_le _

/-- An interval with equal endpoints is empty. -/
@[simp] theorem interval_self (n p : ℕ) : interval n p p = ∅ := by
  ext i
  simp [mem_interval]

/-- The maximal compatible prefix is itself compatible, including the empty case. -/
theorem radiusAt_compatible (x : CWord n V) (r p : ℕ) :
    Compatible x (interval n p (p + radiusAt x r p)) := by
  classical
  unfold radiusAt
  exact Nat.findGreatest_spec (P := fun d => Compatible x (interval n p (p + d)))
    (m := 0) (Nat.zero_le _) (by simp)


/-- Any compatible prefix inside the cap is bounded by the maximal radius. -/
theorem le_radiusAt (x : CWord n V) {r p d : ℕ} (hd : d ≤ r - p)
    (hc : Compatible x (interval n p (p + d))) : d ≤ radiusAt x r p := by
  classical
  exact Nat.le_findGreatest hd hc

/-- Characterize all compatible prefix lengths below the endpoint cap. -/
theorem compatible_prefix_iff (x : CWord n V) {r p d : ℕ} (hd : d ≤ r - p) :
    Compatible x (interval n p (p + d)) ↔ d ≤ radiusAt x r p := by
  constructor
  · exact le_radiusAt x hd
  · intro h
    exact (radiusAt_compatible x r p).mono (interval_subset le_rfl (by omega))

/-- The radius is monotone in the physical endpoint. -/
theorem radiusAt_mono (x : CWord n V) {r s p : ℕ} (hrs : r ≤ s) :
    radiusAt x r p ≤ radiusAt x s p := by
  classical
  exact Nat.findGreatest_mono_right _ (Nat.sub_le_sub_right hrs p)

/-- Each physical singleton is compatible. -/
theorem compatible_unit (x : CWord n V) (p : ℕ) :
    Compatible x (interval n p (p + 1)) := by
  intro i hi j hj a b ha hb
  simp only [mem_interval] at hi hj
  have hij : i = j := by apply Fin.ext; omega
  subst j
  rw [ha] at hb
  cases hb

/-- Every radius at a position strictly before the cap is at least one. -/
theorem radiusAt_pos (x : CWord n V) {r p : ℕ} (hpr : p < r) :
    0 < radiusAt x r p := by
  have h := le_radiusAt x (r := r) (p := p) (d := 1) (by omega) (compatible_unit x p)
  omega

/-- Empty intervals have zero potential. -/
@[simp] theorem intervalPotential_self (x : CWord n V) (p : ℕ) :
    intervalPotential x p p = 0 := by simp [intervalPotential]

/-- Every interval potential is nonnegative. -/
theorem intervalPotential_nonneg (x : CWord n V) (l r : ℕ) :
    0 ≤ intervalPotential x l r := by
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- A restricted interval has no more potential than its parent. -/
theorem intervalPotential_mono (x : CWord n V) {a b l r : ℕ}
    (hal : a ≤ l) (hrb : r ≤ b) :
    intervalPotential x l r ≤ intervalPotential x a b := by
  apply (Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (radiusAt_mono x hrb))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (interval_subset hal hrb)
    (fun i _ _ => Real.sqrt_nonneg _)

/-- Restriction to two disjoint physical subintervals does not increase potential.
This is equation (restriction) of the source proof. -/
theorem intervalPotential_disjoint (x : CWord n V) {a b l₁ r₁ l₂ r₂ : ℕ}
    (ha₁ : a ≤ l₁) (hr₁ : r₁ ≤ b) (ha₂ : a ≤ l₂) (hr₂ : r₂ ≤ b)
    (hd : Disjoint (interval n l₁ r₁) (interval n l₂ r₂)) :
    intervalPotential x l₁ r₁ + intervalPotential x l₂ r₂ ≤
      intervalPotential x a b := by
  calc
    _ ≤ (∑ p ∈ interval n l₁ r₁, Real.sqrt (radiusAt x b p.val)) +
        ∑ p ∈ interval n l₂ r₂, Real.sqrt (radiusAt x b p.val) := by
      apply add_le_add <;> apply Finset.sum_le_sum
      · intro i _; exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (radiusAt_mono x hr₁))
      · intro i _; exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (radiusAt_mono x hr₂))
    _ = ∑ p ∈ interval n l₁ r₁ ∪ interval n l₂ r₂,
        Real.sqrt (radiusAt x b p.val) := (Finset.sum_union hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (interval_subset ha₁ hr₁) (interval_subset ha₂ hr₂))
      (fun _ _ _ => Real.sqrt_nonneg _)

/-- The potential of a length-`n` word is at most `n √n`. -/
theorem potential_le (x : CWord n V) : potential x ≤ n * Real.sqrt n := by
  have hI : interval n 0 n = Finset.univ := by ext i; simp [i.isLt]
  unfold potential intervalPotential
  rw [hI]
  calc
    _ ≤ ∑ _ : Fin n, Real.sqrt (n : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr ((radiusAt_le x n i.val).trans (Nat.sub_le _ _)))
    _ = _ := by simp

/-- The right endpoint of a maximal compatible prefix. -/
noncomputable def rightEnd (x : CWord n V) (r p : ℕ) : ℕ := p + radiusAt x r p

/-- Dropping initial records cannot decrease the right endpoint of the maximal prefix. -/
theorem rightEnd_mono (x : CWord n V) {r p q : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    rightEnd x r p ≤ rightEnd x r q := by
  by_cases h : rightEnd x r p ≤ q
  · exact h.trans (Nat.le_add_right _ _)
  · have hle : rightEnd x r p ≤ r := by
      have := radiusAt_le x r p
      dsimp [rightEnd]
      omega
    have hc : Compatible x (interval n q (q + (rightEnd x r p - q))) := by
      have he : q + (rightEnd x r p - q) = rightEnd x r p := by omega
      rw [he]
      exact (radiusAt_compatible x r p).mono (interval_subset hpq le_rfl)
    have hh := le_radiusAt x (r := r) (p := q) (d := rightEnd x r p - q) (by omega) hc
    dsimp [rightEnd] at *
    omega

/-- Reducing the physical cap truncates the radius at exactly the new endpoint. -/
theorem radiusAt_eq_min (x : CWord n V) {r s p : ℕ} (hrs : r ≤ s) :
    radiusAt x r p = min (radiusAt x s p) (r - p) := by
  apply Nat.le_antisymm
  · exact le_min (radiusAt_mono x hrs) (radiusAt_le x r p)
  · apply le_radiusAt x (min_le_right _ _)
    exact (radiusAt_compatible x s p).mono
      (interval_subset le_rfl (Nat.add_le_add_left (min_le_left _ _) p))

/-- Reindex a sum over a physical interval by consecutive natural offsets. -/
theorem sum_interval_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {l r : ℕ} (hr : r ≤ n) :
    (∑ i ∈ interval n l r, f i.val) = ∑ k ∈ Finset.range (r - l), f (l + k) := by
  symm
  apply Finset.sum_bij (fun k hk => (⟨l + k, by have := Finset.mem_range.mp hk; omega⟩ : Fin n))
  · intro k hk
    simp only [mem_interval]
    have := Finset.mem_range.mp hk
    omega
  · intro i _ j _ hij
    have := congrArg Fin.val hij
    dsimp at this
    omega
  · intro j hj
    simp only [mem_interval] at hj
    refine ⟨j.val - l, Finset.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    dsimp
    omega
  · intro _ _; rfl

/-- The cardinality of a physical interval is its endpoint difference. -/
theorem card_interval {l r : ℕ} (hr : r ≤ n) : (interval n l r).card = r - l := by
  simpa using sum_interval_eq (n := n) (fun _ => (1 : ℕ)) hr

/-- The potential can equivalently be summed over consecutive offsets. -/
theorem intervalPotential_eq_sum_range (x : CWord n V) {l r : ℕ} (hr : r ≤ n) :
    intervalPotential x l r = ∑ k ∈ Finset.range (r - l),
      Real.sqrt (radiusAt x r (l + k)) := by
  unfold intervalPotential
  exact sum_interval_eq (fun p => Real.sqrt (radiusAt x r p)) hr

/-- Split a physical interval sum at any two ordered cut points. -/
theorem sum_interval_split {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {l r : ℕ} (hlr : l ≤ r) (_hrn : r ≤ n) :
    (∑ i ∈ interval n 0 n, f i.val) =
      (∑ i ∈ interval n 0 l, f i.val) + (∑ i ∈ interval n l r, f i.val) +
      ∑ i ∈ interval n r n, f i.val := by
  have hdis₁ : Disjoint (interval n 0 l) (interval n l r) := by
    rw [Finset.disjoint_left]; intro i hi hj; simp only [mem_interval] at hi hj; omega
  have hdis₂ : Disjoint (interval n 0 l ∪ interval n l r) (interval n r n) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_union, mem_interval] at hi hj
    rcases hi with hi | hi <;> omega
  have he : interval n 0 n = (interval n 0 l ∪ interval n l r) ∪ interval n r n := by
    ext i
    simp only [Finset.mem_union, mem_interval]
    have := i.isLt
    omega
  rw [he, Finset.sum_union hdis₂, Finset.sum_union hdis₁]

end MonoidProduct.ColoredInversion
