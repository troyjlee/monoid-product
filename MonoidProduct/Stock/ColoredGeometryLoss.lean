import MonoidProduct.Stock.ColoredGeometryErasure
import MonoidProduct.Stock.ColoredGeometryRestriction

/-!
# Exact potential loss under guarded erasure

A finite-sum telescoping proof of equation (loss), with the source constant 2.
No negativity assumption on either child is needed.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The left guard prevents a compatible prefix starting in the left child
from passing a witnessing red record inside the erased band. -/
theorem guarded_left_radius_le (x : CWord n V) {l r p : ℕ}
    (h : Guarded x l r) (hp : p < l) : radiusAt x n p ≤ r - p := by
  obtain ⟨g, hg, k, hk, a, b, hgb, hkr, hab⟩ := h.left (by omega)
  simp only [mem_interval] at hk
  by_contra hn
  have hc := radiusAt_compatible x n p
  have hgmem : g ∈ interval n p (p + radiusAt x n p) := by simp; omega
  have hkmem : k ∈ interval n p (p + radiusAt x n p) := by simp; omega
  exact (not_lt_of_ge (hc k hkmem g hgmem a b hkr hgb)) hab

/-- A retained left coordinate loses at most the telescoping square-root increment. -/
theorem guarded_left_sqrt_le (x : CWord n V) {l r p : ℕ}
    (h : Guarded x l r) (hp : p < l) :
    Real.sqrt (radiusAt x n p) ≤ Real.sqrt (radiusAt x l p) +
      (Real.sqrt ((l - p : ℕ) + (r - l : ℕ)) - Real.sqrt (l - p : ℕ)) := by
  have hln : l ≤ n := h.nonempty.le.trans h.endpoint
  rw [radiusAt_eq_min x hln]
  by_cases hr : radiusAt x n p ≤ l - p
  · rw [min_eq_left hr]
    have hs : Real.sqrt (l - p : ℕ) ≤ Real.sqrt ((l - p : ℕ) + (r - l : ℕ)) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg _))
    linarith
  · rw [min_eq_right (by omega)]
    have hbound := guarded_left_radius_le x h hp
    have he : r - p = (l - p) + (r - l) := by have := h.nonempty; omega
    rw [he] at hbound
    have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hbound)
    push_cast at hs
    linarith

/-- Shifted finite sums telescope, leaving only the `d` new endpoint terms. -/
theorem sum_sqrt_shift_le (l d : ℕ) :
    (∑ s ∈ Finset.range l, (Real.sqrt ((s + 1 + d : ℕ) : ℝ) -
      Real.sqrt ((s + 1 : ℕ) : ℝ))) ≤ d * Real.sqrt (l + d : ℕ) := by
  have hsplit : (∑ s ∈ Finset.range l, Real.sqrt ((s + 1 + d : ℕ) : ℝ)) +
      (∑ s ∈ Finset.range d, Real.sqrt ((s + 1 : ℕ) : ℝ)) =
      (∑ s ∈ Finset.range l, Real.sqrt ((s + 1 : ℕ) : ℝ)) +
      (∑ s ∈ Finset.range d, Real.sqrt ((s + 1 + l : ℕ) : ℝ)) := by
    have h₁ := Finset.sum_range_add (fun s => Real.sqrt ((s + 1 : ℕ) : ℝ)) d l
    have h₂ := Finset.sum_range_add (fun s => Real.sqrt ((s + 1 : ℕ) : ℝ)) l d
    rw [Nat.add_comm d l] at h₁
    rw [h₂] at h₁
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, add_comm] using h₁.symm
  have hnonneg : 0 ≤ ∑ s ∈ Finset.range d, Real.sqrt ((s + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have htail : (∑ s ∈ Finset.range d, Real.sqrt ((s + 1 + l : ℕ) : ℝ)) ≤
      d * Real.sqrt (l + d : ℕ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range d, Real.sqrt (l + d : ℕ) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Real.sqrt_le_sqrt
        exact_mod_cast (show s + 1 + l ≤ l + d by have := Finset.mem_range.mp hs; omega)
      _ = _ := by simp
  rw [Finset.sum_sub_distrib]
  linarith

/-- The total potential increase on the left child is at most `d √n`. -/
theorem guarded_left_sum_le (x : CWord n V) {l r : ℕ} (h : Guarded x l r) :
    (∑ p ∈ interval n 0 l, Real.sqrt (radiusAt x n p.val)) ≤
      intervalPotential x 0 l + (r - l : ℕ) * Real.sqrt n := by
  have hln : l ≤ n := h.nonempty.le.trans h.endpoint
  have hsum : (∑ p ∈ interval n 0 l, Real.sqrt (radiusAt x n p.val)) ≤
      intervalPotential x 0 l +
        ∑ p ∈ interval n 0 l, (Real.sqrt ((l - p.val : ℕ) + (r - l : ℕ)) -
          Real.sqrt (l - p.val : ℕ)) := by
    unfold intervalPotential
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    exact guarded_left_sqrt_le x h (mem_interval.mp hp).2
  have he : (∑ p ∈ interval n 0 l, (Real.sqrt ((l - p.val : ℕ) + (r - l : ℕ)) -
      Real.sqrt (l - p.val : ℕ))) =
      ∑ s ∈ Finset.range l, (Real.sqrt ((s + 1 + (r - l) : ℕ) : ℝ) -
        Real.sqrt ((s + 1 : ℕ) : ℝ)) := by
    rw [sum_interval_eq (fun t => Real.sqrt ((l - t : ℕ) + (r - l : ℕ)) -
      Real.sqrt (l - t : ℕ)) (l := 0) hln]
    simp only [Nat.sub_zero, Nat.zero_add]
    calc
      _ = ∑ p ∈ Finset.range l,
          (Real.sqrt (((l - 1 - p) + 1 + (r - l) : ℕ) : ℝ) -
            Real.sqrt (((l - 1 - p) + 1 : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have he : l - p = (l - 1 - p) + 1 := by have := Finset.mem_range.mp hp; omega
        simp only [he, Nat.cast_add]
      _ = _ := Finset.sum_range_reflect
        (fun s => Real.sqrt ((s + 1 + (r - l) : ℕ) : ℝ) - Real.sqrt ((s + 1 : ℕ) : ℝ)) l
  rw [he] at hsum
  have hs := sum_sqrt_shift_le l (r - l)
  have hlr : l + (r - l) = r := by have := h.nonempty; omega
  rw [hlr] at hs
  have hroot := Real.sqrt_le_sqrt (Nat.cast_le.mpr h.endpoint)
  have hmul := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (r - l) (α := ℝ))
  linarith

/-- The erased band's own potential is at most `d √n`. -/
theorem erased_sum_le (x : CWord n V) {l r : ℕ} (hr : r ≤ n) :
    (∑ p ∈ interval n l r, Real.sqrt (radiusAt x n p.val)) ≤
      (r - l : ℕ) * Real.sqrt n := by
  calc
    _ ≤ ∑ _ ∈ interval n l r, Real.sqrt (n : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr ((radiusAt_le x n p.val).trans (Nat.sub_le _ _)))
    _ = _ := by simp [card_interval hr]

/-- Guarded erasure loses at most `2 d √n` of the compatible-prefix potential.
The theorem holds on every input, including positive inputs. -/
theorem guarded_potential_loss (x : CWord n V) {l r : ℕ} (h : Guarded x l r) :
    potential x ≤ intervalPotential x 0 l + intervalPotential x r n +
      2 * (r - l : ℕ) * Real.sqrt n := by
  have hs := sum_interval_split (fun p => Real.sqrt (radiusAt x n p)) h.nonempty.le h.endpoint
  have hleft := guarded_left_sum_le x h
  have hmid := erased_sum_le x (l := l) h.endpoint
  change potential x = _ + _ + intervalPotential x r n at hs
  linarith

/-- The potential-loss inequality stated with actual shorter child words. -/
theorem guarded_child_potential_loss (x : CWord n V) {l r : ℕ} (h : Guarded x l r) :
    potential x ≤ potential (subword x 0 l (h.nonempty.le.trans h.endpoint)) +
      potential (subword x r n le_rfl) + 2 * (r - l : ℕ) * Real.sqrt n := by
  rw [subword_potential x 0 l _ (Nat.zero_le _), subword_potential x r n _ h.endpoint]
  exact guarded_potential_loss x h

end MonoidProduct.ColoredInversion
