import MonoidProduct.Stock.ColoredGeometryErasure

/-!
# Canonical right-then-left compatible bands

The canonical band is specified by the earliest point on the plateau of the
maximal-right-endpoint function. It is maximal on both sides and produces a
witness, a whole compatible input, or a guarded erasure.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The endpoint reached by maximal right extension from the pivot. -/
noncomputable def bandEnd (x : CWord n V) (p : Fin n) : ℕ := rightEnd x n p.val

/-- The earliest point on the pivot's right-endpoint plateau; equivalently the
maximal compatible left extension after the right extension. -/
noncomputable def bandStart (x : CWord n V) (p : Fin n) : ℕ := by
  classical
  exact Nat.find (show ∃ q, q ≤ p.val ∧ rightEnd x n q = bandEnd x p from ⟨p.val, le_rfl, rfl⟩)

/-- The length of the canonical compatible band. -/
noncomputable def bandSize (x : CWord n V) (p : Fin n) : ℕ := bandEnd x p - bandStart x p

/-- The canonical left endpoint is on the pivot's endpoint plateau and precedes it. -/
theorem bandStart_spec (x : CWord n V) (p : Fin n) :
    bandStart x p ≤ p.val ∧ rightEnd x n (bandStart x p) = bandEnd x p := by
  classical
  exact Nat.find_spec (show ∃ q, q ≤ p.val ∧ rightEnd x n q = bandEnd x p from
    ⟨p.val, le_rfl, rfl⟩)

/-- The canonical left endpoint is the earliest point of this plateau. -/
theorem bandStart_le (x : CWord n V) (p : Fin n) {q : ℕ} (hqp : q ≤ p.val)
    (he : rightEnd x n q = bandEnd x p) : bandStart x p ≤ q := by
  classical
  exact Nat.find_min' _ ⟨hqp, he⟩

/-- The canonical right endpoint is within the word and strictly after the pivot. -/
theorem bandEnd_bounds (x : CWord n V) (p : Fin n) :
    p.val < bandEnd x p ∧ bandEnd x p ≤ n := by
  have hpos := radiusAt_pos x p.isLt
  have hle := radiusAt_le x n p.val
  dsimp [bandEnd, rightEnd]
  omega

/-- The canonical band is nonempty. -/
theorem bandStart_lt_end (x : CWord n V) (p : Fin n) : bandStart x p < bandEnd x p :=
  (bandStart_spec x p).1.trans_lt (bandEnd_bounds x p).1

/-- The canonical band is compatible. -/
theorem band_compatible (x : CWord n V) (p : Fin n) :
    Compatible x (interval n (bandStart x p) (bandEnd x p)) := by
  rw [← (bandStart_spec x p).2]
  exact radiusAt_compatible x n (bandStart x p)

/-- If there is a right neighbor, adding it to the canonical band is incompatible. -/
theorem band_right_maximal (x : CWord n V) (p : Fin n) (hr : bandEnd x p < n) :
    ¬ Compatible x (interval n (bandStart x p) (bandEnd x p + 1)) := by
  intro hc
  have hc' : Compatible x (interval n p.val (p.val + (radiusAt x n p.val + 1))) := by
    have he : p.val + (radiusAt x n p.val + 1) = bandEnd x p + 1 := by
      dsimp [bandEnd, rightEnd]; omega
    rw [he]
    exact hc.mono (interval_subset (bandStart_spec x p).1 le_rfl)
  have hh := le_radiusAt x (r := n) (p := p.val) (d := radiusAt x n p.val + 1)
    (by dsimp [bandEnd, rightEnd] at hr; omega) hc'
  omega

/-- If there is a left neighbor, adding it to the canonical band is incompatible. -/
theorem band_left_maximal (x : CWord n V) (p : Fin n) (hl : 0 < bandStart x p) :
    ¬ Compatible x (interval n (bandStart x p - 1) (bandEnd x p)) := by
  intro hc
  let q := bandStart x p - 1
  have hqp : q ≤ p.val := by have := (bandStart_spec x p).1; dsimp [q]; omega
  have hqr : q ≤ bandEnd x p := hqp.trans (bandEnd_bounds x p).1.le
  have hc' : Compatible x (interval n q (q + (bandEnd x p - q))) := by
    have he : q + (bandEnd x p - q) = bandEnd x p := by omega
    simpa only [he] using hc
  have hrad := le_radiusAt x (r := n) (p := q) (d := bandEnd x p - q)
    (by have := (bandEnd_bounds x p).2; omega) hc'
  have hmono := rightEnd_mono x hqp p.isLt.le
  have he : rightEnd x n q = bandEnd x p := by
    change rightEnd x n q ≤ bandEnd x p at hmono
    dsimp [rightEnd] at *
    omega
  have hmin := bandStart_le x p hqp he
  dsimp [q] at hmin
  omega

/-- Incompatibility created by one new record has an authentic opposite-color
record inside the old compatible set. -/
theorem incompatible_insert {x : CWord n V} {S : Finset (Fin n)} {g : Fin n}
    (hc : Compatible x S) (hn : ¬ Compatible x (insert g S)) :
    (∃ k ∈ S, ∃ a b, x g = .red a ∧ x k = .blue b ∧ a < b) ∨
    (∃ k ∈ S, ∃ a b, x k = .red a ∧ x g = .blue b ∧ a < b) := by
  classical
  unfold Compatible at hn
  push Not at hn
  obtain ⟨i, hi, j, hj, a, b, ha, hb, hab⟩ := hn
  simp only [Finset.mem_insert] at hi hj
  rcases hi with rfl | hi
  · rcases hj with rfl | hj
    · rw [ha] at hb; cases hb
    · exact Or.inl ⟨j, hj, a, b, ha, hb, hab⟩
  · rcases hj with rfl | hj
    · exact Or.inr ⟨i, hi, a, b, ha, hb, hab⟩
    · exact (not_lt_of_ge (hc i hi j hj a b ha hb) hab).elim

/-- On a negative input, the canonical band's failing neighbors are exactly
outward-colored erasure guards. -/
theorem canonical_guarded (x : CWord n V) (p : Fin n)
    (hneg : ¬ ∃ i j, IsWitness x i j) : Guarded x (bandStart x p) (bandEnd x p) := by
  refine ⟨bandStart_lt_end x p, (bandEnd_bounds x p).2, band_compatible x p, ?_, ?_⟩
  · intro hl
    let g : Fin n := ⟨bandStart x p - 1, by have := (bandStart_spec x p).1; have := p.isLt; omega⟩
    have he : insert g (interval n (bandStart x p) (bandEnd x p)) =
        interval n (bandStart x p - 1) (bandEnd x p) := by
      ext i
      simp only [Finset.mem_insert, mem_interval, Fin.ext_iff]
      dsimp [g]
      have := bandStart_lt_end x p
      omega
    have hn : ¬ Compatible x (insert g (interval n (bandStart x p) (bandEnd x p))) := by
      rw [he]; exact band_left_maximal x p hl
    rcases incompatible_insert (band_compatible x p) hn with hbad | hguard
    · obtain ⟨k, hk, a, b, hgr, hkb, hab⟩ := hbad
      have hk' := (mem_interval.mp hk).1
      exact (hneg ⟨g, k, by change g.val < k.val; dsimp [g]; omega, a, b, hgr, hkb, hab⟩).elim
    · obtain ⟨k, hk, a, b, hkr, hgb, hab⟩ := hguard
      exact ⟨g, rfl, k, hk, a, b, hgb, hkr, hab⟩
  · intro hr
    let g : Fin n := ⟨bandEnd x p, hr⟩
    have he : insert g (interval n (bandStart x p) (bandEnd x p)) =
        interval n (bandStart x p) (bandEnd x p + 1) := by
      ext i
      simp only [Finset.mem_insert, mem_interval, Fin.ext_iff]
      dsimp [g]
      have := bandStart_lt_end x p
      omega
    have hn : ¬ Compatible x (insert g (interval n (bandStart x p) (bandEnd x p))) := by
      rw [he]; exact band_right_maximal x p hr
    rcases incompatible_insert (band_compatible x p) hn with hguard | hbad
    · obtain ⟨k, hk, a, b, hgr, hkb, hab⟩ := hguard
      exact ⟨g, rfl, k, hk, a, b, hgr, hkb, hab⟩
    · obtain ⟨k, hk, a, b, hkr, hgb, hab⟩ := hbad
      exact (hneg ⟨k, g, (mem_interval.mp hk).2, a, b, hkr, hgb, hab⟩).elim

/-- Canonical construction returns a witness, the entire compatible word, or a
nontrivial guarded erasure. This is the final assertion of Section 3. -/
theorem canonical_outcome (x : CWord n V) (p : Fin n) :
    (∃ i j, IsWitness x i j) ∨
    (bandStart x p = 0 ∧ bandEnd x p = n ∧ Compatible x (interval n 0 n)) ∨
    (Guarded x (bandStart x p) (bandEnd x p) ∧ (0 < bandStart x p ∨ bandEnd x p < n)) := by
  classical
  by_cases hpos : ∃ i j, IsWitness x i j
  · exact Or.inl hpos
  · have hguard := canonical_guarded x p hpos
    right
    by_cases hl : bandStart x p = 0
    · by_cases hr : bandEnd x p = n
      · exact Or.inl ⟨hl, hr, by simpa only [hl, hr] using hguard.compatible⟩
      · exact Or.inr ⟨hguard, Or.inr (lt_of_le_of_ne hguard.endpoint hr)⟩
    · exact Or.inr ⟨hguard, Or.inl (Nat.pos_of_ne_zero hl)⟩

end MonoidProduct.ColoredInversion
