import MonoidProduct.Stock.ColoredGeometry

/-!
# Reindexing the compatible-prefix potential

Bridges the ambient-coordinate geometry to actual shorter recursive inputs.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- Compatibility agrees between a subword interval and its physical image. -/
theorem subword_compatible (x : CWord n V) (l r : ℕ) (hr : r ≤ n)
    {a b : ℕ} (hb : b ≤ r - l) :
    Compatible (subword x l r hr) (interval (r - l) a b) ↔
      Compatible x (interval n (l + a) (l + b)) := by
  constructor
  · intro hc i hi j hj u v hri hbj
    simp only [mem_interval] at hi hj
    let i' : Fin (r - l) := ⟨i.val - l, by omega⟩
    let j' : Fin (r - l) := ⟨j.val - l, by omega⟩
    have hei : subwordIndex l r hr i' = i := by apply Fin.ext; dsimp [subwordIndex, i']; omega
    have hej : subwordIndex l r hr j' = j := by apply Fin.ext; dsimp [subwordIndex, j']; omega
    exact hc i' (by simp only [mem_interval]; dsimp [i']; omega)
      j' (by simp only [mem_interval]; dsimp [j']; omega) u v
      (by simpa only [subword_apply, hei] using hri)
      (by simpa only [subword_apply, hej] using hbj)
  · intro hc i hi j hj u v hri hbj
    simp only [mem_interval] at hi hj
    exact hc (subwordIndex l r hr i) (by simp only [mem_interval, subwordIndex]; omega)
      (subwordIndex l r hr j) (by simp only [mem_interval, subwordIndex]; omega) u v hri hbj

/-- Every maximal compatible-prefix radius is preserved by physical reindexing. -/
theorem subword_radiusAt (x : CWord n V) (l r : ℕ) (hr : r ≤ n)
    (p : ℕ) (hp : p ≤ r - l) :
    radiusAt (subword x l r hr) (r - l) p = radiusAt x r (l + p) := by
  apply Nat.le_antisymm
  · have hd := radiusAt_le (subword x l r hr) (r - l) p
    apply le_radiusAt x (by omega)
    have hc := (subword_compatible x l r hr (a := p)
      (b := p + radiusAt (subword x l r hr) (r - l) p) (by omega)).mp
        (radiusAt_compatible (subword x l r hr) (r - l) p)
    simpa only [Nat.add_assoc] using hc
  · have hd := radiusAt_le x r (l + p)
    apply le_radiusAt (subword x l r hr) (by omega)
    apply (subword_compatible x l r hr (a := p)
      (b := p + radiusAt x r (l + p)) (by omega)).mpr
    simpa only [Nat.add_assoc] using radiusAt_compatible x r (l + p)

/-- Reindexing a child produces exactly its interval potential, with no slack. -/
theorem subword_potential (x : CWord n V) (l r : ℕ) (hr : r ≤ n) (hlr : l ≤ r) :
    potential (subword x l r hr) = intervalPotential x l r := by
  unfold potential intervalPotential
  apply Finset.sum_bij (fun i _ => subwordIndex l r hr i)
  · intro i _; exact subwordIndex_mem l r hr i
  · intro i _ j _ hij
    apply Fin.ext
    have := congrArg Fin.val hij
    dsimp [subwordIndex] at this
    omega
  · intro j hj
    simp only [mem_interval] at hj
    let i : Fin (r - l) := ⟨j.val - l, by omega⟩
    refine ⟨i, by simp only [mem_interval]; exact ⟨Nat.zero_le _, i.isLt⟩, ?_⟩
    apply Fin.ext
    dsimp [subwordIndex, i]
    omega
  · intro i _
    congr 1
    exact_mod_cast subword_radiusAt x l r hr i.val i.isLt.le

/-- The sum of the two actual child potentials is bounded by the parent potential. -/
theorem child_potential_le (x : CWord n V) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    potential (subword x 0 l (hlr.trans hr)) + potential (subword x r n le_rfl) ≤
      potential x := by
  rw [subword_potential x 0 l _ (Nat.zero_le _), subword_potential x r n _ hr]
  exact intervalPotential_disjoint x (Nat.zero_le _) (hlr.trans hr) (Nat.zero_le _) le_rfl
    (by rw [Finset.disjoint_left]; intro i hi hj; simp only [mem_interval] at hi hj; omega)

end MonoidProduct.ColoredInversion
