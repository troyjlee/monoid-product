import MonoidProduct.Stock.ColoredGeometryAverage

/-!
# Synthetic-word implementation of maximal left extension

After a tentative right block `[p,r)` is obtained, read that block in its
original order and then `[0,p)` in reverse order. Prefix growth/search on this
synthetic word performs the same canonical left extension. Every prefix that
reaches the left side contains the full tentative right block. Prefixes wholly
inside an erroneous right block may safely terminate with FAIL earlier.

If the tentative right block is exact, the synthetic compatible radius is the
canonical band size. If it overshoots, the radius is the original right radius.
This equivalent implementation avoids special supplied-set growth accounting.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n m : ℕ}

/-- Compatibility commutes with any known physical-coordinate map. -/
theorem compatible_image (x : CWord n V) (e : Fin m → Fin n) (S : Finset (Fin m)) :
    Compatible (x ∘ e) S ↔ Compatible x (S.image e) := by
  constructor
  · intro hc i hi j hj a b ha hb
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact hc i' hi' j' hj' a b ha hb
  · intro hc i hi j hj a b ha hb
    exact hc (e i) (Finset.mem_image_of_mem e hi) (e j) (Finset.mem_image_of_mem e hj) a b ha hb

/-- The right block first, followed by left positions in reverse order. -/
def leftWordIndex (p : Fin n) (r : ℕ) (hr : r ≤ n) (k : Fin r) : Fin n :=
  if hk : k.val < r - p.val then
    ⟨p.val + k.val, by omega⟩
  else ⟨r - 1 - k.val, by have := k.isLt; omega⟩

/-- A synthetic word used to reduce maximal left extension to prefix search. -/
def leftWord (x : CWord n V) (p : Fin n) (r : ℕ) (hr : r ≤ n) : CWord r V :=
  x ∘ leftWordIndex p r hr

/-- The synthetic coordinate map has no duplicate physical queries. -/
theorem leftWordIndex_injective (p : Fin n) (r : ℕ) (hr : r ≤ n) (hp : p.val ≤ r) :
    Function.Injective (leftWordIndex p r hr) := by
  intro i j he
  have hv := congrArg Fin.val he
  unfold leftWordIndex at hv
  split_ifs at hv with hi hj
  all_goals
    simp only [Fin.val_mk] at hv
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega

/-- Prefixes wholly inside the tentative right block are the original right prefixes. -/
theorem leftWord_image_short (p : Fin n) (r : ℕ) (hr : r ≤ n) {h : ℕ}
    (hh : h ≤ r - p.val) :
    (interval r 0 h).image (leftWordIndex p r hr) = interval n p.val (p.val + h) := by
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hkv := (mem_interval.mp hk).2
    simp only [leftWordIndex, dif_pos (show k.val < r - p.val by omega), mem_interval]
    omega
  · intro hj
    simp only [mem_interval] at hj
    let k : Fin r := ⟨j.val - p.val, by omega⟩
    refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
    · simp only [mem_interval]; dsimp [k]; omega
    · have hk : k.val < r - p.val := by dsimp [k]; omega
      simp only [leftWordIndex, dif_pos hk]
      apply Fin.ext
      dsimp [k]
      omega

/-- Once a prefix reaches leftward, its physical set is the entire enlarged block. -/
theorem leftWord_image_long (p : Fin n) (r : ℕ) (hr : r ≤ n) (hp : p.val ≤ r)
    {h : ℕ} (hl : r - p.val ≤ h) (hh : h ≤ r) :
    (interval r 0 h).image (leftWordIndex p r hr) = interval n (r - h) r := by
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hkv := (mem_interval.mp hk).2
    unfold leftWordIndex
    split_ifs with hk'
    all_goals simp only [mem_interval]; omega
  · intro hj
    simp only [mem_interval] at hj
    by_cases hjp : p.val ≤ j.val
    · let k : Fin r := ⟨j.val - p.val, by omega⟩
      have hk : k.val < r - p.val := by dsimp [k]; omega
      refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
      · simp only [mem_interval]; dsimp [k]; omega
      · simp only [leftWordIndex, dif_pos hk]
        apply Fin.ext
        dsimp [k]
        omega
    · let k : Fin r := ⟨r - 1 - j.val, by omega⟩
      have hk : ¬ k.val < r - p.val := by dsimp [k]; omega
      refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
      · simp only [mem_interval]; dsimp [k]; omega
      · simp only [leftWordIndex, dif_neg hk]
        apply Fin.ext
        dsimp [k]
        omega

/-- Compatibility before the right block ends is ordinary right-prefix compatibility. -/
theorem leftWord_compatible_short (x : CWord n V) (p : Fin n) (r : ℕ) (hr : r ≤ n)
    {h : ℕ} (hh : h ≤ r - p.val) :
    Compatible (leftWord x p r hr) (interval r 0 h) ↔
      Compatible x (interval n p.val (p.val + h)) := by
  rw [leftWord, compatible_image, leftWord_image_short p r hr hh]

/-- Compatibility after the right block ends is compatibility of its left extension. -/
theorem leftWord_compatible_long (x : CWord n V) (p : Fin n) (r : ℕ) (hr : r ≤ n)
    (hp : p.val ≤ r) {h : ℕ} (hl : r - p.val ≤ h) (hh : h ≤ r) :
    Compatible (leftWord x p r hr) (interval r 0 h) ↔
      Compatible x (interval n (r - h) r) := by
  rw [leftWord, compatible_image, leftWord_image_long p r hr hp hl hh]

/-- With the correct right endpoint, synthetic prefix search finds exactly the
canonical right-then-left band size. -/
theorem leftWord_radius_canonical (x : CWord n V) (p : Fin n) :
    radiusAt (leftWord x p (bandEnd x p) (bandEnd_bounds x p).2) (bandEnd x p) 0 =
      bandSize x p := by
  let r := bandEnd x p
  let l := bandStart x p
  have hlp : l ≤ p.val := (bandStart_spec x p).1
  have hpr : p.val < r := (bandEnd_bounds x p).1
  have hlr : l < r := bandStart_lt_end x p
  have hsize : bandSize x p = r - l := rfl
  let z := leftWord x p r (bandEnd_bounds x p).2
  have hc : Compatible z (interval r 0 (bandSize x p)) := by
    apply (leftWord_compatible_long x p r _ hpr.le (by omega) (by omega)).mpr
    have he : r - bandSize x p = l := by omega
    rw [he]
    exact band_compatible x p
  have hlo : bandSize x p ≤ radiusAt z r 0 :=
    le_radiusAt z (by omega) (by simpa only [Nat.zero_add] using hc)
  apply Nat.le_antisymm ?_ hlo
  by_contra hn
  have hrad := radiusAt_le z r 0
  have hpos : 0 < l := by omega
  have hc' : Compatible z (interval r 0 (bandSize x p + 1)) :=
    (radiusAt_compatible z r 0).mono (interval_subset le_rfl (by omega))
  have hphys := (leftWord_compatible_long x p r _ hpr.le
    (h := bandSize x p + 1) (by omega) (by omega)).mp hc'
  have he : r - (bandSize x p + 1) = l - 1 := by omega
  rw [he] at hphys
  exact band_left_maximal x p hpos hphys

/-- If the tentative right endpoint overshoots, the synthetic prefix radius
is the original right radius, so erroneous right labels cannot inflate expected left work. -/
theorem leftWord_radius_overshoot (x : CWord n V) (p : Fin n) (r : ℕ) (hr : r ≤ n)
    (hover : bandEnd x p < r) :
    radiusAt (leftWord x p r hr) r 0 = radiusAt x n p.val := by
  let R := radiusAt x n p.val
  have hRp : p.val + R < r := hover
  let z := leftWord x p r hr
  have hc : Compatible z (interval r 0 R) :=
    (leftWord_compatible_short x p r hr (by omega)).mpr (radiusAt_compatible x n p.val)
  have hlo : R ≤ radiusAt z r 0 := le_radiusAt z (by omega)
    (by simpa only [Nat.zero_add] using hc)
  apply Nat.le_antisymm ?_ hlo
  by_contra hn
  have hc' : Compatible z (interval r 0 (R + 1)) :=
    (radiusAt_compatible z r 0).mono (interval_subset le_rfl (by omega))
  have hphys := (leftWord_compatible_short x p r hr (h := R + 1) (by omega)).mp hc'
  have hbad := le_radiusAt x (r := n) (p := p.val) (d := R + 1) (by omega) hphys
  dsimp [R] at hbad
  omega

/-- Every upward tentative right endpoint yields a synthetic radius no larger
than the true canonical band's size. -/
theorem leftWord_radius_le_bandSize (x : CWord n V) (p : Fin n) (r : ℕ) (hr : r ≤ n)
    (hup : bandEnd x p ≤ r) :
    radiusAt (leftWord x p r hr) r 0 ≤ bandSize x p := by
  rcases hup.eq_or_lt with he | hlt
  · subst r
    exact (leftWord_radius_canonical x p).le
  · rw [leftWord_radius_overshoot x p r hr hlt]
    have hs := (bandStart_spec x p).1
    unfold bandSize bandEnd rightEnd
    omega

end MonoidProduct.ColoredInversion
