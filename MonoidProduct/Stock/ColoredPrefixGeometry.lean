import MonoidProduct.Stock.ColoredGeometry

/-!
# Compatible-prefix binary-search invariants

The lower endpoint is certified compatible only on successful paths. The upper
endpoint is always certified incompatible, which makes erroneous returns
one-sided: they cannot precede the first incompatible prefix.
-/
namespace MonoidProduct.ColoredInversion

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- Compatibility of a prefix augmented by a fixed initial set of records. -/
def PrefixCompatible (x : CWord n V) (base : Finset (Fin n)) (h : ℕ) : Prop :=
  Compatible x (base ∪ interval n 0 h)

/-- Compatibility is inherited by shorter prefixes, even with an initial set. -/
theorem PrefixCompatible.mono {x : CWord n V} {base : Finset (Fin n)} {a b : ℕ}
    (h : PrefixCompatible x base b) (hab : a ≤ b) : PrefixCompatible x base a :=
  Compatible.mono h (Finset.union_subset_union_right (interval_subset le_rfl hab))

/-- The exact first incompatible prefix, with its full minimality certificate. -/
structure FirstBadPrefix (x : CWord n V) (base : Finset (Fin n)) (h : ℕ) : Prop where
  endpoint : h ≤ n
  bad : ¬ PrefixCompatible x base h
  before : ∀ a < h, PrefixCompatible x base a

/-- An incompatible physical prefix guarantees existence of the first bad prefix. -/
theorem exists_firstBadPrefix (x : CWord n V) (base : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hbad : ¬ PrefixCompatible x base b) :
    ∃ h, FirstBadPrefix x base h := by
  classical
  let he : ∃ h, ¬ PrefixCompatible x base h := ⟨b, hbad⟩
  refine ⟨Nat.find he, ⟨(Nat.find_min' he hbad).trans hb, Nat.find_spec he, ?_⟩⟩
  intro a ha
  exact not_not.mp (Nat.find_min he ha)

/-- Prefix compatibility is exactly comparison with the true first bad position. -/
theorem FirstBadPrefix.compatible_iff {x : CWord n V} {base : Finset (Fin n)} {h a : ℕ}
    (hh : FirstBadPrefix x base h) : PrefixCompatible x base a ↔ a < h := by
  constructor
  · intro ha
    by_contra hn
    exact hh.bad (ha.mono (by omega))
  · exact hh.before a

/-- Any certified incompatible prefix is an upper bound for the true answer. -/
theorem FirstBadPrefix.le_of_bad {x : CWord n V} {base : Finset (Fin n)} {h a : ℕ}
    (hh : FirstBadPrefix x base h) (ha : ¬ PrefixCompatible x base a) : h ≤ a := by
  by_contra hn
  exact ha (hh.before a (by omega))

/-- The first bad prefix without a supplied initial set is one more than the
maximal compatible radius, whenever the tested full prefix is incompatible. -/
theorem firstBadPrefix_radius (x : CWord n V) {b : ℕ} (hb : b ≤ n)
    (hbad : ¬ Compatible x (interval n 0 b)) :
    FirstBadPrefix x ∅ (radiusAt x b 0 + 1) := by
  have hrle : radiusAt x b 0 ≤ b := by simpa using radiusAt_le x b 0
  have hrlt : radiusAt x b 0 < b := by
    by_contra hn
    have he : radiusAt x b 0 = b := by omega
    have hc := radiusAt_compatible x b 0
    simp only [Nat.zero_add, he] at hc
    exact hbad hc
  refine ⟨by omega, ?_, ?_⟩
  · intro hc
    have hc' : Compatible x (interval n 0 (0 + (radiusAt x b 0 + 1))) := by
      simpa only [PrefixCompatible, Finset.empty_union, Nat.zero_add] using hc
    have hh := le_radiusAt x (r := b) (p := 0) (d := radiusAt x b 0 + 1) (by omega) hc'
    omega
  · intro a ha
    apply (radiusAt_compatible x b 0).mono
    simp only [Finset.empty_union]
    exact interval_subset le_rfl (by omega)

/-- Absorbing the next half appends exactly that physical interval to the prefix. -/
theorem prefix_interval_union {a m : ℕ} (ham : a ≤ m) :
    interval n 0 a ∪ interval n a m = interval n 0 m := by
  ext i
  simp only [Finset.mem_union, mem_interval]
  omega

/-- The cached prefix and newly queried half have precisely the tested prefix as their union. -/
theorem prefix_base_union (base : Finset (Fin n)) {a m : ℕ} (ham : a ≤ m) :
    (base ∪ interval n 0 a) ∪ interval n a m = base ∪ interval n 0 m := by
  rw [Finset.union_assoc, prefix_interval_union ham]

/-- A nonterminal binary-search midpoint lies strictly between both endpoints. -/
theorem prefix_midpoint_bounds {a b : ℕ} (h : a + 1 < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by omega

/-- Both possible binary-search children have at most three quarters of the
parent width, including the odd-width rounding case. -/
theorem prefix_midpoint_contract {a b : ℕ} (h : a + 1 < b) :
    4 * ((a + b) / 2 - a) ≤ 3 * (b - a) ∧
      4 * (b - (a + b) / 2) ≤ 3 * (b - a) := by omega

end MonoidProduct.ColoredInversion
