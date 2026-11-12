import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Geometry

set_option linter.style.header false

/-!
# Stretching a hidden partition into two halves per atom

The partition used for two ordered streams (`hid:twostream` of
`square-root-products-and-optimization.tex`): every atom of mass `d` is stretched
to mass `2d` and split into two atoms of mass `d`.  The lattice is refined by two;
the atom `[s, t)` of `A` becomes the two atoms `[2s, s + t)` (the left half) and
`[s + t, 2t)` (the right half) of `A.stretch`.  The stretched partition reads the
original physical input: it is a relabelling of public ticks, not a new source.

* `mem_stretch_bd`: the stretched boundaries are the doubled boundaries and the
  split points `s + stop s` of the atoms.
* `stretch_start`, `stretch_stop`, `stretch_locate`, `stretch_mass`: the stretched
  atom of a tick `p` is a half of the original atom `[s, t)` of the tick `p / 2`,
  the right half exactly when `s + t ≤ p`; its payload is the original answer
  `(s, t, payload)` together with the side (`false` left, `true` right), and its
  mass is the original mass `t - s`.
* `HasLocator.stretch`: a containing query at a stretched tick `p` is the original
  containing query at `p / 2`; the returned endpoints determine the half.  The
  coefficient is unchanged, because each half is charged the original mass.
* `mem_stretch_starts`, `stretch_locate_left`, `stretch_locate_right`: the stretched
  atoms are exactly the two halves of the original atoms.  The left half of the atom
  starting at `s` starts at `2s`, the right half at `s + stop s`, and the halves of
  different atoms are in the original order (`stretch_right_lt_left`).
-/

namespace MonoidProduct.HiddenAtoms.Partition

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Finset

variable {X P : Type} (A : Partition X P)

/-- **The stretched partition**: the lattice is refined by two and the doubled atom
`[2s, 2t)` of every atom `[s, t)` is split into its left half `[2s, s + t)` and its
right half `[s + t, 2t)`, both of the original mass `t - s`.  The payload of a
stretched atom starting at `q` is the original atom (endpoints and payload) of the
tick `q / 2` together with the side, `true` exactly for a right half. -/
def stretch : Partition X ((ℕ × ℕ × P) × Bool) where
  lo := 2 * A.lo
  hi := 2 * A.hi
  lo_le_hi := Nat.mul_le_mul_left 2 A.lo_le_hi
  bd x := (A.bd x).image (2 * ·) ∪ (A.starts x).image fun s => s + A.stop x s
  lo_mem x := mem_union_left _ (mem_image_of_mem _ (A.lo_mem x))
  hi_mem x := mem_union_left _ (mem_image_of_mem _ (A.hi_mem x))
  bd_subset x b hb := by
    rcases mem_union.1 hb with hb | hb
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
      have h1 := lo_le_of_mem hu
      have h2 := le_hi_of_mem hu
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
      obtain ⟨hub, huh⟩ := mem_starts.1 hu
      have h1 := lo_le_of_mem hub
      have h2 := lt_stop (x := x) huh
      have h3 : A.stop x u ≤ A.hi := stop_le_hi
      exact mem_Icc.2 ⟨by omega, by omega⟩
  pay x q := (A.locate x (q / 2), decide (2 * A.start x (q / 2) < q))

@[simp] theorem stretch_lo : A.stretch.lo = 2 * A.lo := rfl

@[simp] theorem stretch_hi : A.stretch.hi = 2 * A.hi := rfl

theorem stretch_pay (x : X) (q : ℕ) :
    A.stretch.pay x q = (A.locate x (q / 2), decide (2 * A.start x (q / 2) < q)) := rfl

/-- The host mass doubles. -/
theorem stretch_hi_sub_lo : A.stretch.hi - A.stretch.lo = 2 * (A.hi - A.lo) := by
  simp only [stretch_lo, stretch_hi]
  omega

/-- **The stretched answer** at the tick `p`, from the original answer
`o = (s, t, z)` at the tick `p / 2`: the right half `[s + t, 2t)` when `s + t ≤ p`,
the left half `[2s, s + t)` otherwise; the payload is `o` with the side. -/
def halfOut (p : ℕ) (o : ℕ × ℕ × P) : ℕ × ℕ × ((ℕ × ℕ × P) × Bool) :=
  if o.1 + o.2.1 ≤ p then (o.1 + o.2.1, 2 * o.2.1, (o, true))
  else (2 * o.1, o.1 + o.2.1, (o, false))

/-- The stretched answer records the original answer. -/
theorem halfOut_orig (p : ℕ) (o : ℕ × ℕ × P) : (halfOut p o).2.2.1 = o := by
  unfold halfOut
  split_ifs <;> rfl

theorem halfOut_injective (p : ℕ) : Function.Injective (halfOut (P := P) p) := fun o o' h => by
  rw [← halfOut_orig p o, ← halfOut_orig p o', h]

variable {A} {x : X} {p q : ℕ}

/-- The stretched boundaries: the doubled boundaries and the split points. -/
theorem mem_stretch_bd {b : ℕ} :
    b ∈ A.stretch.bd x ↔ (∃ u ∈ A.bd x, b = 2 * u) ∨ ∃ u ∈ A.starts x, b = u + A.stop x u := by
  change b ∈ (A.bd x).image (2 * ·) ∪ (A.starts x).image (fun s => s + A.stop x s) ↔ _
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩

/-- The doubled left end of an atom is a stretched boundary. -/
theorem two_mul_mem_stretch_bd {u : ℕ} (hu : u ∈ A.bd x) : 2 * u ∈ A.stretch.bd x :=
  mem_stretch_bd.2 (Or.inl ⟨u, hu, rfl⟩)

/-- The split point of an atom is a stretched boundary. -/
theorem split_mem_stretch_bd {u : ℕ} (hu : u ∈ A.starts x) :
    u + A.stop x u ∈ A.stretch.bd x :=
  mem_stretch_bd.2 (Or.inr ⟨u, hu, rfl⟩)

/-- Every stretched boundary lies at or before the doubled left end of the atom of
`m`, at its split point, or at or after its doubled right end. -/
theorem stretch_bd_trichotomy {m : ℕ} (hm : A.lo ≤ m) (hm' : m < A.hi) {b : ℕ}
    (hb : b ∈ A.stretch.bd x) :
    b ≤ 2 * A.start x m ∨ b = A.start x m + A.stop x m ∨ 2 * A.stop x m ≤ b := by
  have hsm : A.start x m ≤ m := start_le_self
  have hmt : m < A.stop x m := lt_stop hm'
  rcases mem_stretch_bd.1 hb with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rcases le_or_gt u m with h | h
    · exact Or.inl (Nat.mul_le_mul_left 2 (le_start hu h))
    · exact Or.inr (Or.inr (Nat.mul_le_mul_left 2 (stop_le hu h)))
  · obtain ⟨hub, huh⟩ := mem_starts.1 hu
    have hut := lt_stop (x := x) huh
    rcases le_or_gt u m with h | h
    · have hus := le_start hub h
      rcases lt_or_eq_of_le hus with hlt | heq
      · have := stop_le (start_mem hm) hlt
        exact Or.inl (by omega)
      · subst heq
        exact Or.inr (Or.inl (by rw [stop_start hm']))
    · have := stop_le hub h
      exact Or.inr (Or.inr (by omega))

/-- **The left end of a stretched atom**: the split point `s + t` of the original
atom `[s, t)` of `p / 2` when `s + t ≤ p`, its doubled left end `2s` otherwise. -/
theorem stretch_start (hp : 2 * A.lo ≤ p) (hp' : p < 2 * A.hi) :
    A.stretch.start x p =
      if A.start x (p / 2) + A.stop x (p / 2) ≤ p then A.start x (p / 2) + A.stop x (p / 2)
      else 2 * A.start x (p / 2) := by
  have hlo : A.lo ≤ p / 2 := by omega
  have hhi : p / 2 < A.hi := by omega
  have hsm : A.start x (p / 2) ≤ p / 2 := start_le_self
  have hmt : p / 2 < A.stop x (p / 2) := lt_stop hhi
  have hs : A.start x (p / 2) ∈ A.starts x := mem_starts.2 ⟨start_mem hlo, by omega⟩
  split_ifs with h
  · refine start_eq_of ?_ h fun b hb hbp => ?_
    · rw [← stop_start hhi]
      exact split_mem_stretch_bd hs
    · rcases stretch_bd_trichotomy hlo hhi hb with h1 | h1 | h1 <;> omega
  · refine start_eq_of (two_mul_mem_stretch_bd (start_mem hlo)) (by omega) fun b hb hbp => ?_
    rcases stretch_bd_trichotomy hlo hhi hb with h1 | h1 | h1 <;> omega

/-- **The right end of a stretched atom**: the doubled right end `2t` of the
original atom `[s, t)` of `p / 2` when `s + t ≤ p`, its split point otherwise. -/
theorem stretch_stop (hp : 2 * A.lo ≤ p) (hp' : p < 2 * A.hi) :
    A.stretch.stop x p =
      if A.start x (p / 2) + A.stop x (p / 2) ≤ p then 2 * A.stop x (p / 2)
      else A.start x (p / 2) + A.stop x (p / 2) := by
  have hlo : A.lo ≤ p / 2 := by omega
  have hhi : p / 2 < A.hi := by omega
  have hsm : A.start x (p / 2) ≤ p / 2 := start_le_self
  have hmt : p / 2 < A.stop x (p / 2) := lt_stop hhi
  have hs : A.start x (p / 2) ∈ A.starts x := mem_starts.2 ⟨start_mem hlo, by omega⟩
  split_ifs with h
  · refine stop_eq_of (two_mul_mem_stretch_bd (stop_mem hhi).1) (by omega) fun b hb hpb => ?_
    rcases stretch_bd_trichotomy hlo hhi hb with h1 | h1 | h1 <;> omega
  · refine stop_eq_of ?_ (by omega) fun b hb hpb => ?_
    · rw [← stop_start hhi]
      exact split_mem_stretch_bd hs
    · rcases stretch_bd_trichotomy hlo hhi hb with h1 | h1 | h1 <;> omega

/-- **The stretched atom of a host tick `p`** is a half of the original atom of
`p / 2`, with the original answer and the side as its payload. -/
theorem stretch_locate (hp : 2 * A.lo ≤ p) (hp' : p < 2 * A.hi) :
    A.stretch.locate x p = halfOut p (A.locate x (p / 2)) := by
  have hlo : A.lo ≤ p / 2 := by omega
  have hhi : p / 2 < A.hi := by omega
  have hsm : A.start x (p / 2) ≤ p / 2 := start_le_self
  have hmt : p / 2 < A.stop x (p / 2) := lt_stop hhi
  have hR : halfOut p (A.locate x (p / 2)) =
      if A.start x (p / 2) + A.stop x (p / 2) ≤ p then
        (A.start x (p / 2) + A.stop x (p / 2), 2 * A.stop x (p / 2), (A.locate x (p / 2), true))
      else
        (2 * A.start x (p / 2), A.start x (p / 2) + A.stop x (p / 2),
          (A.locate x (p / 2), false)) := rfl
  change (A.stretch.start x p, A.stretch.stop x p, A.stretch.pay x (A.stretch.start x p)) = _
  rw [hR, stretch_start hp hp', stretch_stop hp hp']
  split_ifs with h
  · have h1 : A.start x (p / 2) ≤ (A.start x (p / 2) + A.stop x (p / 2)) / 2 := by omega
    have h2 : (A.start x (p / 2) + A.stop x (p / 2)) / 2 < A.stop x (p / 2) := by omega
    rw [stretch_pay, NeighborOr.locate_eq_locate' hlo hhi h1 h2, start_eq_start hlo h1 h2]
    simp only [Prod.mk.injEq, decide_eq_true_eq, true_and]
    omega
  · have h1 : A.start x (p / 2) ≤ A.start x (p / 2) := le_rfl
    have h2 : A.start x (p / 2) < A.stop x (p / 2) := by omega
    rw [stretch_pay, show 2 * A.start x (p / 2) / 2 = A.start x (p / 2) by omega,
      NeighborOr.locate_eq_locate' hlo hhi h1 h2, start_eq_start hlo h1 h2]
    simp

/-- **Each half has the original mass.** -/
theorem stretch_mass (hp : 2 * A.lo ≤ p) (hp' : p < 2 * A.hi) :
    A.stretch.mass x p = A.mass x (p / 2) := by
  have hhi : p / 2 < A.hi := by omega
  have hmt := start_lt_stop (x := x) hhi
  rw [mass, mass, stretch_start hp hp', stretch_stop hp hp']
  split_ifs <;> omega

/-! ## The locator -/

section Locator

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **Stretching keeps the locator**, with the same coefficient and the original
source map: the stretched answer at `p` is an injective recoding of the original
answer at `p / 2`, and each half is charged the original mass. -/
theorem HasLocator.stretch {read : X → I → S} {c : ℝ} (h : A.HasLocator read c) :
    A.stretch.HasLocator read c := by
  classical
  intro p hp hp'
  change 2 * A.lo ≤ p at hp
  change p < 2 * A.hi at hp'
  refine ((h (p / 2) (by omega) (by omega)).ofKer fun x y => ?_).mono fun x => ?_
  · rw [stretch_locate hp hp', stretch_locate hp hp']
    exact (halfOut_injective p).eq_iff.symm
  · rw [stretch_mass hp hp']

end Locator

/-! ## The atom correspondence -/

/-- The left half of the atom starting at `s` starts at `2s`. -/
theorem stretch_locate_left {s : ℕ} (hs : s ∈ A.starts x) :
    A.stretch.locate x (2 * s) = (2 * s, s + A.stop x s, (A.locate x s, false)) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  have hlo := lo_le_of_mem hsb
  have hlt := lt_stop (x := x) hsh
  rw [stretch_locate (by omega) (by omega), show 2 * s / 2 = s by omega]
  unfold halfOut
  simp only [locate, start_of_mem hsb]
  split_ifs with h
  · exact absurd h (by omega)
  · rfl

/-- The right half of the atom starting at `s` starts at the split point `s + stop s`. -/
theorem stretch_locate_right {s : ℕ} (hs : s ∈ A.starts x) :
    A.stretch.locate x (s + A.stop x s) =
      (s + A.stop x s, 2 * A.stop x s, (A.locate x s, true)) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  have hlo := lo_le_of_mem hsb
  have hlt := lt_stop (x := x) hsh
  have hle : A.stop x s ≤ A.hi := stop_le_hi
  have hss : A.start x s = s := start_of_mem hsb
  have h1 : A.start x s ≤ (s + A.stop x s) / 2 := by omega
  have h2 : (s + A.stop x s) / 2 < A.stop x s := by omega
  rw [stretch_locate (by omega) (by omega), NeighborOr.locate_eq_locate' hlo hsh h1 h2]
  unfold halfOut
  simp only [locate, hss]
  split_ifs with h
  · rfl
  · exact absurd le_rfl h

/-- **The stretched atoms are the halves of the original atoms.** -/
theorem mem_stretch_starts {q : ℕ} :
    q ∈ A.stretch.starts x ↔ ∃ s ∈ A.starts x, q = 2 * s ∨ q = s + A.stop x s := by
  rw [mem_starts, mem_stretch_bd, stretch_hi]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, hq⟩
    · exact ⟨u, mem_starts.2 ⟨hu, by omega⟩, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
      exact ⟨Or.inl ⟨s, hsb, rfl⟩, by omega⟩
    · obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
      have hle : A.stop x s ≤ A.hi := stop_le_hi
      have hlt := lt_stop (x := x) hsh
      exact ⟨Or.inr ⟨s, hs, rfl⟩, by omega⟩

/-- **Order of halves**: the right half of the atom starting at `s` lies before the
left half of the atom starting at `s'` exactly when `s < s'`. -/
theorem stretch_right_lt_left {s s' : ℕ} (hs : s ∈ A.starts x) (hs' : s' ∈ A.starts x) :
    s + A.stop x s < 2 * s' ↔ s < s' := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  have hlt := lt_stop (x := x) hsh
  constructor
  · intro h
    omega
  · intro h
    have := stop_le (x := x) (mem_starts.1 hs').1 h
    omega

end MonoidProduct.HiddenAtoms.Partition
