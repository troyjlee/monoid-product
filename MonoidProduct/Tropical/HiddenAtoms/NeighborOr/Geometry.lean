import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Defs

set_option linter.style.header false

/-!
# Hidden neighbour OR: the geometry of one erasure

Static facts behind `hid:neighbor-or` of `square-root-products-and-optimization.tex`,
for a valid subhost `u = [a, b)` of mass `L = rank u` and the atom `[s, t)` of a tick
`p ∈ [a, b)`.

* `sum_mass_subStarts`: the atoms of the subhost have total mass `L`;
  `potential_nonneg`, `potential_le`: `0 ≤ Φ ≤ L √L`.
* `start_ge`, `stop_le'`, `valid_left`, `valid_right`, `rank_split`, `potential_split`:
  the atom of `p` lies in the subhost, and erasing it leaves the valid children `[a, s)`
  and `[t, b)`, splitting the mass and the potential (`mass_start_eq`: the erased atom
  has mass `t - s`).
* `target_of_tested`: a true tested value certifies the target.  `target_split`:
  otherwise the target is the OR of the targets of the children; the only edges lost
  are the two tested edges at the erased atom.
* `pivot_mem_geom`, `child_contract`, `child_large`, `qLen_pos`, `qLen_ge`: a pivot of the
  middle quarter lies in the subhost, each child has mass at most `3L/4`, and at least
  `L/4` when the pivot atom has mass at most `L/8`; for `L ≥ 17` there are at least
  `L/5` pivots.
* `pivot_count`, `start_pivot_mem`: the atom of every pivot is an atom of the subhost,
  and at most `d` pivots fall in an atom of mass `d`.
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition

variable {X P : Type} {A : Partition X P} {x : X} {u : State} {p : ℕ}

/-! ## Atoms inside a subhost -/

theorem mem_subStarts {b : ℕ} :
    b ∈ subStarts A x u ↔ (b ∈ A.bd x ∧ b < A.hi) ∧ u.1 ≤ b ∧ b < u.2 := by
  rw [subStarts, mem_filter, mem_starts]

theorem lo_le_of_valid (hu : valid A u x) (hp1 : u.1 ≤ p) : A.lo ≤ p :=
  (lo_le_of_mem hu.2.1).trans hp1

theorem lt_hi_of_valid (hu : valid A u x) (hp2 : p < u.2) : p < A.hi :=
  hp2.trans_le (le_hi_of_mem hu.2.2)

theorem locate_fst' : (A.locate x p).1 = A.start x p := rfl

theorem locate_snd_fst' : (A.locate x p).2.1 = A.stop x p := rfl

/-- Every tick of an atom locates the same atom. -/
theorem locate_eq_locate' {q : ℕ} (hp : A.lo ≤ p) (hp' : p < A.hi) (hq1 : A.start x p ≤ q)
    (hq2 : q < A.stop x p) : A.locate x q = A.locate x p := by
  simp only [locate, start_eq_start hp hq1 hq2, stop_eq_stop hp' hq1 hq2]

theorem locate_start' (hp : A.lo ≤ p) (hp' : p < A.hi) :
    A.locate x (A.start x p) = A.locate x p :=
  locate_eq_locate' hp hp' le_rfl (start_lt_stop hp')

/-- The atom of `p` has mass `t - s`. -/
theorem mass_start_eq (hp : A.lo ≤ p) (hp' : p < A.hi) :
    A.mass x (A.start x p) = A.stop x p - A.start x p := by
  rw [mass_of_mem (start_mem hp), stop_start hp']

theorem start_ge (hu : valid A u x) (hp1 : u.1 ≤ p) : u.1 ≤ A.start x p :=
  le_start hu.2.1 hp1

theorem stop_le' (hu : valid A u x) (hp2 : p < u.2) : A.stop x p ≤ u.2 :=
  stop_le hu.2.2 hp2

/-- The atom of a tick of the subhost is an atom of the subhost. -/
theorem start_mem_subStarts (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    A.start x p ∈ subStarts A x u :=
  mem_subStarts.2 ⟨⟨start_mem (lo_le_of_valid hu hp1),
    start_le_self.trans_lt (lt_hi_of_valid hu hp2)⟩, start_ge hu hp1, start_le_self.trans_lt hp2⟩

/-! ## Mass and potential -/

/-- **The atoms of a subhost have total mass `rank u`.** -/
theorem sum_mass_subStarts (hu : valid A u x) :
    ∑ s ∈ subStarts A x u, A.mass x s = rank u := by
  classical
  have hmaps : ((Ico u.1 u.2 : Finset ℕ) : Set ℕ).MapsTo (A.start x) (subStarts A x u) := by
    intro p hp
    rw [coe_Ico, Set.mem_Ico] at hp
    exact start_mem_subStarts hu hp.1 hp.2
  rw [rank, ← Nat.card_Ico, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨⟨hsb, -⟩, hs1, hs2⟩ := mem_subStarts.1 hs
  have hfib : {p ∈ Ico u.1 u.2 | A.start x p = s} = Ico s (A.stop x s) := by
    ext p
    rw [mem_filter, mem_Ico, mem_Ico]
    constructor
    · rintro ⟨⟨-, hp2⟩, rfl⟩
      have hhi := lt_hi_of_valid hu hp2
      exact ⟨start_le_self, by rw [stop_start hhi]; exact lt_stop hhi⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨hs1.trans h1, h2.trans_le (stop_le' hu hs2)⟩, ?_⟩
      rw [start_eq_start (lo_le_of_mem hsb) (by rw [start_of_mem hsb]; exact h1) h2,
        start_of_mem hsb]
  rw [hfib, Nat.card_Ico, mass_of_mem hsb]

theorem potential_nonneg : 0 ≤ potential A x u :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- **`Φ ≤ L √L`**: each term `d √d` is at most `d √L`. -/
theorem potential_le (hu : valid A u x) :
    potential A x u ≤ (rank u : ℝ) * Real.sqrt (rank u) := by
  have hle : ∀ s ∈ subStarts A x u, A.mass x s ≤ rank u := fun s hs => by
    rw [← sum_mass_subStarts hu]
    exact single_le_sum (fun _ _ => Nat.zero_le _) hs
  calc potential A x u ≤ ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * Real.sqrt (rank u) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast hle s hs)) (Nat.cast_nonneg _)
    _ = (rank u : ℝ) * Real.sqrt (rank u) := by
        rw [← sum_mul, ← Nat.cast_sum, sum_mass_subStarts hu]

/-! ## Erasing the atom of a tick -/

theorem valid_left (hu : valid A u x) (hp1 : u.1 ≤ p) : valid A (u.1, A.start x p) x :=
  ⟨start_ge (u := u) hu hp1, hu.2.1, start_mem (lo_le_of_valid hu hp1)⟩

theorem valid_right (hu : valid A u x) (hp2 : p < u.2) : valid A (A.stop x p, u.2) x :=
  ⟨stop_le' (u := u) hu hp2, (stop_mem (lt_hi_of_valid hu hp2)).1, hu.2.2⟩

theorem rank_split (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    rank (u.1, A.start x p) + (A.stop x p - A.start x p) + rank (A.stop x p, u.2) =
      rank u := by
  have hs1 := start_ge hu hp1
  have hsp : A.start x p ≤ p := start_le_self
  have hpt : p < A.stop x p := lt_stop (lt_hi_of_valid hu hp2)
  have ht2 := stop_le' hu hp2
  simp only [rank]
  omega

/-- The atoms of the subhost are those of the left child, the erased atom, and those of
the right child. -/
theorem subStarts_split (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    subStarts A x u = (subStarts A x (u.1, A.start x p) ∪ {A.start x p}) ∪
      subStarts A x (A.stop x p, u.2) := by
  have hs1 := start_ge hu hp1
  have hsp : A.start x p ≤ p := start_le_self
  have hhi := lt_hi_of_valid hu hp2
  have hpt : p < A.stop x p := lt_stop hhi
  have hsb := start_mem (x := x) (lo_le_of_valid hu hp1)
  ext b
  simp only [mem_union, mem_subStarts, mem_singleton]
  constructor
  · rintro ⟨hb, hb1, hb2⟩
    rcases lt_trichotomy b (A.start x p) with h | rfl | h
    · exact Or.inl (Or.inl ⟨hb, hb1, h⟩)
    · exact Or.inl (Or.inr rfl)
    · refine Or.inr ⟨hb, ?_, hb2⟩
      by_contra h'
      exact not_mem_of_lt_of_lt hb.1 h (not_le.1 h')
  · rintro ((⟨hb, hb1, hb2⟩ | rfl) | ⟨hb, hb1, hb2⟩)
    · exact ⟨hb, hb1, by omega⟩
    · exact ⟨⟨hsb, by omega⟩, hs1, by omega⟩
    · exact ⟨hb, by omega, hb2⟩

theorem sum_subStarts_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hu : valid A u x)
    (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    ∑ b ∈ subStarts A x u, f b = ∑ b ∈ subStarts A x (u.1, A.start x p), f b +
      f (A.start x p) + ∑ b ∈ subStarts A x (A.stop x p, u.2), f b := by
  have hsp : A.start x p ≤ p := start_le_self
  have hpt : p < A.stop x p := lt_stop (lt_hi_of_valid hu hp2)
  have hd1 : Disjoint (subStarts A x (u.1, A.start x p)) {A.start x p} :=
    disjoint_singleton_right.2 fun h => lt_irrefl _ (mem_subStarts.1 h).2.2
  have hd2 : Disjoint (subStarts A x (u.1, A.start x p) ∪ {A.start x p})
      (subStarts A x (A.stop x p, u.2)) := by
    refine disjoint_left.2 fun b hb hb' => ?_
    have h2 := (mem_subStarts.1 hb').2.1
    rcases mem_union.1 hb with hb | hb
    · have h1 := (mem_subStarts.1 hb).2.2
      dsimp only at h1 h2
      omega
    · rw [mem_singleton] at hb
      dsimp only at h2
      omega
  rw [subStarts_split hu hp1 hp2, sum_union hd2, sum_union hd1, sum_singleton]

/-- **The potential splits** at the erased atom. -/
theorem potential_split (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    potential A x u = potential A x (u.1, A.start x p) +
      (A.mass x (A.start x p) : ℝ) * Real.sqrt (A.mass x (A.start x p)) +
      potential A x (A.stop x p, u.2) :=
  sum_subStarts_split (fun s => (A.mass x s : ℝ) * Real.sqrt (A.mass x s)) hu hp1 hp2

/-! ## Targets -/

section Target

variable {v : ℕ × ℕ × P → Bool} {e : ℕ × ℕ × P → ℕ × ℕ × P → Bool}

/-- A hit only needs the next atom below the right end. -/
theorem hit_mono {w : State} {b : ℕ} (h : u.2 ≤ w.2) (hh : Hit A v e u x b) :
    Hit A v e w x b :=
  Or.imp_right (fun h' => ⟨h'.1.trans_le h, h'.2⟩) hh

/-- A true value at the atom of `p` or at one of its two edges inside the subhost is a hit
of the subhost. -/
theorem target_of_hits (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2)
    (h : v (A.locate x p) = true ∨
      (u.1 < A.start x p ∧ e (A.locate x (A.start x p - 1)) (A.locate x p) = true) ∨
      (A.stop x p < u.2 ∧ e (A.locate x p) (A.locate x (A.stop x p)) = true)) :
    target A v e u x = true := by
  have hlo := lo_le_of_valid hu hp1
  have hhi := lt_hi_of_valid hu hp2
  have hsp : A.start x p ≤ p := start_le_self
  have hsb := start_mem (x := x) hlo
  have hloc := locate_start' (x := x) hlo hhi
  have hnext : A.nextB x (A.start x p) = A.stop x p := stop_start hhi
  have hsm := start_mem_subStarts hu hp1 hp2
  simp only [target, decide_eq_true_eq]
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, hsm, Or.inl (by rw [hloc]; exact h)⟩
  · have hlo' : A.lo ≤ A.start x p - 1 := by have := lo_le_of_mem hu.2.1; omega
    have hhi' : A.start x p - 1 < A.hi := by omega
    have hstop : A.stop x (A.start x p - 1) = A.start x p :=
      stop_eq_of hsb (by omega) fun _ _ _ => by omega
    have hnb : A.nextB x (A.start x (A.start x p - 1)) = A.start x p := by
      rw [nextB, stop_start hhi', hstop]
    have hlb : A.locate x (A.start x (A.start x p - 1)) = A.locate x (A.start x p - 1) :=
      locate_start' hlo' hhi'
    refine ⟨_, start_mem_subStarts hu (p := A.start x p - 1) (by omega) (by omega),
      Or.inr ⟨by rw [hnb]; omega, ?_⟩⟩
    rw [hnb, hlb, hloc]
    exact h2
  · exact ⟨_, hsm, Or.inr ⟨by rw [hnext]; exact h1, by rw [hnext, hloc]; exact h2⟩⟩

/-- With false values at the atom of `p` and at its two edges inside the subhost, the
target is the OR of the targets of the two children. -/
theorem target_split_of (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2)
    (hv : v (A.locate x p) = false)
    (hl : u.1 < A.start x p → e (A.locate x (A.start x p - 1)) (A.locate x p) = false)
    (hr : A.stop x p < u.2 → e (A.locate x p) (A.locate x (A.stop x p)) = false) :
    target A v e u x =
      (target A v e (u.1, A.start x p) x || target A v e (A.stop x p, u.2) x) := by
  have hlo := lo_le_of_valid hu hp1
  have hhi := lt_hi_of_valid hu hp2
  have hs1 := start_ge hu hp1
  have hsp : A.start x p ≤ p := start_le_self
  have hpt : p < A.stop x p := lt_stop hhi
  have ht2 := stop_le' hu hp2
  have hsb := start_mem (x := x) hlo
  have hloc := locate_start' (x := x) hlo hhi
  have hnext : A.nextB x (A.start x p) = A.stop x p := stop_start hhi
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  simp only [target, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, hhit⟩
    obtain ⟨⟨hbb, hbh⟩, hb1, hb2⟩ := mem_subStarts.1 hb
    rcases lt_trichotomy b (A.start x p) with h | rfl | h
    · refine Or.inl ⟨b, mem_subStarts.2 ⟨⟨hbb, hbh⟩, hb1, h⟩, ?_⟩
      rcases hhit with hhit | ⟨-, he⟩
      · exact Or.inl hhit
      · rcases (nextB_le hsb h).lt_or_eq with hlt | heq
        · exact Or.inr ⟨hlt, he⟩
        · exfalso
          have heq' : A.stop x b = A.start x p := heq
          have h1 : A.locate x (A.start x p - 1) = A.locate x b :=
            locate_eq_locate' (lo_le_of_mem hbb) hbh (by rw [start_of_mem hbb]; omega)
              (by omega)
          rw [heq, hloc, ← h1, hl (by omega)] at he
          exact Bool.false_ne_true he
    · exfalso
      rcases hhit with hhit | ⟨hn, he⟩
      · rw [hloc, hv] at hhit
        exact Bool.false_ne_true hhit
      · rw [hnext] at hn he
        rw [hloc, hr hn] at he
        exact Bool.false_ne_true he
    · have htb : A.stop x p ≤ b := by
        by_contra h'
        exact not_mem_of_lt_of_lt hbb h (not_le.1 h')
      exact Or.inr ⟨b, mem_subStarts.2 ⟨⟨hbb, hbh⟩, htb, hb2⟩, hhit⟩
  · rintro (⟨b, hb, hhit⟩ | ⟨b, hb, hhit⟩)
    · obtain ⟨hb0, hb1, hb2⟩ := mem_subStarts.1 hb
      dsimp only at hb1 hb2
      exact ⟨b, mem_subStarts.2 ⟨hb0, hb1, by omega⟩, hit_mono (by dsimp only; omega) hhit⟩
    · obtain ⟨hb0, hb1, hb2⟩ := mem_subStarts.1 hb
      dsimp only at hb1 hb2
      exact ⟨b, mem_subStarts.2 ⟨hb0, by omega, hb2⟩, hhit⟩

end Target

/-! ## Pivots -/

theorem pivot_eq (u : State) (r : Fin (qLen u)) :
    pivot u r = u.1 + 3 * (u.2 - u.1) / 8 + r := rfl

theorem qLen_eq (u : State) : qLen u = (u.2 - u.1) / 4 := rfl

/-- **A pivot lies in the subhost.** -/
theorem pivot_mem_geom (u : State) (r : Fin (qLen u)) : u.1 ≤ pivot u r ∧ pivot u r < u.2 := by
  have hr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  rw [pivot_eq]
  omega

theorem start_pivot_mem (hu : valid A u x) (r : Fin (qLen u)) :
    A.start x (pivot u r) ∈ subStarts A x u :=
  start_mem_subStarts hu (pivot_mem_geom u r).1 (pivot_mem_geom u r).2

section Tested

variable {v : ℕ × ℕ × P → Bool} {e : ℕ × ℕ × P → ℕ × ℕ × P → Bool}

/-- **A true tested value certifies the target.** -/
theorem target_of_tested (hu : valid A u x) {r : Fin (qLen u)}
    (h : tested v e (primary A u r x) = true) : target A v e u x = true := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  refine target_of_hits hu hp1 hp2 ?_
  simp only [tested, primary, locate_fst', locate_snd_fst', Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · by_cases h1 : u.1 < A.start x (pivot u r)
    · simp only [h1, ↓reduceIte] at h
      exact Or.inr (Or.inl ⟨h1, h⟩)
    · simp only [h1, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
  · by_cases h2 : A.stop x (pivot u r) < u.2
    · simp only [h2, ↓reduceIte] at h
      exact Or.inr (Or.inr ⟨h2, h⟩)
    · simp only [h2, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true

/-- **Splitting the target**: when every tested value is false, the target of the subhost
is the OR of the targets of the two children of the erasure of the pivot atom. -/
theorem target_split (hu : valid A u x) {r : Fin (qLen u)} (hp : p = pivot u r)
    (h : tested v e (primary A u r x) = false) :
    target A v e u x =
      (target A v e (u.1, A.start x p) x || target A v e (A.stop x p, u.2) x) := by
  subst hp
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  simp only [tested, primary, locate_fst', locate_snd_fst', Bool.or_eq_false_iff] at h
  obtain ⟨⟨hv, hl⟩, hr⟩ := h
  refine target_split_of hu hp1 hp2 hv (fun h1 => ?_) (fun h2 => ?_)
  · simpa only [h1, ↓reduceIte] using hl
  · simpa only [h2, ↓reduceIte] using hr

end Tested

theorem qLen_pos (h : 17 ≤ rank u) : 0 < qLen u := by
  rw [rank] at h
  rw [qLen_eq]
  omega

theorem qLen_ge (h : 17 ≤ rank u) : rank u ≤ 5 * qLen u := by
  rw [rank] at h ⊢
  rw [qLen_eq]
  omega

/-- **Both children of a pivot erasure have mass at most `3L/4`.** -/
theorem child_contract (hu : valid A u x) (r : Fin (qLen u)) :
    4 * rank (u.1, A.start x (pivot u r)) ≤ 3 * rank u ∧
      4 * rank (A.stop x (pivot u r), u.2) ≤ 3 * rank u := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hs1 := start_ge hu hp1
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop (lt_hi_of_valid hu hp2)
  have ht2 := stop_le' hu hp2
  have hr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  have hpe := pivot_eq u r
  simp only [rank]
  omega

/-- **A light pivot atom leaves two children of mass at least `L/4`.** -/
theorem child_large (hu : valid A u x) (r : Fin (qLen u)) :
    8 * (A.stop x (pivot u r) - A.start x (pivot u r)) ≤ rank u →
      rank u ≤ 4 * rank (u.1, A.start x (pivot u r)) ∧
        rank u ≤ 4 * rank (A.stop x (pivot u r), u.2) := by
  obtain ⟨hp1, hp2⟩ := pivot_mem_geom u r
  have hs1 := start_ge hu hp1
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop (lt_hi_of_valid hu hp2)
  have ht2 := stop_le' hu hp2
  have hr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  have hpe := pivot_eq u r
  simp only [rank]
  omega

/-- **At most `d` pivots fall in an atom of mass `d`**: they are distinct ticks of it. -/
theorem pivot_count (hu : valid A u x) {s₀ : ℕ} (hs₀ : s₀ ∈ subStarts A x u) :
    ((univ : Finset (Fin (qLen u))).filter fun r => A.start x (pivot u r) = s₀).card ≤
      A.mass x s₀ := by
  have hsb := (mem_subStarts.1 hs₀).1.1
  rw [mass_of_mem hsb, ← Nat.card_Ico]
  refine card_le_card_of_injOn (fun r => pivot u r) (fun r hr => ?_) (fun r₁ _ r₂ _ h => ?_)
  · have hr' : A.start x (pivot u r) = s₀ := (mem_filter.1 (mem_coe.1 hr)).2
    have hhi := lt_hi_of_valid hu (pivot_mem_geom u r).2
    rw [coe_Ico, Set.mem_Ico, ← hr', stop_start hhi]
    exact ⟨start_le_self, lt_stop hhi⟩
  · simp only [pivot_eq, add_right_inj] at h
    exact Fin.ext h

end MonoidProduct.HiddenAtoms.NeighborOr
