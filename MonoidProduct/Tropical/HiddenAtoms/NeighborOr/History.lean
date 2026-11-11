import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Defs
import MonoidProduct.Tropical.ProfileCompose

set_option linter.style.header false

/-!
# Hidden neighbour OR: one round of the history

The calls of one round of the recursion of `hid:neighbor-or` of
`square-root-products-and-optimization.tex`, on the hidden-atom interface, and
the exact moments of its public samples.

* `hasProfile_primary`: on the inputs for which the subhost `u` is a whole-atom
  subhost, the primary label is one locator call at the pivot tick, then, on
  each fiber of its answer, the two neighbour calls at the now public ticks
  `s - 1` and `t` (skipped at a subhost end).  Its profile `primaryCost` is the
  sum of the three locator profiles.
* `hasProfile_auxiliary`: on every fiber of the primary label, the two children
  are public, so the auxiliary label is two locator calls at public ticks; its
  profile `auxCost` is the sum of the two locator profiles.
* `sample_mean`, `sample_cost_mean`, `sample_sq_le`, `sample_le_one`: for a
  whole-atom child `[lo, lo + m)`, `0 < m ≤ N`, and the uniform seed law on
  `Seed N`, the sampled atom of mass `d` has `E √(d/m) = Φ / m^{3/2}`,
  `E √d = Φ / m`, and `√(d/m) ∈ [0, 1]`, where `Φ` is the potential of the
  child.  A tick of an atom of mass `d` is sampled with probability `d / m`
  (`sum_Ico_mass`).
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.Tropical.PublicCellSeeds

variable {X P : Type} {A : Partition X P}

/-- Validity of a subhost is decidable. -/
instance validDecidable (u : State) : DecidablePred (valid A u) := fun x =>
  inferInstanceAs (Decidable (u.1 ≤ u.2 ∧ u.1 ∈ A.bd x ∧ u.2 ∈ A.bd x))

/-! ## Costs -/

variable (A) in
/-- The profile of the primary label: the locator profile at the pivot and at
each of its two neighbours inside the subhost. -/
noncomputable def primaryCost (c : ℝ) (u : State) (r : Fin (qLen u)) (x : X) : ℝ :=
  c * Real.sqrt (A.mass x (pivot u r)) +
    (if u.1 < (A.locate x (pivot u r)).1 then
      c * Real.sqrt (A.mass x ((A.locate x (pivot u r)).1 - 1)) else 0) +
    (if (A.locate x (pivot u r)).2.1 < u.2 then
      c * Real.sqrt (A.mass x (A.locate x (pivot u r)).2.1) else 0)

variable (A) in
/-- The profile of the auxiliary label: the locator profile at the sampled tick
of each nonempty child. -/
noncomputable def auxCost (c : ℝ) (u : State) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) (x : X) : ℝ :=
  (if u.1 < (A.locate x (pivot u r)).1 then
      c * Real.sqrt (A.mass x (sampleTick t.1 u.1 ((A.locate x (pivot u r)).1 - u.1)))
    else 0) +
  (if (A.locate x (pivot u r)).2.1 < u.2 then
      c * Real.sqrt (A.mass x (sampleTick t.2 (A.locate x (pivot u r)).2.1
        (u.2 - (A.locate x (pivot u r)).2.1)))
    else 0)

/-! ## Ticks -/

/-- The pivot is a tick of the subhost. -/
theorem pivot_mem (u : State) (r : Fin (qLen u)) : u.1 ≤ pivot u r ∧ pivot u r < u.2 := by
  have hr := r.isLt
  unfold pivot qStart qLen rank at *
  omega

/-- A sampled tick of a nonempty child lies in the child. -/
theorem sampleTick_mem {N : ℕ} (σ : Seed N) {lo m : ℕ} (hm : 0 < m) :
    lo ≤ sampleTick σ lo m ∧ sampleTick σ lo m < lo + m := by
  unfold sampleTick
  split_ifs with h
  · exact ⟨Nat.le_add_right _ _, by have := (cell σ m h.1 h.2).isLt; omega⟩
  · omega

/-- A sampled tick of a child of mass `0 < m ≤ N` is a uniform cell of the child. -/
theorem sampleTick_eq {N : ℕ} (σ : Seed N) {lo m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    sampleTick σ lo m = lo + (cell σ m hm hmN : ℕ) := by
  simp only [sampleTick, hm, hmN, and_self, ↓reduceDIte]

/-! ## Atoms of a whole-atom subhost -/

section Subhost

variable {x : X} {u : State}

/-- An atom of a tick of a whole-atom subhost has mass at most the subhost mass. -/
theorem mass_le_rank (hv : valid A u x) {p : ℕ} (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    A.mass x p ≤ rank u := by
  have h1 := le_start hv.2.1 hp1
  have h2 := stop_le (p := p) hv.2.2 hp2
  unfold mass rank
  omega

/-- **Ticks against atoms**: summing a function of the atom mass over the ticks
of a whole-atom subhost counts each atom once per tick, that is, mass times. -/
theorem sum_Ico_mass (hv : valid A u x) (g : ℕ → ℝ) :
    ∑ p ∈ Ico u.1 u.2, g (A.mass x p) =
      ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * g (A.mass x s) := by
  have hlo := lo_le_of_mem hv.2.1
  have hhi := le_hi_of_mem hv.2.2
  have hmaps : ∀ p ∈ Ico u.1 u.2, A.start x p ∈ subStarts A x u := by
    intro p hp
    rw [mem_Ico] at hp
    refine mem_filter.2 ⟨mem_starts.2 ⟨start_mem (hlo.trans hp.1), ?_⟩, le_start hv.2.1 hp.1, ?_⟩
    · exact start_le_self.trans_lt (hp.2.trans_le hhi)
    · exact start_le_self.trans_lt hp.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hs0, hs1, hs2⟩ := mem_filter.1 hs
  have hsb := (mem_starts.1 hs0).1
  have hst := stop_le (p := s) hv.2.2 hs2
  have hfib : {p ∈ Ico u.1 u.2 | A.start x p = s} = Ico s (A.stop x s) := by
    ext p
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (start_eq_iff hs0).1 ⟨⟨hlo.trans h1, h2.trans_le hhi⟩, h3⟩
    · intro hp
      exact ⟨⟨hs1.trans hp.1, hp.2.trans_le hst⟩, ((start_eq_iff hs0).2 hp).2⟩
  have hmass : ∀ p ∈ Ico s (A.stop x s), A.mass x p = A.mass x s := by
    intro p hp
    have h := (start_eq_iff hs0).2 (mem_Ico.1 hp)
    rw [mass, ← stop_start h.1.2, h.2, mass_of_mem hsb]
  rw [hfib, sum_congr rfl fun p hp => by rw [hmass p hp], sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← mass_of_mem hsb]

end Subhost

/-! ## Exact sample moments -/

section Moments

variable {x : X} {N lo m : ℕ}

/-- **The sample law**: the expectation of a function of the sampled atom mass
over the uniform seed is its mass-weighted average over the atoms of the
child. -/
theorem sample_expect (hv : valid A (lo, lo + m) x) (hm : 0 < m) (hmN : m ≤ N)
    (g : ℕ → ℝ) :
    ∑ σ : Seed N, weight _ σ * g (A.mass x (sampleTick σ lo m)) =
      (∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) * g (A.mass x s)) / m := by
  simp only [sampleTick_eq _ hm hmN]
  rw [cell_mean hm hmN (fun i => g (A.mass x (lo + i))), ← sum_Ico_mass hv g,
    Fin.sum_univ_eq_sum_range (fun i => g (A.mass x (lo + i))) m, sum_Ico_eq_sum_range]
  simp

/-- **Mean of the normalized sample**: `E √(d/m) = Φ / m^{3/2}`. -/
theorem sample_mean (hv : valid A (lo, lo + m) x) (hm : 0 < m) (hmN : m ≤ N) :
    ∑ σ : Seed N, weight _ σ * Real.sqrt (A.mass x (sampleTick σ lo m) / m) =
      potential A x (lo, lo + m) / (m * Real.sqrt m) := by
  refine (sample_expect hv hm hmN fun d => Real.sqrt (d / m)).trans ?_
  simp only [potential, Real.sqrt_div' _ (Nat.cast_nonneg m), ← mul_div_assoc, ← sum_div,
    div_div, mul_comm (Real.sqrt (m : ℝ))]

/-- **Mean of the sample cost factor**: `E √d = Φ / m`. -/
theorem sample_cost_mean (hv : valid A (lo, lo + m) x) (hm : 0 < m) (hmN : m ≤ N) :
    ∑ σ : Seed N, weight _ σ * Real.sqrt (A.mass x (sampleTick σ lo m)) =
      potential A x (lo, lo + m) / m :=
  sample_expect hv hm hmN fun d => Real.sqrt d

/-- The normalized sample is nonnegative. -/
theorem sample_nonneg (σ : Seed N) :
    0 ≤ Real.sqrt (A.mass x (sampleTick σ lo m) / m) :=
  Real.sqrt_nonneg _

/-- The normalized sample is at most one: the sampled atom lies in the child. -/
theorem sample_le_one (hv : valid A (lo, lo + m) x) (hm : 0 < m) (σ : Seed N) :
    Real.sqrt (A.mass x (sampleTick σ lo m) / m) ≤ 1 := by
  obtain ⟨h1, h2⟩ := sampleTick_mem σ (lo := lo) hm
  have hle := mass_le_rank hv h1 h2
  have hmm : A.mass x (sampleTick σ lo m) ≤ m := by simpa [rank] using hle
  rw [Real.sqrt_le_one, div_le_one (by exact_mod_cast hm)]
  exact_mod_cast hmm

/-- **Second moment of the normalized sample**: `E (d/m) ≤ E √(d/m)`. -/
theorem sample_sq_le (hv : valid A (lo, lo + m) x) (hm : 0 < m) :
    ∑ σ : Seed N, weight _ σ * (Real.sqrt (A.mass x (sampleTick σ lo m) / m)) ^ 2 ≤
      ∑ σ : Seed N, weight _ σ * Real.sqrt (A.mass x (sampleTick σ lo m) / m) := by
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ σ)
  exact pow_le_of_le_one (sample_nonneg σ) (sample_le_one hv hm σ) two_ne_zero

end Moments

/-! ## Profiles of the two labels -/

section Profiles

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]
  {read : X → I → S} {c : ℝ}

/-- **An optional locator call** at a public tick: the located atom when the
public condition holds (and the tick is then a host tick), `none` otherwise. -/
theorem hasProfile_optLocate (hloc : A.HasLocator read c) {Y : Type} [Fintype Y]
    (e : Y → X) (b : Prop) [Decidable b] (q : ℕ) (hq : b → A.lo ≤ q ∧ q < A.hi) :
    HasProfile (fun y => read (e y)) (fun y => if b then some (A.locate (e y) q) else none)
      (fun y => if b then c * Real.sqrt (A.mass (e y) q) else 0) := by
  classical
  by_cases hb : b
  · simp only [hb, ↓reduceIte]
    exact ((hloc q (hq hb).1 (hq hb).2).comap e).ofKer fun _ _ => Option.some_inj.symm
  · simp only [hb, ↓reduceIte]
    exact HasProfile.const _ _ fun _ _ => rfl

/-- **The primary label** on the whole-atom inputs of `u`: the locator call at
the pivot, then on each fiber of its answer the neighbour calls at the public
ticks `s - 1` and `t`. -/
theorem hasProfile_primary (hloc : A.HasLocator read c) (u : State) (r : Fin (qLen u)) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => primary A u r x.1)
      (fun x => primaryCost A c u r x.1) := by
  classical
  rcases isEmpty_or_nonempty {x // valid A u x} with hY | ⟨⟨x₀, hx₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  have hlo : A.lo ≤ u.1 := lo_le_of_mem hx₀.2.1
  have hhi : u.2 ≤ A.hi := le_hi_of_mem hx₀.2.2
  obtain ⟨hp1, hp2⟩ := pivot_mem u r
  have hstep := (hloc (pivot u r) (hlo.trans hp1) (hp2.trans_le hhi)).comap
    (fun x : {x // valid A u x} => x.1)
  have hseq := hstep.seq (g := fun x => (primary A u r x.1).2)
    (d := fun x =>
      (if u.1 < (A.locate x.1 (pivot u r)).1 then
        c * Real.sqrt (A.mass x.1 ((A.locate x.1 (pivot u r)).1 - 1)) else 0) +
      (if (A.locate x.1 (pivot u r)).2.1 < u.2 then
        c * Real.sqrt (A.mass x.1 (A.locate x.1 (pivot u r)).2.1) else 0)) fun w => by
      rcases isEmpty_or_nonempty {x : {x // valid A u x} // A.locate x.1 (pivot u r) = w}
        with hZ | ⟨⟨z₀⟩⟩
      · exact hasProfile_of_isEmpty _ _ _
      have hw : ∀ z : {x : {x // valid A u x} // A.locate x.1 (pivot u r) = w},
          A.locate z.1.1 (pivot u r) = w := fun z => z.2
      have hs : w.1 ≤ pivot u r := by rw [← hw z₀]; exact start_le_self
      have ht : pivot u r < w.2.1 := by rw [← hw z₀]; exact lt_stop (hp2.trans_le hhi)
      simp only [primary, hw]
      exact (hasProfile_optLocate hloc _ _ _ fun _ => ⟨by omega, by omega⟩).pair
        (hasProfile_optLocate hloc _ _ _ fun _ => ⟨by omega, by omega⟩)
  exact hseq.mono fun x => (add_assoc _ _ _).symm.le

/-- **The auxiliary label** on every fiber of the primary label: the children
are public there, and the two samples are locator calls at public ticks. -/
theorem hasProfile_auxiliary (hloc : A.HasLocator read c) (u : State) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u))
    (lab : (ℕ × ℕ × P) × Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) :
    HasProfile (fun z : {x : {x // valid A u x} // primary A u r x.1 = lab} => read z.1.1)
      (fun z => auxiliary A u r t z.1.1) (fun z => auxCost A c u r t z.1.1) := by
  classical
  rcases isEmpty_or_nonempty {x : {x // valid A u x} // primary A u r x.1 = lab}
    with hZ | ⟨⟨z₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  have hlo : A.lo ≤ u.1 := lo_le_of_mem z₀.1.2.2.1
  have hhi : u.2 ≤ A.hi := le_hi_of_mem z₀.1.2.2.2
  obtain ⟨hp1, hp2⟩ := pivot_mem u r
  have hw : ∀ z : {x : {x // valid A u x} // primary A u r x.1 = lab},
      A.locate z.1.1 (pivot u r) = lab.1 := fun z => congrArg Prod.fst z.2
  have hs : lab.1.1 ≤ pivot u r := by rw [← hw z₀]; exact start_le_self
  have ht : pivot u r < lab.1.2.1 := by rw [← hw z₀]; exact lt_stop (hp2.trans_le hhi)
  simp only [auxiliary, auxCost, hw]
  refine (hasProfile_optLocate hloc _ _ _ fun h => ?_).pair
    (hasProfile_optLocate hloc _ _ _ fun h => ?_)
  · have := sampleTick_mem t.1 (lo := u.1) (m := lab.1.1 - u.1) (by omega)
    omega
  · have := sampleTick_mem t.2 (lo := lab.1.2.1) (m := u.2 - lab.1.2.1) (by omega)
    omega

end Profiles

end MonoidProduct.HiddenAtoms.NeighborOr
