import MonoidProduct.Tropical.HiddenAtoms.UnitAtoms
import MonoidProduct.Tropical.ProfileCompose
import MonoidProduct.Tropical.Block.DiagonalRoot

set_option linter.style.header false

/-!
# Regression checks for the source interface and its composition rules

A concrete host `[0, 10)` with atoms `[0, 1)`, `[1, 9)`, `[9, 10)`; the middle
atom is much larger than its neighbours.

* `ex_locate_cut`, `ex_locate_inside`: an exact cut coordinate belongs to the
  atom on its right; every tick of an atom reports the same atom.
* `ex_sum_mass`: the masses add up to the host mass.
* `ex_huge_excluded`: the large atom's center lies in the window, but its mass
  exceeds the cap, so the scan reports nothing (its payload is never part of
  the answer); `ex_small_found`: a small atom is reported.
* `ex_clip`: a window sticking out of the host is clipped with unchanged
  scale and cap.
* `ex_radius_zero`: at scale `0` no atom is eligible.
* `ex_rightClosed`: the manuscript's point `9 ∈ (1, 9]` is the tick `8`.
* `ex_pad`, `ex_refine`: a known padding atom and a doubled lattice.
* `pairPartition`, `pair_hasLocator`: payloads reading two neighbouring
  records, so that the supports of neighbouring atoms overlap, still satisfy
  the locator contract on the original oracle.
* `two_reads`, `substitute_example`: joint outputs and shared-query
  substitution on two physical reads.
* `diagonalRootFamily_unit`: the trivial monoid has a diagonal family with
  coefficient `0`; `diagonal_window_empty`: an empty window costs nothing.
-/

namespace MonoidProduct.HiddenAtoms.InterfaceChecks

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Finset Partition

/-- Atoms `[0, 1)`, `[1, 9)`, `[9, 10)`, each with its left end as payload. -/
def ex : Partition Unit ℕ where
  lo := 0
  hi := 10
  lo_le_hi := by norm_num
  bd _ := {0, 1, 9, 10}
  lo_mem _ := by simp
  hi_mem _ := by simp
  bd_subset _ t ht := by
    simp only [mem_insert, mem_singleton] at ht
    simp only [mem_Icc]
    omega
  pay _ s := s

lemma ex_atom (p s t : ℕ) (hs : s ∈ ({0, 1, 9, 10} : Finset ℕ))
    (ht : t ∈ ({0, 1, 9, 10} : Finset ℕ)) (hsp : s ≤ p) (hpt : p < t)
    (hno : ∀ b ∈ ({0, 1, 9, 10} : Finset ℕ), ¬ (s < b ∧ b < t)) :
    ex.locate () p = (s, t, s) := by
  obtain ⟨h1, h2⟩ := start_stop_eq_of (A := ex) (x := ()) hs ht hsp hpt hno
  simp only [locate, h1, h2]
  rfl

/-- **An exact cut coordinate** belongs to the atom on its right. -/
theorem ex_locate_cut : ex.locate () 1 = (1, 9, 1) :=
  ex_atom 1 1 9 (by simp) (by simp) le_rfl (by norm_num) (by decide)

/-- Every tick of the large atom reports it. -/
theorem ex_locate_inside : ex.locate () 8 = (1, 9, 1) :=
  ex_atom 8 1 9 (by simp) (by simp) (by norm_num) (by norm_num) (by decide)

lemma ex_stop0 : ex.stop () 0 = 1 := by
  have := ex_atom 0 0 1 (by simp) (by simp) le_rfl (by norm_num) (by decide)
  simp only [locate, Prod.mk.injEq] at this
  exact this.2.1

lemma ex_stop1 : ex.stop () 1 = 9 := by
  have := ex_locate_cut
  simp only [locate, Prod.mk.injEq] at this
  exact this.2.1

lemma ex_stop9 : ex.stop () 9 = 10 := by
  have := ex_atom 9 9 10 (by simp) (by simp) le_rfl (by norm_num) (by decide)
  simp only [locate, Prod.mk.injEq] at this
  exact this.2.1

lemma ex_starts : ex.starts () = {0, 1, 9} := by decide

/-- **The masses add up to the host mass.** -/
theorem ex_sum_mass : ∑ s ∈ ex.starts (), ex.mass () s = 10 := ex.sum_mass ()

lemma ex_mem_candidates {R a b : ℝ} {s : ℕ} :
    s ∈ ex.candidates () R a b ↔ (s = 0 ∧ a ≤ 1 / 2 ∧ 1 / 2 < b ∧ 1 ≤ 2 * R) ∨
      (s = 1 ∧ a ≤ 5 ∧ 5 < b ∧ 8 ≤ 2 * R) ∨ (s = 9 ∧ a ≤ 19 / 2 ∧ 19 / 2 < b ∧ 1 ≤ 2 * R) := by
  rw [mem_candidates, ex_starts]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h1, h2, h3⟩
    · left
      simp only [center, ex_stop0, mass_of_mem (show 0 ∈ ex.bd () by decide)] at h1 h2 h3
      norm_num at h1 h2 h3 ⊢
      exact ⟨h1, h2, h3⟩
    · right; left
      simp only [center, ex_stop1, mass_of_mem (show 1 ∈ ex.bd () by decide)] at h1 h2 h3
      norm_num at h1 h2 h3 ⊢
      exact ⟨h1, h2, h3⟩
    · right; right
      simp only [center, ex_stop9, mass_of_mem (show 9 ∈ ex.bd () by decide)] at h1 h2 h3
      norm_num at h1 h2 h3 ⊢
      exact ⟨h1, h2, h3⟩
  · rintro (⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩)
    · refine ⟨by simp, ?_⟩
      simp only [Eligible, center, ex_stop0, mass_of_mem (show 0 ∈ ex.bd () by decide)]
      norm_num
      exact ⟨h1, h2, h3⟩
    · refine ⟨by simp, ?_⟩
      simp only [Eligible, center, ex_stop1, mass_of_mem (show 1 ∈ ex.bd () by decide)]
      norm_num
      exact ⟨h1, h2, h3⟩
    · refine ⟨by simp, ?_⟩
      simp only [Eligible, center, ex_stop9, mass_of_mem (show 9 ∈ ex.bd () by decide)]
      norm_num
      exact ⟨h1, h2, h3⟩

/-- **A huge excluded atom**: the center `5` of `[1, 9)` lies in the window
`[9/2, 11/2)`, but its mass `8` exceeds the cap `2`, so nothing is reported. -/
theorem ex_huge_excluded : ex.firstIn () 1 (9 / 2) (11 / 2) = none := by
  rw [firstIn_eq_none_iff, eq_empty_iff_forall_notMem]
  intro s hs
  rcases ex_mem_candidates.1 hs with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩ <;> norm_num at h

/-- A small atom whose center is in the window is reported, with its payload. -/
theorem ex_small_found : ex.firstIn () 1 9 10 = some (9, 10, 9) := by
  have h9 : 9 ∈ ex.candidates () 1 9 10 := ex_mem_candidates.2 (Or.inr (Or.inr ⟨rfl, by norm_num⟩))
  rw [firstIn_eq_of h9 fun s hs => ?_]
  · exact congrArg some (ex_atom 9 9 10 (by simp) (by simp) le_rfl (by norm_num) (by decide))
  · rcases ex_mem_candidates.1 hs with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -⟩
    · norm_num at h
    · norm_num at h
    · exact le_rfl

/-- **Clipping**: the window `[9, 12)` sticks out of the host `[0, 10)`; its scan
is the scan of `[9, 10)`, with the same scale `1` and cap `2`. -/
theorem ex_clip : ex.firstIn () 1 9 12 = ex.firstIn () 1 9 10 := by
  have h := ex.firstIn_clip (x := ()) 1 9 12
  have h1 : max (9 : ℝ) (ex.lo : ℕ) = 9 := by norm_num [ex]
  have h2 : min (12 : ℝ) (ex.hi : ℕ) = 10 := by norm_num [ex]
  rw [h1, h2] at h
  exact h.symm

/-- **Scale zero**: no atom has mass at most `0`. -/
theorem ex_radius_zero : ex.firstIn () 0 0 10 = none := by
  rw [firstIn_eq_none_iff, eq_empty_iff_forall_notMem]
  intro s hs
  rcases ex_mem_candidates.1 hs with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> norm_num at h

/-- **The right-closed convention**: the manuscript's point `9 ∈ (1, 9]` lies in
the atom `(1, 9]`, which is the half-open atom `[1, 9)` of the tick `8`. -/
theorem ex_rightClosed : ex.start () (⌈(9 : ℝ)⌉₊ - 1) = 1 ∧ ex.stop () (⌈(9 : ℝ)⌉₊ - 1) = 9 :=
  rightClosed_mem_atom (A := ex) (x := ()) (show 1 ∈ ex.bd () by decide)
    (show 9 ∈ ex.bd () by decide) (by norm_num) (by norm_num) (by decide)

/-- **Identity padding**: the appended atom `[10, 12)` is known. -/
theorem ex_pad : (ex.padRight 2 0).locate () 10 = (10, 12, 0) :=
  padRight_locate_pad (A := ex) le_rfl (by norm_num [ex])

/-- **A doubled lattice**: the refined tick `3` is the original tick `1`, in the
atom `[1, 9)`, now `[2, 18)`. -/
theorem ex_refine : (ex.refine 2).locate () 3 = (2, 18, 1) := by
  rw [refine_locate (by norm_num) (by norm_num [ex]) (by norm_num [ex])]
  rw [show (3 : ℕ) / 2 = 1 by norm_num, ex_locate_cut]
  rfl

/-! ## Overlapping physical supports -/

variable {S : Type} [DecidableEq S] {n : ℕ} {X : Type} [Fintype X]

/-- Unit atoms whose payload is the record and the next record (the last atom
repeats its own record), so neighbouring atoms read overlapping positions. -/
def pairPartition (read : X → Fin n → S) : Partition X (Option (S × S)) where
  lo := 0
  hi := n
  lo_le_hi := Nat.zero_le n
  bd _ := range (n + 1)
  lo_mem _ := mem_range.2 (Nat.succ_pos n)
  hi_mem _ := mem_range.2 (Nat.lt_succ_self n)
  bd_subset _ t ht := mem_Icc.2 ⟨Nat.zero_le t, Nat.lt_succ_iff.1 (mem_range.1 ht)⟩
  pay x s := if h : s + 1 < n then some (read x ⟨s, by omega⟩, read x ⟨s + 1, h⟩)
    else if h' : s < n then some (read x ⟨s, h'⟩, read x ⟨s, h'⟩) else none

/-- **Overlapping supports are allowed**: the pair payloads satisfy the locator
contract with coefficient `4`. -/
theorem pair_hasLocator (read : X → Fin n → S) : (pairPartition read).HasLocator read 4 := by
  classical
  intro p _ hp
  change p < n at hp
  have hst (x : X) :
      (pairPartition read).start x p = p ∧ (pairPartition read).stop x p = p + 1 :=
    start_stop_eq_of (by simp [pairPartition]; omega) (by simp [pairPartition]; omega)
      le_rfl (Nat.lt_succ_self p) fun b _ h => by omega
  have hm (x : X) : (pairPartition read).mass x p = 1 := by
    rw [mass, (hst x).1, (hst x).2]
    omega
  let q₂ : Fin n := ⟨if p + 1 < n then p + 1 else p, by split_ifs <;> omega⟩
  have hreads := (hasProfile_read read ⟨p, hp⟩).pair (hasProfile_read read q₂)
  refine (hreads.output (fun x => (pairPartition read).locate x p) fun x y hxy => ?_).mono
    fun x => ?_
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    simp only [locate, (hst x).1, (hst x).2, (hst y).1, (hst y).2]
    by_cases h : p + 1 < n
    · have h2' : read x ⟨p + 1, h⟩ = read y ⟨p + 1, h⟩ := by simpa [q₂, h] using h2
      simp [pairPartition, h, h1, h2']
    · simp [pairPartition, h, hp, h1]
  · rw [hm x]
    norm_num

/-! ## Composition -/

/-- **Joint outputs**: two physical reads together have load two. -/
theorem two_reads :
    HasProfile (id : (Fin 2 → Bool) → Fin 2 → Bool) (fun x => (x 0, x 1)) (fun _ => 1 + 1) :=
  (hasProfile_read id 0).pair (hasProfile_read id 1)

/-- **Shared-query substitution**: an outer read of one derived record, whose
inner computation reads two physical records, costs `1 · 2`. -/
theorem substitute_example :
    HasProfile (id : (Fin 2 → Bool) → Fin 2 → Bool) (fun x => (x 0, x 1)) (fun _ => 1 * 2) := by
  have hF := hasProfile_read (id : (Fin 1 → Bool × Bool) → Fin 1 → Bool × Bool) 0
  have hR : ∀ _ : Fin 1, HasProfile (id : (Fin 2 → Bool) → Fin 2 → Bool)
      (fun x => (x 0, x 1)) (fun _ => (2 : ℝ)) := fun _ => two_reads.mono fun _ => by norm_num
  exact hF.substitute (fun (x : Fin 2 → Bool) _ => (x 0, x 1))
    (g := fun _ (x : Fin 2 → Bool) => (x 0, x 1)) (fun _ _ => rfl) hR fun _ => by norm_num

/-! ## The diagonal family -/

/-- The trivial monoid has a diagonal family with coefficient `0`: its products
are constant. -/
theorem diagonalRootFamily_unit : BlockTriangular.DiagonalRootFamily Unit 0 := by
  intro S _ _ δ n
  rw [zero_mul]
  exact hasDual_const fun _ _ => rfl

/-- An empty window costs nothing. -/
theorem diagonal_window_empty {M : Type} [Monoid M] [DecidableEq M] {A : ℝ}
    (h : BlockTriangular.DiagonalRootFamily M A) [Finite S] (δ : S → M) (read : X → Fin n → S)
    {a : ℕ} (ha : a ≤ n) :
    HasProfile read (fun x => rangeProd (fun i => δ (read x i)) a a) (fun _ => 0) := by
  simpa using h.window δ read le_rfl ha

end MonoidProduct.HiddenAtoms.InterfaceChecks
