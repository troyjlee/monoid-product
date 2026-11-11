import MonoidProduct.Tropical.NeighborBlockGeometry
set_option linter.style.header false

/-!
# Actual cells in an original logical host

Integral cuts are supplied for the unchanged original hull family. Uniform
sampling is on its actual cells, and fibers are the original whole blocks.
-/
namespace MonoidProduct.Tropical.NeighborBlockGeometry
open PhysicalBlocks NeighborPotential
open scoped BigOperators

variable {n : ℕ} (F : HullFamily n)

/-- Every point of an induced logical host lies in a unique original block in
that host, including when the point equals a right delimiter. -/
theorem containing_unique {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    {x : ℝ} (hx : F.logicalCut a < x ∧ x ≤ F.logicalCut b) :
    ∃! i : Fin (n + 1), a ≤ i.val ∧ i.val < b ∧ x ∈ F.logicalBlock i.val := by
  have hx0 : 0 < x := by
    have := F.logicalCut_mono (Nat.zero_le a) (by omega : a ≤ n + 1)
    simpa using this.trans_lt hx.1
  have hxN : x ≤ F.N := by
    have := F.logicalCut_mono hb (le_refl (n + 1))
    simpa using hx.2.trans this
  obtain ⟨i, hi, hxi⟩ := F.logicalBlocks_cover.mpr ⟨hx0, hxN⟩
  have hai : a ≤ i := by
    by_contra h
    have := F.logicalCut_mono (show i + 1 ≤ a by omega) (by omega : a ≤ n + 1)
    exact (not_lt_of_ge (hxi.2.trans this)) hx.1
  have hib : i < b := by
    by_contra h
    have := F.logicalCut_mono (show b ≤ i by omega) (by omega : i ≤ n + 1)
    exact (not_lt_of_ge (hx.2.trans this)) hxi.1
  refine ⟨⟨i, by omega⟩, ⟨hai, hib, hxi⟩, ?_⟩
  rintro j ⟨_, _, hj⟩
  apply Fin.ext
  by_contra h
  change j.val ≠ i at h
  rcases lt_or_gt_of_ne h with hji | hij
  · have := F.logicalCut_mono (show j.val + 1 ≤ i by omega) (by omega : i ≤ n + 1)
    exact (not_lt_of_ge (hj.2.trans this)) hxi.1
  · have := F.logicalCut_mono (show i + 1 ≤ j.val by omega) (by omega : j.val ≤ n + 1)
    exact (not_lt_of_ge (hxi.2.trans this)) hj.1

/-- Natural endpoints for the fixed original logical cuts. This is a lattice
hypothesis, not an assumption about sampling probabilities or potential. -/
structure IntegralCuts where
  cut : ℕ → ℕ
  agrees : ∀ i, i ≤ n + 1 → (cut i : ℝ) = F.logicalCut i

namespace IntegralCuts
variable {F} (C : IntegralCuts F)

/-- Natural cuts inherit the original order. -/
theorem mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) : C.cut a ≤ C.cut b := by
  have h := F.logicalCut_mono hab hb
  rw [← C.agrees a (by omega), ← C.agrees b hb] at h
  exact_mod_cast h

/-- The local lattice size equals the real length of the fixed original host. -/
theorem length_eq {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) :
    ((C.cut b - C.cut a : ℕ) : ℝ) = length F a b := by
  rw [Nat.cast_sub (C.mono hab hb), C.agrees b hb, C.agrees a (by omega)]
  rfl

/-- Every genuine local cell has one original containing block. -/
theorem cell_exists {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) :
    ∃! i : Fin (n + 1), a ≤ i.val ∧ i.val < b ∧
      ((C.cut a + p.val + 1 : ℕ) : ℝ) ∈ F.logicalBlock i.val := by
  apply containing_unique F hab hb
  rw [← C.agrees a (by omega), ← C.agrees b hb]
  constructor <;> exact_mod_cast (by have := p.isLt; omega)

/-- The containing-block map of actual cells in a fixed original host. -/
noncomputable def block {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) : Fin (n + 1) :=
  (C.cell_exists hab hb p).exists.choose

/-- Containment uses literal original cuts and does not alter the partition. -/
theorem block_spec {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) :
    a ≤ (C.block hab hb p).val ∧ (C.block hab hb p).val < b ∧
      ((C.cut a + p.val + 1 : ℕ) : ℝ) ∈ F.logicalBlock (C.block hab hb p).val :=
  (C.cell_exists hab hb p).exists.choose_spec

/-- Equality to a particular original block is exactly interval membership. -/
theorem block_eq_iff {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (i : Fin (n + 1)) :
    C.block hab hb p = i ↔ a ≤ i.val ∧ i.val < b ∧
      C.cut i.val ≤ C.cut a + p.val ∧ C.cut a + p.val < C.cut (i.val + 1) := by
  have hi : i.val ≤ n + 1 := by omega
  have hi' : i.val + 1 ≤ n + 1 := by omega
  have hmem : ((C.cut a + p.val + 1 : ℕ) : ℝ) ∈ F.logicalBlock i.val ↔
      C.cut i.val ≤ C.cut a + p.val ∧ C.cut a + p.val < C.cut (i.val + 1) := by
    change F.logicalCut i.val < _ ∧ _ ≤ F.logicalCut (i.val + 1) ↔ _
    rw [← C.agrees i.val hi, ← C.agrees (i.val + 1) hi']
    norm_cast
    omega
  constructor
  · intro h
    have hs := C.block_spec hab hb p
    rw [h] at hs
    exact ⟨hs.1, hs.2.1, hmem.mp hs.2.2⟩
  · rintro ⟨ha, hb', hm⟩
    exact ((C.cell_exists hab hb p).unique (C.block_spec hab hb p)
      ⟨ha, hb', hmem.mpr hm⟩)

/-- A genuine block fiber has exactly its original logical length, proved by
translation of its lattice cells, not assumed as a sampling law. -/
theorem cellMass_eq {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (i : Fin (n + 1)) (hai : a ≤ i.val) (hib : i.val < b) :
    NeighborSampling.cellMass (C.block hab hb) i = F.mass i.val := by
  classical
  have h₀ := C.mono hai (show i.val ≤ n + 1 by omega)
  have h₁ := C.mono (show i.val ≤ i.val + 1 by omega)
    (show i.val + 1 ≤ n + 1 by omega)
  have h₂ := C.mono (show i.val + 1 ≤ b by omega) hb
  have hc : (Finset.univ.filter fun p => C.block hab hb p = i).card =
      Fintype.card (Fin (C.cut (i.val + 1) - C.cut i.val)) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun p hp =>
      (⟨C.cut a + p.val - C.cut i.val, by
        have hm := (C.block_eq_iff hab hb p i).mp (Finset.mem_filter.mp hp).2
        omega⟩ : Fin (C.cut (i.val + 1) - C.cut i.val)))
    · intro p hp; exact Finset.mem_univ _
    · intro p hp q hq heq
      have hp' := (C.block_eq_iff hab hb p i).mp (Finset.mem_filter.mp hp).2
      have hq' := (C.block_eq_iff hab hb q i).mp (Finset.mem_filter.mp hq).2
      have heq' := congrArg Fin.val heq
      apply Fin.ext
      dsimp at heq'
      omega
    · intro q _
      let p : Fin (C.cut b - C.cut a) :=
        ⟨C.cut i.val + q.val - C.cut a, by have := q.isLt; omega⟩
      have hp : p ∈ Finset.univ.filter (fun p => C.block hab hb p = i) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, (C.block_eq_iff hab hb p i).mpr ?_⟩
        dsimp [p]
        have := q.isLt
        exact ⟨hai, hib, by omega, by omega⟩
      refine ⟨p, hp, ?_⟩
      apply Fin.ext
      dsimp [p]
      omega
  rw [Fintype.card_fin] at hc
  unfold NeighborSampling.cellMass
  rw [hc, Nat.cast_sub h₁, C.agrees (i.val + 1) (by omega), C.agrees i.val (by omega)]
  rfl

/-- Blocks outside the fixed induced host have no assigned cells. -/
theorem cellMass_outside {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (i : Fin (n + 1)) (hi : ¬ (a ≤ i.val ∧ i.val < b)) :
    NeighborSampling.cellMass (C.block hab hb) i = 0 := by
  classical
  unfold NeighborSampling.cellMass
  have h : (Finset.univ.filter fun p => C.block hab hb p = i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hs := (C.block_eq_iff hab hb p i).mp (Finset.mem_filter.mp hp).2
    exact hi ⟨hs.1, hs.2.1⟩
  rw [h]
  simp

/-- The sampled fiber potential is exactly the potential of the original
induced host, including its zero-mass outside fibers. -/
theorem sum_cell_potential {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) :
    (∑ i, massPotential (NeighborSampling.cellMass (C.block hab hb) i)) =
      potential F a b := by
  classical
  calc
    _ = ∑ i : Fin (n + 1), if a ≤ i.val ∧ i.val < b then
        massPotential (F.mass i.val) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [C.cellMass_eq hab hb i hi.1 hi.2]
      · rw [C.cellMass_outside hab hb i hi]
        simp [massPotential]
    _ = potential F a b := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then
        massPotential (F.mass i) else 0), ← Finset.sum_filter]
      unfold potential
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega

/-- The actual uniform cell law has the precise first moment required by the
reciprocal ledger, with the intrinsic original-host potential. -/
theorem auxiliary_mean {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (hN : 0 < C.cut b - C.cut a) :
    (∑ p, Real.sqrt
      (NeighborSampling.cellMass (C.block hab hb) (C.block hab hb p) /
        (C.cut b - C.cut a : ℕ))) / (C.cut b - C.cut a : ℕ) =
      potential F a b / (length F a b * Real.sqrt (length F a b)) := by
  rw [NeighborSampling.auxiliary_mean _ hN, C.sum_cell_potential hab hb,
    C.length_eq hab hb]

/-- The second moment of the same actual cell sample is bounded by the exact
normalized original-host potential. No independent sample is postulated. -/
theorem auxiliary_second_moment {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (hN : 0 < C.cut b - C.cut a) :
    (∑ p, Real.sqrt
      (NeighborSampling.cellMass (C.block hab hb) (C.block hab hb p) /
        (C.cut b - C.cut a : ℕ)) ^ 2) / (C.cut b - C.cut a : ℕ) ≤
      potential F a b / (length F a b * Real.sqrt (length F a b)) := by
  rw [← C.auxiliary_mean hab hb hN]
  exact NeighborSampling.auxiliary_second_moment _ hN

/-- The central-quarter predicate on actual local cells is the central-quarter
condition in the fixed original real coordinates. -/
theorem central_coordinates {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a))
    (hp : MonoidProduct.ColoredInversion.CentralPivot (C.cut b - C.cut a) p) :
    3 * length F a b ≤
        8 * (((C.cut a + p.val + 1 : ℕ) : ℝ) - F.logicalCut a) ∧
      8 * (((C.cut a + p.val + 1 : ℕ) : ℝ) - F.logicalCut a) ≤
        5 * length F a b := by
  rw [← C.length_eq hab hb, ← C.agrees a (by omega)]
  have he : ((C.cut a + p.val + 1 : ℕ) : ℝ) - (C.cut a : ℝ) = (p.val + 1 : ℕ) := by
    push_cast
    ring
  rw [he]
  exact_mod_cast hp

/-- A genuine sampled central cell, located in its original block, constructs
the reciprocal erasure ledger directly whenever both induced children survive. -/
noncomputable def sampledErasure {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a))
    (hp : MonoidProduct.ColoredInversion.CentralPivot (C.cut b - C.cut a) p)
    (hl : a < (C.block hab hb p).val) (hr : (C.block hab hb p).val + 1 < b) :
    ReciprocalWeightBudget.Erasure (length F a b)
      (F.mass (C.block hab hb p).val) (potential F a b) :=
  erasure F hl hr hb (C.block_spec hab hb p).2.2.1.le
    (C.block_spec hab hb p).2.2.2 (C.central_coordinates hab hb p hp)

end IntegralCuts
end MonoidProduct.Tropical.NeighborBlockGeometry
