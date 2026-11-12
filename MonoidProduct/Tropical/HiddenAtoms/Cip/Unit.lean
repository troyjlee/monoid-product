import MonoidProduct.Tropical.HiddenAtoms.Cip.Recursion
import MonoidProduct.Tropical.HiddenAtoms.UnitAtoms

set_option linter.style.header false

/-!
# Hidden colored inversion on unit atoms

Ordinary colored inversion (`ColoredInversion.CIP`, records `CRecord V` of a finite
totally ordered alphabet `V`) is hidden colored inversion on unit atoms
(`unitPartition`, every position an atom of mass one, payload its record), with the
values of `V` replaced by their ranks `vrank v = #{w < v}`, which preserves and
reflects the strict order (`unit_cip_eq`).  The unit locator has coefficient `2`
(`unit_hasLocator`), so `hasProfile_cip` and `qQueryOn_cip_le` recover the
colored-inversion square-root bound (`CIP_qQuery_le`), with a constant independent
of `V`.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.ColoredInversion (CRecord CWord CIP)

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- The rank of a value: the number of strictly smaller values. -/
noncomputable def vrank (v : V) : ℝ := ((univ.filter fun w => w < v).card : ℝ)

/-- Ranks preserve and reflect the strict order. -/
theorem vrank_lt_vrank {a b : V} : vrank a < vrank b ↔ a < b := by
  unfold vrank
  rw [Nat.cast_lt]
  constructor
  · intro h
    by_contra hab
    refine absurd h (not_lt.2 (card_le_card fun w hw => ?_))
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.trans_le (not_lt.1 hab)
  · intro hab
    refine card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact hw.trans hab
    · have := hsub (mem_filter.2 ⟨mem_univ a, hab⟩)
      simp at this

/-- The record of a unit atom, with values replaced by their ranks. -/
noncomputable def recU (w : ℕ × ℕ × CRecord V) : CRecord ℝ :=
  match w.2.2 with
  | .idle => .idle
  | .red a => .red (vrank a)
  | .blue b => .blue (vrank b)

theorem recU_eq_red {w : ℕ × ℕ × CRecord V} {α : ℝ} :
    recU w = .red α ↔ ∃ a, w.2.2 = .red a ∧ vrank a = α := by
  obtain ⟨_, _, r⟩ := w
  cases r <;> simp [recU]

theorem recU_eq_blue {w : ℕ × ℕ × CRecord V} {β : ℝ} :
    recU w = .blue β ↔ ∃ b, w.2.2 = .blue b ∧ vrank b = β := by
  obtain ⟨_, _, r⟩ := w
  cases r <;> simp [recU]

omit [Fintype V] [LinearOrder V] in
theorem unit_mem_subStarts {x : CWord n V} {s : ℕ} :
    s ∈ NeighborOr.subStarts (unitPartition (id : CWord n V → Fin n → CRecord V) id) x (0, n) ↔
      s < n := by
  simp only [NeighborOr.subStarts, mem_filter, Partition.mem_starts, unit_mem_bd]
  change (s ≤ n ∧ s < n) ∧ 0 ≤ s ∧ s < n ↔ s < n
  omega

/-- **Unit atoms**: hidden colored inversion on unit atoms is ordinary colored
inversion. -/
theorem unit_cip_eq (x : CWord n V) :
    cip (unitPartition (id : CWord n V → Fin n → CRecord V) id) recU (0, n) x = CIP n x := by
  classical
  rw [Bool.eq_iff_iff, cip, decide_eq_true_iff, ColoredInversion.cip_eq_true]
  constructor
  · rintro ⟨s, hs, s', hs', hss', α, β, hα, hβ, hαβ⟩
    rw [unit_mem_subStarts] at hs hs'
    rw [unit_locate hs] at hα
    rw [unit_locate hs'] at hβ
    obtain ⟨a, ha, rfl⟩ := recU_eq_red.1 hα
    obtain ⟨b, hb, rfl⟩ := recU_eq_blue.1 hβ
    exact ⟨⟨s, hs⟩, ⟨s', hs'⟩, hss', a, b, ha, hb, vrank_lt_vrank.1 hαβ⟩
  · rintro ⟨i, j, hij, a, b, ha, hb, hab⟩
    refine ⟨i, unit_mem_subStarts.2 i.isLt, j, unit_mem_subStarts.2 j.isLt, hij, vrank a,
      vrank b, ?_, ?_, vrank_lt_vrank.2 hab⟩
    · rw [unit_locate i.isLt]
      exact recU_eq_red.2 ⟨a, ha, rfl⟩
    · rw [unit_locate j.isLt]
      exact recU_eq_blue.2 ⟨b, hb, rfl⟩

/-- **The colored-inversion square-root bound from hidden colored inversion.** -/
theorem CIP_qQuery_le (n : ℕ) :
    (QuantumQueryComplexity.qQuery (CIP n (V := V)) (1 / 3) : ℝ) ≤
      8192 * (1 + cipConst * 2 * Real.sqrt n) := by
  have h := qQueryOn_cip_le
    (unit_hasLocator (read := (id : CWord n V → Fin n → CRecord V)) (φ := id))
    (by norm_num) recU
  have hf : (fun x => cip (unitPartition (id : CWord n V → Fin n → CRecord V) id) recU
      ((unitPartition (id : CWord n V → Fin n → CRecord V) id).lo,
        (unitPartition (id : CWord n V → Fin n → CRecord V) id).hi) x) = CIP n :=
    funext unit_cip_eq
  rw [hf] at h
  change _ ≤ 8192 * (1 + cipConst * 2 * Real.sqrt ((n - 0 : ℕ) : ℝ)) at h
  rwa [Nat.sub_zero] at h

end MonoidProduct.HiddenAtoms.Cip
