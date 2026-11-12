import MonoidProduct.Tropical.HiddenAtoms.TwoStream
import MonoidProduct.Tropical.HiddenAtoms.InterfaceChecks

set_option linter.style.header false

/-!
# Regression checks for two ordered streams

On the host `[0, 10)` with atoms `[0, 1)`, `[1, 9)`, `[9, 10)` (payload: the left end):

* `ex_stretch_left`, `ex_stretch_right`, `ex_stretch_mass`: the atom `[1, 9)` is
  stretched to `[2, 18)` and split at `10`; the tick `9` lies in the left half
  `[2, 10)`, the tick `10` in the right half `[10, 18)`, both of mass `8`, with the
  original answer `(1, 9, 1)` and the side as payload.
* `ex_pos`: `u = 2` on `[1, 9)` and `v = -1` on `[9, 10)` give a pair above `τ = 0`.
* `ex_same_atom`: with `v = -1` only on the atom of `u`, nothing is above `τ = 0`: both
  fields of one atom never form a pair (blue before red inside an atom).
* `ex_neg_threshold`, `ex_neg_threshold'`: `u + v = -2` is above `τ = -5/2` and not
  above `τ = -3/2` (negative thresholds).
* `ex_bot`: for `τ = -∞` the target asks for an ordered pair of finite fields.

On ordinary arrays:

* `stock_iff`, `stock_threshold_qQuery_le`: the stock threshold `∃ i < j, τ < z_j - z_i`
  for every real `τ`, negative ones included, with `O(√n)` queries
  (`u = -z`, `v = z`).
-/

namespace MonoidProduct.HiddenAtoms.TwoStream.Checks

open MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.InterfaceChecks (ex)
open MonoidProduct.HiddenAtoms.TwoStream

/-! ## The stretched partition -/

theorem ex_stretch_left : ex.stretch.locate () 9 = (2, 10, ((1, 9, 1), false)) := by
  rw [stretch_locate (by decide) (by decide)]
  decide

theorem ex_stretch_right : ex.stretch.locate () 10 = (10, 18, ((1, 9, 1), true)) := by
  rw [stretch_locate (by decide) (by decide)]
  decide

theorem ex_stretch_mass : ex.stretch.mass () 9 = 8 ∧ ex.stretch.mass () 10 = 8 := by
  rw [stretch_mass (by decide) (by decide), stretch_mass (by decide) (by decide)]
  decide

/-! ## Two streams on the example host -/

/-- `u = 2` on the atom `[1, 9)`, missing elsewhere. -/
noncomputable def uEx : ℕ × ℕ × ℕ → Trop := fun w => if w.1 = 1 then ((2 : ℝ) : Trop) else ⊥

/-- `v = -1` on the atom `[9, 10)`, missing elsewhere. -/
noncomputable def vLate : ℕ × ℕ × ℕ → Trop := fun w => if w.1 = 9 then ((-1 : ℝ) : Trop) else ⊥

/-- `v = -1` on the atom `[1, 9)` (the atom of `u`), missing elsewhere. -/
noncomputable def vSame : ℕ × ℕ × ℕ → Trop := fun w => if w.1 = 1 then ((-1 : ℝ) : Trop) else ⊥

/-- `v = -4` on the atom `[9, 10)`, missing elsewhere. -/
noncomputable def vNeg : ℕ × ℕ × ℕ → Trop := fun w => if w.1 = 9 then ((-4 : ℝ) : Trop) else ⊥

lemma ex_starts : ex.starts () = {0, 1, 9} := by decide

lemma ex_locate_1 : ex.locate () 1 = (1, 9, 1) := by decide

lemma ex_locate_9 : ex.locate () 9 = (9, 10, 9) := by decide

lemma ex_locate_0 : ex.locate () 0 = (0, 1, 0) := by decide

theorem ex_pos : twoStream ex uEx vLate ((0 : ℝ) : Trop) () = true := by
  simp only [twoStream, decide_eq_true_eq]
  refine ⟨1, by rw [ex_starts]; decide, 9, by rw [ex_starts]; decide, by norm_num, ?_⟩
  rw [ex_locate_1, ex_locate_9]
  simp only [uEx, vLate, ↓reduceIte, ← WithBot.coe_add, WithBot.coe_lt_coe]
  norm_num

/-- A pair needs two different atoms, in order. -/
theorem ex_same_atom : twoStream ex uEx vSame ((0 : ℝ) : Trop) () = false := by
  simp only [twoStream, decide_eq_false_iff_not]
  rintro ⟨s, hs, s', hs', hss', h⟩
  rw [ex_starts] at hs hs'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    simp_all [ex_locate_0, ex_locate_1, ex_locate_9, uEx, vSame]

theorem ex_neg_threshold : twoStream ex uEx vNeg ((-5 / 2 : ℝ) : Trop) () = true := by
  simp only [twoStream, decide_eq_true_eq]
  refine ⟨1, by rw [ex_starts]; decide, 9, by rw [ex_starts]; decide, by norm_num, ?_⟩
  rw [ex_locate_1, ex_locate_9]
  simp only [uEx, vNeg, ↓reduceIte, ← WithBot.coe_add, WithBot.coe_lt_coe]
  norm_num

theorem ex_neg_threshold' : twoStream ex uEx vNeg ((-3 / 2 : ℝ) : Trop) () = false := by
  have hsum : uEx (ex.locate () 1) + vNeg (ex.locate () 9) = ((-2 : ℝ) : Trop) := by
    rw [ex_locate_1, ex_locate_9]
    simp only [uEx, vNeg, ↓reduceIte, ← WithBot.coe_add]
    norm_num
  simp only [twoStream, decide_eq_false_iff_not]
  rintro ⟨s, hs, s', hs', hss', h⟩
  rw [ex_starts] at hs hs'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl
  all_goals first
    | (rw [hsum, WithBot.coe_lt_coe] at h; norm_num at h)
    | simp_all [ex_locate_0, ex_locate_1, ex_locate_9, uEx, vNeg]

/-- For `τ = -∞` the target is the existence of an ordered pair of finite fields. -/
theorem ex_bot : twoStream ex uEx vNeg ⊥ () = true ∧ twoStream ex uEx vSame ⊥ () = false := by
  simp only [twoStream, decide_eq_true_eq, decide_eq_false_iff_not, pred_bot_iff]
  refine ⟨⟨1, by rw [ex_starts]; decide, 9, by rw [ex_starts]; decide, by norm_num, ?_⟩, ?_⟩
  · rw [ex_locate_1, ex_locate_9]
    simp [uEx, vNeg]
  · rintro ⟨s, hs, s', hs', hss', h⟩
    rw [ex_starts] at hs hs'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
    rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
      simp_all [ex_locate_0, ex_locate_1, ex_locate_9, uEx, vSame]

/-! ## Stock thresholds of every sign -/

/-- With `u = -z` and `v = z`, two streams are the stock threshold `τ < z_j - z_i`. -/
theorem stock_iff {V : Type} {n : ℕ} (z : V → ℝ) (τ : ℝ) (x : Fin n → V) :
    UnitPred (fun a => ((-z a : ℝ) : Trop)) (fun a => (z a : Trop)) (τ : Trop) x ↔
      ∃ i j : Fin n, i < j ∧ τ < z (x j) - z (x i) := by
  unfold UnitPred
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ => ?_
  rw [← WithBot.coe_add, WithBot.coe_lt_coe]
  constructor <;> intro h <;> linarith

/-- **Stock thresholds of every sign** with `O(√n)` queries, for prices in a finite
alphabet; a negative threshold needs no same-date exclusion. -/
theorem stock_threshold_qQuery_le {V : Type} [Fintype V] [DecidableEq V] (z : V → ℝ) (τ : ℝ)
    (n : ℕ) :
    (QuantumQueryComplexity.qQuery
        (unitTwoStream (n := n) (fun a => ((-z a : ℝ) : Trop)) (fun a => (z a : Trop)) (τ : Trop))
        (1 / 3) : ℝ) ≤ 8192 * (1 + Cip.cipConst * 2 * Real.sqrt (2 * n)) :=
  unit_twoStream_qQuery_le _ _ _ n

end MonoidProduct.HiddenAtoms.TwoStream.Checks
