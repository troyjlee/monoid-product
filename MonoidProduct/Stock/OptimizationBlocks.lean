import MonoidProduct.Stock.OptimizationTieBreak
import MonoidProduct.Stock.ChanNativeCalls

/-!
# Concrete block extrema and crossover optimization

Known position-dependent prices include the lexicographic tie-break used to
obtain a unique strict maximizing pair. Crossover values are computed by actual
native maximum-finding/dual extraction, uniformly in the numerical value range.
-/

namespace MonoidProduct.Stock.Optimization

open QuantumQueryComplexity
open MonoidProduct.Stock.Chan

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S P : Type} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
variable {b m : ℕ} [Nonempty (Fin m)]

/-- Maximum price in an indexed block of logical positions. Repeated physical
positions are allowed; each candidate evaluation is a single full-value query. -/
noncomputable def blockMaximum (value : I → S → P) (e : Fin m → I) (x : I → S) : P :=
  maxFun fun i => value (e i) (x (e i))

/-- Minimum price in the same indexed block. -/
noncomputable def blockMinimum (value : I → S → P) (e : Fin m → I) (x : I → S) : P :=
  maxFun (A := Pᵒᵈ) fun i => value (e i) (x (e i))

/-- Every block value is at most its maximum. -/
theorem le_blockMaximum (value : I → S → P) (e : Fin m → I) (x : I → S) (i : Fin m) :
    value (e i) (x (e i)) ≤ blockMaximum value e x :=
  le_maxFun (fun j => value (e j) (x (e j))) i

/-- Every block value is at least its minimum. -/
theorem blockMinimum_le (value : I → S → P) (e : Fin m → I) (x : I → S) (i : Fin m) :
    blockMinimum value e x ≤ value (e i) (x (e i)) := le_maxFun (A := Pᵒᵈ) _ i

/-- Block maxima are authentic input values. -/
theorem blockMaximum_attained (value : I → S → P) (e : Fin m → I) (x : I → S) :
    ∃ i, value (e i) (x (e i)) = blockMaximum value e x := exists_eq_maxFun _

/-- Block minima are authentic input values. -/
theorem blockMinimum_attained (value : I → S → P) (e : Fin m → I) (x : I → S) :
    ∃ i, value (e i) (x (e i)) = blockMinimum value e x :=
  exists_eq_maxFun (A := Pᵒᵈ) _

/-- Native-query dual for a position-dependent block maximum, cost `48√m`. -/
theorem blockMaximum_hasDual [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] (value : I → S → P) (e : Fin m → I) :
    HasDual (blockMaximum value e) (48 * Real.sqrt m) := by
  have h := HasDual.max' (Pi := Fin m) (c₀ := 2) (by norm_num : (0 : ℝ) ≤ 2)
    (g := fun i x => value (e i) (x (e i)))
    (fun i => hasDual_ofCoord (e i) (value (e i)))
  convert h using 1 <;> try rfl
  simp only [Fintype.card_fin]
  ring

/-- Native-query dual for a position-dependent block minimum, cost `48√m`. -/
theorem blockMinimum_hasDual [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] (value : I → S → P) (e : Fin m → I) :
    HasDual (blockMinimum value e) (48 * Real.sqrt m) := by
  have h := HasDual.max' (Pi := Fin m) (A := Pᵒᵈ) (c₀ := 2) (by norm_num : (0 : ℝ) ≤ 2)
    (g := fun i x => value (e i) (x (e i)))
    (fun i => hasDual_ofCoord (e i) (value (e i)))
  convert h using 1 <;> try rfl
  simp only [Fintype.card_fin]
  ring

/-- Best crossover gain, with optional no trade, between distinct ordered blocks. -/
noncomputable def crossover (value : I → S → P) (e : Fin b → Fin m → I) (x : I → S) : P :=
  maxFun fun p : Option (Trade b) => p.elim 0 fun t =>
    blockMaximum value (e t.val.2) x - blockMinimum value (e t.val.1) x

/-- Optional no trade makes the crossover nonnegative. -/
theorem crossover_nonneg (value : I → S → P) (e : Fin b → Fin m → I) (x : I → S) :
    0 ≤ crossover value e x := by
  unfold crossover
  exact le_maxFun (fun p : Option (Trade b) => p.elim 0 fun t =>
    blockMaximum value (e t.val.2) x - blockMinimum value (e t.val.1) x) none

/-- Every gain from an earlier block to a later block is bounded by the crossover. -/
theorem gain_le_crossover (value : I → S → P) (e : Fin b → Fin m → I) (x : I → S)
    (a a' : Fin b) (haa : a < a') (i j : Fin m) :
    value (e a' j) (x (e a' j)) - value (e a i) (x (e a i)) ≤ crossover value e x := by
  calc
    _ ≤ blockMaximum value (e a') x - blockMinimum value (e a) x :=
      sub_le_sub (le_blockMaximum value (e a') x j) (blockMinimum_le value (e a) x i)
    _ ≤ _ := by
      unfold crossover
      exact le_maxFun (fun p : Option (Trade b) => p.elim 0 fun t =>
        blockMaximum value (e t.val.2) x - blockMinimum value (e t.val.1) x)
        (some ⟨(a, a'), haa⟩)

/-- A nonzero crossover is attained by two authentic positions in strictly
ordered blocks; the alternative is the no-trade value zero. -/
theorem crossover_attained (value : I → S → P) (e : Fin b → Fin m → I) (x : I → S) :
    crossover value e x = 0 ∨ ∃ a a' : Fin b, a < a' ∧ ∃ i j : Fin m,
      crossover value e x = value (e a' j) (x (e a' j)) - value (e a i) (x (e a i)) := by
  obtain ⟨p, hp⟩ := exists_eq_maxFun
    (fun p : Option (Trade b) => p.elim 0 fun t =>
      blockMaximum value (e t.val.2) x - blockMinimum value (e t.val.1) x)
  cases p with
  | none => exact Or.inl (by simpa [crossover] using hp.symm)
  | some t =>
      obtain ⟨i, hi⟩ := blockMinimum_attained value (e t.val.1) x
      obtain ⟨j, hj⟩ := blockMaximum_attained value (e t.val.2) x
      exact Or.inr ⟨t.val.1, t.val.2, t.property, i, j, by simpa [crossover, hi, hj] using hp.symm⟩

/-- Concrete exact-dual crossover cost. The only numerical factors are the fixed
block count and `√m`; neither price magnitude nor precision occurs. -/
theorem crossover_hasDual [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] (value : I → S → P) (e : Fin b → Fin m → I) :
    HasDual (crossover value e)
      ((192 * Real.sqrt m) * (24 * Real.sqrt (Fintype.card (Option (Trade b))))) := by
  unfold crossover
  apply HasDual.max' (c₀ := 192 * Real.sqrt m) (by positivity)
  intro p
  cases p with
  | none =>
      exact (hasDual_const (f := fun _ : I → S => (0 : P)) (fun _ _ => rfl)).mono
        (by positivity)
  | some t =>
      have h := HasDual.combine₂ (fun a b : P => b - a) (by positivity) (by positivity)
        (blockMinimum_hasDual value (e t.val.1)) (blockMaximum_hasDual value (e t.val.2))
      convert h using 1 <;> try rfl
      ring

end MonoidProduct.Stock.Optimization
