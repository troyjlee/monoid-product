import MonoidProduct.Tropical.WidthThreeOptimizer
import MonoidProduct.Tropical.WidthThreeProduct
import MonoidProduct.Tropical.LocalQueryQuantum

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Concrete square-root clean factors for ordered two-stream records

The existing unconditional stock optimizer is instantiated in the tagged
ordered additive group. Virtual slots sharing a physical record are composed
with that original record's query. Output masking is charged explicitly.
-/

namespace MonoidProduct.Tropical.WidthThree

open QuantumQueryComplexity
open MonoidProduct.Stock.Optimization
open MonoidProduct.Stock.ThresholdReduction
open MonoidProduct.ColoredInversion
open MonoidProduct.Tropical.LocalQuery

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The established stock theorem supplies clean factors for every word of
length at least two, not merely a native algorithm or an optimizer hypothesis. -/
theorem exactStock_hasDual {P : Type} [AddCommGroup P] [LinearOrder P]
    [IsOrderedAddMonoid P] {n : ℕ} (hn : 2 ≤ n) (value : Fin n → S → P) :
    HasDual (exactStockOutput hn value) (stockDualConstant coloredSqrtConstant * Real.sqrt n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have he : exactStockOutput hn value =
          (fun x => canonicalOutput (fun i => value i (x i))) := rfl
      rw [he]
      convert canonicalStock_hasDual_of_cip value
        MonoidProduct.Stock.Optimization.coloredSqrtConstant_nonneg
        finiteCIPBound_coloredSqrtConstant using 1;
        norm_num [Nat.cast_add, Nat.cast_one, add_assoc]

/-- Explicit absolute dual coefficient for complete two-transition records.
It includes duplicated-coordinate composition and the output mask. -/
noncomputable def pairDualConstant : ℝ := 8 * stockDualConstant coloredSqrtConstant

/-- The two-transition dual coefficient is nonnegative. -/
theorem pairDualConstant_nonneg : 0 ≤ pairDualConstant := by
  have h := stockDualConstant_nonneg MonoidProduct.Stock.Optimization.coloredSqrtConstant_nonneg
  unfold pairDualConstant
  positivity

/-- Complete missing-aware canonical ordered-pair output has actual clean
cost `pairDualConstant * √m`, uniformly in all finite full-record alphabets.
Its record includes the optimum, earliest positions, and both raw weights.
The empty arena has zero cost. -/
theorem hasDual_canonicalPairRecord (m : ℕ) (a b : Fin m → S → Trop) :
    HasDual (fun x : Fin m → S => canonicalPairRecord (fun i => a i (x i)) (fun i => b i (x i)))
      (pairDualConstant * Real.sqrt m) := by
  by_cases hm : m = 0
  · subst m
    simpa [canonicalPairRecord] using
      (hasDual_const (f := fun x : Fin 0 → S =>
        canonicalPairRecord (fun i => a i (x i)) (fun i => b i (x i)))
        (fun x y => by simp [canonicalPairRecord]))
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have hn : 2 ≤ 2*m := by omega
  let value : Fin (2*m) → S → TaggedPrice := fun k s =>
    if k.val % 2 = 0 then bluePrice (recordDate k) (b (recordDate k) s)
    else redPrice (recordDate k) (a (recordDate k) s)
  classical
  let : DecidableEq (TaggedPrice × Trade (2*m)) := instDecidableEqProd
  have hs := exactStock_hasDual hn value
  have hshared := (hs.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) (fun k => hasDual_ofCoord (recordDate k) (id : S → S))
  have hC := stockDualConstant_nonneg MonoidProduct.Stock.Optimization.coloredSqrtConstant_nonneg
  have hmask := hshared.postcomp (by positivity) (fun p => maskGain p.1)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hmask
  have he : HasDual
      (fun x : Fin m → S => canonicalPairRecord (fun i => a i (x i)) (fun i => b i (x i)))
      (2 * (2 * (stockDualConstant coloredSqrtConstant * Real.sqrt (2*m)))) := by
    apply hmask.ofEq
    intro x
    rw [canonicalPairRecord_eq_maskGain hpos]
    congr 1
    change (exactStockOutput hn value (fun k => x (recordDate k))).1 = _
    let := trade_nonempty hn
    change (ofLex (optimumScore (priceWord (fun i => a i (x i)) (fun i => b i (x i))))).1 = _
    rw [optimumScore_first]
    rfl
  apply he.mono
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ≤ (2 : ℝ) := by
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num
  have hb := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (m : ℝ))
  unfold pairDualConstant
  nlinarith [mul_le_mul_of_nonneg_left hb hC]

/-- Concrete original-address supported factors for the full canonical pair
record. Both vector families vanish outside the selected physical arena.
The record uses local chronological positions; an increasing `e` transports
this earliest-position guarantee to the physical address order. -/
theorem supported_canonicalPairRecord {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {m : ℕ} (a b : Fin m → S → Trop)
    {e : Fin m → I} (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read
      (fun x => canonicalPairRecord (fun i => a i (read x (e i))) (fun i => b i (read x (e i))))
      (Set.range e) (pairDualConstant * Real.sqrt m) := by
  exact supported_of_local he read (hasDual_canonicalPairRecord m a b)

end MonoidProduct.Tropical.WidthThree
