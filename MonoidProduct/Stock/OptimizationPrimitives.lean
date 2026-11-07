import MonoidProduct.Stock.OptimizationStockSemantics
import MonoidProduct.Stock.ThresholdReduction

/-!
# Concrete finite-output native primitives for stock optimization

Numerical prices may be infinite or arbitrarily precise. All actual algorithm
outputs lie in a finite, input-independent alphabet of possible gains. The
only conditional primitive here is the uniform colored-inversion dual bound.
-/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
open MonoidProduct.Stock.Chan
open MonoidProduct.ColoredInversion
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {I S P : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- Every potential gain between two known physical coordinate maps, plus zero.
This alphabet is fixed before the input is queried. -/
def gainAlphabet (value : I → S → P) : Finset P :=
  insert 0 (Finset.univ.image fun t : (I × S) × (I × S) =>
    value t.2.1 t.2.2 - value t.1.1 t.1.2)

/-- Finite exact gain values used as the adaptive optimizer's output type. -/
abbrev GainValue (value : I → S → P) := {v // v ∈ gainAlphabet value}

/-- The optional no-trade value belongs to the finite alphabet. -/
theorem zero_mem_gainAlphabet (value : I → S → P) : 0 ∈ gainAlphabet value := by
  simp [gainAlphabet]

/-- Every authentic queried endpoint difference belongs to the alphabet. -/
theorem sub_mem_gainAlphabet (value : I → S → P) (i j : I) (a b : S) :
    value j b - value i a ∈ gainAlphabet value := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image_of_mem _ (Finset.mem_univ ((i,a),(j,b)))

instance gainValue_nonempty (value : I → S → P) : Nonempty (GainValue value) :=
  ⟨⟨0,zero_mem_gainAlphabet value⟩⟩

/-- Authentic optional profit over any known coordinate map is representable. -/
theorem optionalProfit_mem {n : ℕ} (value : I → S → P) (e : Fin n → I) (x : I → S) :
    optionalProfit (fun i => value (e i) (x (e i))) ∈ gainAlphabet value := by
  rcases optionalProfit_attained (fun i => value (e i) (x (e i))) with h | ⟨i,j,_,h⟩
  · rw [h]; exact zero_mem_gainAlphabet value
  · rw [h]; exact sub_mem_gainAlphabet value _ _ _ _

/-- Exact optional profit represented in the algorithm's finite gain alphabet. -/
noncomputable def encodedProfit {n : ℕ} (value : I → S → P) (e : Fin n → I)
    (x : I → S) : GainValue value := ⟨_,optionalProfit_mem value e x⟩

/-- Every concrete crossover value belongs to the finite gain alphabet. -/
theorem crossover_mem {b m : ℕ} [Nonempty (Fin m)] (value : I → S → P)
    (e : Fin b → Fin m → I) (x : I → S) : crossover value e x ∈ gainAlphabet value := by
  rcases crossover_attained value e x with h | ⟨a,a',_,i,j,h⟩
  · rw [h]; exact zero_mem_gainAlphabet value
  · rw [h]; exact sub_mem_gainAlphabet value _ _ _ _

/-- Finite exact crossover output, with its actual numerical order retained. -/
noncomputable def encodedCrossover {b m : ℕ} [Nonempty (Fin m)] (value : I → S → P)
    (e : Fin b → Fin m → I) (x : I → S) : GainValue value := ⟨_,crossover_mem value e x⟩

/-- Finite recoding of crossover preserves the dual cost exactly. -/
theorem encodedCrossover_hasDual {b m : ℕ} [Nonempty (Fin m)] (value : I → S → P)
    (e : Fin b → Fin m → I) : HasDual (encodedCrossover value e)
      ((192 * Real.sqrt m) * (24 * Real.sqrt (Fintype.card (Option (Trade b))))) := by
  exact (crossover_hasDual value e).ofKer fun _ _ =>
    ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩

/-- An actual amplified native crossover call, with explicit cap and error. -/
theorem exists_crossover_call {b m : ℕ} [Nonempty (Fin m)] (value : I → S → P)
    (e : Fin b → Fin m → I) (k : ℕ) :
    ∃ T : Call I S (GainValue value),
      (T.cap : ℝ) ≤ (8*(k+1) : ℕ)*uniformExtractionConstant*
        (1+(192*Real.sqrt m)*(24*Real.sqrt (Fintype.card (Option (Trade b))))) ∧
      ∀ x, (IdealCall.deterministic T (encodedCrossover value e)).error x ≤
        (1/8 : ℝ)^(k+1) :=
  Call.exists_amplified_of_hasDual (encodedCrossover_hasDual value e) (by positivity) k

/-- A position-dependent adjacent maximum uses a concrete `192√(n+1)` dual. -/
theorem adjacentMaximum_hasDual {n : ℕ} (value : Fin (n+2) → S → P) :
    HasDual (fun x => adjacentMaximum (fun i => value i (x i))) (192*Real.sqrt (n+1)) := by
  have h := HasDual.max' (Pi:=Fin (n+1)) (c₀:=8) (by norm_num : (0:ℝ)≤8)
    (g:=fun i x => value i.succ (x i.succ) - value i.castSucc (x i.castSucc))
    (fun i => by
      have h := HasDual.combine₂ (fun a b : P => b-a) (by norm_num) (by norm_num)
        (hasDual_ofCoord i.castSucc (value i.castSucc)) (hasDual_ofCoord i.succ (value i.succ))
      convert h using 1 <;> norm_num)
  convert h using 1 <;> try rfl
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

/-- Uniform finite-alphabet colored-inversion bound, the only decision theorem
assumed by the stock optimizer specialization. -/
def FiniteCIPBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [LinearOrder V],
    HasDual (CIP n (V:=V)) (C*Real.sqrt n)

/-- Concrete stock threshold dual on arbitrary known physical coordinate maps.
Repeated physical positions are permitted and their read cost is fully charged. -/
theorem mappedThreshold_hasDual {n : ℕ} (value : I → S → P) (e : Fin n → I)
    (v : P) {C : ℝ} (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    HasDual (fun x : I → S => decide (v < optionalProfit (fun i => value (e i) (x (e i)))))
      (4*(C*Real.sqrt (2*n))) := by
  by_cases hv : 0 ≤ v
  · have h := ThresholdReduction.threshold_hasDual_of_finite_cip
      (fun i => value (e i)) v hv
      (by convert hcip (2*n) {p // p ∈ ThresholdReduction.valueAlphabet (fun i => value (e i)) v} using 1)
    have hp := (h.weighted_const (c₀:=2) (by norm_num)).composeShared
      (fun _ => by norm_num) (fun i => hasDual_ofCoord (e i) (id : S → S))
    have he := hp.ofEq (g:=fun x : I → S =>
      decide (v < optionalProfit (fun i => value (e i) (x (e i))))) (by
        intro x
        simp only [sharedFun,id_eq,lt_optionalProfit_iff _ hv])
    convert he using 1 <;> simp only [Nat.cast_mul,Nat.cast_ofNat] <;> ring
  · have hn : v < 0 := lt_of_not_ge hv
    have he (x : I → S) : decide (v < optionalProfit (fun i => value (e i) (x (e i)))) = true := by
      simp [hn.trans_le (optionalProfit_nonneg _)]
    exact (hasDual_const (fun x y => (he x).trans (he y).symm)).mono (by positivity)

/-- Actual amplified native threshold call, including negative incumbents. -/
theorem exists_threshold_call {n : ℕ} (value : I → S → P) (e : Fin n → I)
    (v : P) {C : ℝ} (hC : 0 ≤ C) (hcip : FiniteCIPBound C) (k : ℕ) :
    ∃ T : Call I S Bool,
      (T.cap : ℝ) ≤ (8*(k+1) : ℕ)*uniformExtractionConstant*(1+4*(C*Real.sqrt (2*n))) ∧
      ∀ x, (IdealCall.deterministic T (fun x =>
        decide (v < optionalProfit (fun i => value (e i) (x (e i)))))).error x ≤
        (1/8 : ℝ)^(k+1) :=
  Call.exists_amplified_of_hasDual (mappedThreshold_hasDual value e v hC hcip) (by positivity) k

end MonoidProduct.Stock.Optimization
