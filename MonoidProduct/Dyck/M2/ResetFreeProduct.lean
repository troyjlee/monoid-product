import MonoidProduct.Dyck.M2.ResetWitness

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 100

/-!
# Total square-root reconstruction on reset-free inputs

The height-one Brandt quotient retains precisely the five normal forms of
level at most one. Its zero predicate on lazy letters is the existence of an
equal-sign consecutive-active pair. Thus a reset-free word's full `M₂` product
is the canonical lift of its `B₂¹` quotient product. The algorithm and its dual
are total; only the reconstruction equation has a reset-free hypothesis.
-/

namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix

/-- The Brandt zero used by the height-one quotient. -/
def brandtZero : B2 := ↑(ReesZero.zero PB)

/-- Collapse the top level and zero, and identify the remaining five elements with `B₂¹`. -/
def brandtQuotient (p : DyckNF 2) : B2 :=
  if p = 1 then 1
  else if p = dyckLetter 2 false then ↑(ReesZero.cell PB 0 1)
  else if p = dyckLetter 2 true then ↑(ReesZero.cell PB 1 0)
  else if p = dyckLetter 2 false * dyckLetter 2 true then ↑(ReesZero.cell PB 0 0)
  else if p = dyckLetter 2 true * dyckLetter 2 false then ↑(ReesZero.cell PB 1 1)
  else brandtZero

/-- The canonical lift of a nonzero Brandt element; zero has an arbitrary fixed lift. -/
def brandtLift (p : B2) : DyckNF 2 :=
  if p = 1 then 1
  else if p = (↑(ReesZero.cell PB 0 1) : B2) then dyckLetter 2 false
  else if p = (↑(ReesZero.cell PB 1 0) : B2) then dyckLetter 2 true
  else if p = (↑(ReesZero.cell PB 0 0) : B2) then dyckLetter 2 false * dyckLetter 2 true
  else if p = (↑(ReesZero.cell PB 1 1) : B2) then dyckLetter 2 true * dyckLetter 2 false
  else DyckNF.zero

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Kernel reduction verifies the 225 entries of the two finite multiplication tables.
theorem brandtQuotient_mul : ∀ p q : DyckNF 2,
    brandtQuotient (p * q) = brandtQuotient p * brandtQuotient q := by decide

/-- The quotient as an actual monoid homomorphism. -/
def brandtHom : DyckNF 2 →* B2 where
  toFun := brandtQuotient
  map_one' := by decide
  map_mul' := brandtQuotient_mul

set_option maxRecDepth 10000 in
/-- The quotient is injective away from its zero fibre. -/
theorem brandtLift_quotient : ∀ p : DyckNF 2,
    brandtQuotient p ≠ brandtZero → brandtLift (brandtQuotient p) = p := by decide

/-- The quotient letter oracle is a known local map. -/
def brandtLetter (a : LazyLetter) : B2 := brandtQuotient (lazyLetter a)

theorem brandtLetter_ne_zero : ∀ a : LazyLetter, brandtLetter a ≠ brandtZero := by decide

theorem brandtLetter_eq_one : ∀ a : LazyLetter, brandtLetter a = 1 ↔ a = none := by decide

set_option maxRecDepth 10000 in
/-- The only forbidden adjacent quotient-letter transitions are equal active signs. -/
theorem brandtLetter_forbidden : ∀ (a b : LazyLetter) (i l j m : Fin 2),
    brandtLetter a = (↑(ReesZero.cell PB i l) : B2) →
    brandtLetter b = (↑(ReesZero.cell PB j m) : B2) → PB l j = false →
      a ≠ none ∧ b ≠ none ∧ a = b := by
  intro a b i l j m
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases l <;>
    fin_cases j <;> fin_cases m <;> decide

/-- Exact quotient evaluation under the original lazy oracle. -/
theorem brandt_product (n : ℕ) (x : M2Word n) :
    wordProd (id : B2 → B2) (fun i => brandtLetter (x i)) = brandtQuotient (lazyProduct n x) := by
  change orderedProd (fun i => brandtHom (lazyLetter (x i))) = brandtHom (lazyProduct n x)
  simp only [lazyProduct, orderedProd_eq_prod_ofFn]
  rw [map_list_prod, List.map_ofFn]
  rfl

/-- A zero quotient reveals a genuine physical reset, including all idle blockers. -/
theorem brandt_zero_implies_reset {n : ℕ} (x : M2Word n)
    (hz : wordProd (id : B2 → B2) (fun i => brandtLetter (x i)) = brandtZero) :
    ∃ i, IsEligibleReset (extendWord x) (hostWindow n) (Finset.range n) i := by
  have hb := (wordProd_eq_zero_iff (fun i => brandtLetter (x i))).1 hz
  rcases hb with ⟨i, hi, hz⟩ | ⟨i, j, hij, hj, hgap, a, b, c, d, hi, hj', hbad⟩
  · rw [padAt_of_lt _ hi] at hz
    exact False.elim (brandtLetter_ne_zero (x ⟨i, hi⟩) hz)
  · have hin : i < n := hij.trans hj
    rw [padAt_of_lt _ hin] at hi
    rw [padAt_of_lt _ hj] at hj'
    obtain ⟨hai, haj, he⟩ := brandtLetter_forbidden _ _ a b c d hi hj' hbad
    refine ⟨i, mem_eligible.mpr ⟨Finset.mem_range.mpr hin, Nat.zero_le _, hin⟩,
      j, mem_positions.mpr ⟨Nat.zero_le _, hj⟩, ⟨hij, ?_, ?_, ?_⟩, ?_⟩
    · simpa [extendWord, hin] using hai
    · simpa [extendWord, hj] using haj
    · intro t hit htj
      have htn : t < n := htj.trans hj
      have h := hgap t hit htj
      rw [padAt_of_lt _ htn] at h
      simpa [extendWord, htn] using (brandtLetter_eq_one _).1 h
    · simpa [extendWord, hin, hj] using he

/-- A total computable candidate for the exact product in the no-reset branch. -/
def resetFreeProduct {n : ℕ} (x : M2Word n) : DyckNF 2 :=
  brandtLift (wordProd (id : B2 → B2) (fun i => brandtLetter (x i)))

/-- On a reset-free input the canonical quotient lift is the full exact product. -/
theorem resetFreeProduct_correct {n : ℕ} (x : M2Word n)
    (hn : ¬ ∃ i, IsEligibleReset (extendWord x) (hostWindow n) (Finset.range n) i) :
    resetFreeProduct x = lazyProduct n x := by
  have hz : wordProd (id : B2 → B2) (fun i => brandtLetter (x i)) ≠ brandtZero :=
    fun h => hn (brandt_zero_implies_reset x h)
  rw [brandt_product] at hz
  unfold resetFreeProduct
  rw [brandt_product]
  exact brandtLift_quotient _ hz

/-- Explicit total cost of the reset-free reconstruction candidate. -/
def resetFreeProductConstant : ℝ := 4 * (16 * infixSqrtConstant + 48)

/-- The candidate has a total square-root dual, not merely a promised-input bound. -/
theorem resetFreeProduct_hasDual (n : ℕ) :
    HasDual (resetFreeProduct (n := n)) (resetFreeProductConstant * Real.sqrt (n : ℝ)) := by
  have hb := hasDual_wordProd_rees_sqrt PB n
  have h := (hb.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) (fun i : Fin n => hasDual_ofCoord i brandtLetter)
  have hpost := h.postcomp h.nonneg brandtLift
  apply (hpost.ofEq (g := resetFreeProduct (n := n)) (fun _ => rfl)).mono
  rw [numZero_PB]
  unfold resetFreeProductConstant
  ring_nf
  exact le_rfl

end MonoidProduct.M2
