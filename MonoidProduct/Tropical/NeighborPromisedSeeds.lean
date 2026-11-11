import MonoidProduct.Tropical.NeighborNestedSeeds
import MonoidProduct.Tropical.NeighborORPromised

set_option linter.style.header false

/-!
# Nested public seeds on reached input promises

The primary seed and primary history determine the children before fresh
auxiliary randomness. The actual paired history is paid on the parent promise.
Conditional continuation estimates concern actual child-vector loads, uniformly
over all bounded smaller-child families, without assuming feasibility.
-/
namespace MonoidProduct.Tropical.NeighborPromisedSeeds
open QuantumQueryComplexity ExactHistory NeighborNestedSeeds NeighborORContinuation
open scoped BigOperators

variable {R T X I σ U P A : Type}
  [Fintype X] [Fintype I] [DecidableEq σ]
  [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

omit [Fintype A] in
set_option linter.unusedFintypeInType false in
/-- Primary and conditional auxiliary factors pay the actual paired output,
including all information present in either history. -/
theorem pairedProfile (read : X → I → σ) (primary : X → P) (auxiliary : X → A)
    (c d : X → ℝ) (hp : HasProfile read primary c)
    (ha : ∀ a, HasProfile (fiberRead read primary a)
      (fun x => auxiliary x.val) (fun x => d x.val)) :
    HasProfile read (fun x => (primary x, auxiliary x)) (fun x => c x + d x) := by
  classical
  exact hp.descriptorCompose ha

variable [Fintype R] [Fintype T]

open Classical in
/-- Build the promised recursion interface from nested public seeds and the
actual complete-history factor. Preparation is paid in primary average; actual
continuation saving is conditional and uniform over bounded smaller-child
vectors. Child validity and semantics remain explicit local obligations.
There is no assumed feasible parent or recursive child factor. -/
noncomputable def localData (read : X → I → σ) (valid : U → X → Prop)
    (f : U → X → Bool) (rank : U → ℕ) (profile : U → X → ℝ) (parent : U)
    (p : R → ℝ) (q : T → ℝ) (hp : ∀ r, 0 ≤ p r) (hq : ∀ t, 0 ≤ q t)
    (hps : ∑ r, p r = 1) (hqs : ∑ t, q t = 1)
    (primary : R → {x // valid parent x} → P)
    (auxiliary : R → T → {x // valid parent x} → A)
    (branch : R → P → Option (U × U))
    (smaller : ∀ r a l u, branch r a = some (l, u) →
      rank l < rank parent ∧ rank u < rank parent)
    (child_valid : ∀ r a l u, branch r a = some (l, u) →
      ∀ x : {x // valid parent x}, primary r x = a → valid l x.val ∧ valid u x.val)
    (terminal : ∀ r a, branch r a = none →
      ∀ x y, primary r x = a → primary r y = a → f parent x.val = f parent y.val)
    (decomposition : ∀ r a l u, branch r a = some (l, u) →
      ∀ x, primary r x = a → f parent x.val = (f l x.val || f u x.val))
    (gamma : R → T → P → A → Fin 2 → ℝ)
    (hgamma : ∀ r t a b j, 0 < gamma r t a b j)
    (c : R → {x // valid parent x} → ℝ)
    (d : R → T → {x // valid parent x} → ℝ)
    (history : ∀ r t, HasProfile (fun x : {x // valid parent x} => read x.val)
      (fun x => (primary r x, auxiliary r t x)) (fun x => c r x + d r t x))
    (saving : R → {x // valid parent x} → ℝ)
    (prep : ∀ x, (∑ r, p r * (c r x + ∑ t, q t * d r t x)) ≤
      ∑ r, p r * saving r x)
    (continuation : ∀ child : U → Family X I,
      (∀ u, rank u < rank parent → ∀ x, valid u x → (child u).load x ≤ profile u x) →
      ∀ r (x : {x // valid parent x}),
      (∑ t, q t * (NeighborORRecursion.branchFamily f parent (branch r (primary r x))
        (gamma r t (primary r x) (auxiliary r t x)) child).load x.val) ≤
          profile parent x.val - saving r x) :
    NeighborORPromised.LocalData (R := R × T) (P := P) (A := A)
      read valid f rank profile parent where
  weight := weight p q
  weight_nonneg := weight_nonneg hp hq
  weight_sum := weight_sum hps hqs
  label s x := (primary s.1 x, auxiliary s.1 s.2 x)
  branch := primaryBranch branch
  smaller s := smaller s.1
  child_valid s := child_valid s.1
  terminal s := terminal s.1
  decomposition s := decomposition s.1
  gamma s := gamma s.1 s.2
  gamma_pos s := hgamma s.1 s.2
  prep s x := c s.1 x + d s.1 s.2 x
  history s := history s.1 s.2
  saving x := ∑ r, p r * saving r x
  prep_paid x := by
    rw [preparation_expectation p q hqs (fun r => c r x) (fun r t => d r t x)]
    exact prep x
  continuation_saved child hchild x := by
    calc
      _ ≤ ∑ r, p r * (profile parent x.val - saving r x) :=
        expectation_le p q hp _ _ (fun r => continuation child hchild r x)
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]

end MonoidProduct.Tropical.NeighborPromisedSeeds
