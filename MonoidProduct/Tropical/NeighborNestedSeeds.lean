import MonoidProduct.Tropical.NeighborORRecursion

set_option linter.style.header false

/-!
# Primary histories before auxiliary randomness

A primary seed and exact primary label fix the two child states. A separate
public auxiliary seed then supplies observations. This construction derives
the full exact-history profile and both global ledgers from their conditional
versions, and prevents the auxiliary seed from changing the positive selector.
Primary preparation is bounded only on average, so a large neighbor need not
fit a pointwise pivot charge.
-/
namespace MonoidProduct.Tropical.NeighborNestedSeeds
open QuantumQueryComplexity ExactHistory NeighborORRecursion
open scoped BigOperators

variable {R T : Type}

/-- Independent public primary/auxiliary seed weights. The two auxiliary child
samples within the second seed may still be correlated. -/
def weight (p : R → ℝ) (q : T → ℝ) (s : R × T) : ℝ := p s.1 * q s.2

/-- Product public-seed probabilities are nonnegative. -/
theorem weight_nonneg {p : R → ℝ} {q : T → ℝ}
    (hp : ∀ r, 0 ≤ p r) (hq : ∀ t, 0 ≤ q t) (s : R × T) :
    0 ≤ weight p q s := mul_nonneg (hp s.1) (hq s.2)

variable [Fintype R] [Fintype T]

/-- Finite public product seeds are normalized. -/
theorem weight_sum {p : R → ℝ} {q : T → ℝ}
    (hp : ∑ r, p r = 1) (hq : ∑ t, q t = 1) : ∑ s, weight p q s = 1 := by
  simp only [weight, Fintype.sum_prod_type, ← Finset.mul_sum, hq, mul_one, hp]

/-- The actual product-law expectation is the primary average of the
conditional auxiliary expectations. -/
theorem expectation (p : R → ℝ) (q : T → ℝ) (f : R → T → ℝ) :
    (∑ s, weight p q s * f s.1 s.2) = ∑ r, p r * ∑ t, q t * f r t := by
  simp only [weight, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

/-- A primary charge is paid once, before the conditional auxiliary charge. -/
theorem preparation_expectation (p : R → ℝ) (q : T → ℝ)
    (hq : ∑ t, q t = 1) (c : R → ℝ) (d : R → T → ℝ) :
    (∑ s, weight p q s * (c s.1 + d s.1 s.2)) =
      ∑ r, p r * (c r + ∑ t, q t * d r t) := by
  rw [expectation p q (fun r t => c r + d r t)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq, one_mul]

/-- Pointwise conditional bounds give the global product-law bound. -/
theorem expectation_le (p : R → ℝ) (q : T → ℝ) (hp : ∀ r, 0 ≤ p r)
    (f : R → T → ℝ) (b : R → ℝ) (h : ∀ r, (∑ t, q t * f r t) ≤ b r) :
    (∑ s, weight p q s * f s.1 s.2) ≤ ∑ r, p r * b r := by
  rw [expectation]
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hp r)

omit [Fintype R] [Fintype T] in
/-- The public branch lookup ignores the auxiliary component of the seed. -/
def primaryBranch {P U : Type} (branch : R → P → Option (U × U))
    (s : R × T) : P → Option (U × U) := branch s.1

omit [Fintype R] [Fintype T] in
/-- Varying auxiliary randomness cannot change the named children. -/
theorem primaryBranch_independent {P U : Type} (branch : R → P → Option (U × U))
    (r : R) (t u : T) : primaryBranch branch (r, t) = primaryBranch branch (r, u) := rfl

variable {X I σ U P A : Type} [Fintype X] [Fintype I] [DecidableEq σ]
  [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

/-- Construct the recursive local interface from actual primary and auxiliary
history factors. Child states and semantic obligations use only the primary
seed and label. The preparation ledger is averaged over primary seeds, while continuation
is bounded conditional on each primary history. Thus a costly pivot need not
pay for its own preparation alone. No feasible parent or child vectors are assumed. -/
noncomputable def localData (read : X → I → σ) (f : U → X → Bool)
    (rank : U → ℕ) (profile : U → X → ℝ) (parent : U)
    (p : R → ℝ) (q : T → ℝ) (hp : ∀ r, 0 ≤ p r) (hq : ∀ t, 0 ≤ q t)
    (hps : ∑ r, p r = 1) (hqs : ∑ t, q t = 1)
    (primary : R → X → P) (auxiliary : R → T → X → A)
    (branch : R → P → Option (U × U))
    (smaller : ∀ r a l u, branch r a = some (l, u) →
      rank l < rank parent ∧ rank u < rank parent)
    (terminal : ∀ r a, branch r a = none →
      ∀ x y, primary r x = a → primary r y = a → f parent x = f parent y)
    (decomposition : ∀ r a l u, branch r a = some (l, u) →
      ∀ x, primary r x = a → f parent x = (f l x || f u x))
    (gamma : R → T → P → A → Fin 2 → ℝ)
    (hgamma : ∀ r t a b j, 0 < gamma r t a b j)
    (c : R → X → ℝ) (d : R → T → X → ℝ)
    (hprimary : ∀ r, HasProfile read (primary r) (c r))
    (hauxiliary : ∀ r t a, HasProfile (fiberRead read (primary r) a)
      (fun x => auxiliary r t x.val) (fun x => d r t x.val))
    (saving : R → X → ℝ)
    (prep : ∀ x, (∑ r, p r * (c r x + ∑ t, q t * d r t x)) ≤
      ∑ r, p r * saving r x)
    (continuation : ∀ r x,
      (∑ t, q t * branchCharge f profile parent (branch r (primary r x))
        (gamma r t (primary r x) (auxiliary r t x)) x) ≤ profile parent x - saving r x) :
    LocalData (R := R × T) (P := P) (A := A) read f rank profile parent where
  weight := weight p q
  weight_nonneg := weight_nonneg hp hq
  weight_sum := weight_sum hps hqs
  label s x := (primary s.1 x, auxiliary s.1 s.2 x)
  branch := primaryBranch branch
  smaller s := smaller s.1
  terminal s := terminal s.1
  decomposition s := decomposition s.1
  gamma s := gamma s.1 s.2
  gamma_pos s := hgamma s.1 s.2
  prep s x := c s.1 x + d s.1 s.2 x
  history s := by
    classical
    exact (hprimary s.1).descriptorCompose (hauxiliary s.1 s.2)
  saving x := ∑ r, p r * saving r x
  prep_paid x := by
    rw [preparation_expectation p q hqs (fun r => c r x) (fun r t => d r t x)]
    exact prep x
  continuation_saved x := by
    calc
      _ ≤ ∑ r, p r * (profile parent x - saving r x) :=
        expectation_le p q hp _ _ (fun r => continuation r x)
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]

end MonoidProduct.Tropical.NeighborNestedSeeds
