import MonoidProduct.Stock.ChanProgramOptimizer
import MonoidProduct.Stock.ChanRecordScan

/-!
# Expected work and first-error bounds of the concrete Chan program

The bounds in this file concern the constructed program's actual ideal-law
functionals, not a separately postulated recurrence. Strict-record counting is
applied after proving the exact semantics of each recursive continuation.
-/

namespace MonoidProduct.Stock.Chan

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S N A : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A] [LinearOrder A]

/-- The fresh order call has exactly the uniform permutation distribution. -/
theorem orderCall_prob (b : ℕ) (x : I → S) (e : Order (Fin b)) :
    (orderCall (I := I) (S := S) b).preparation.prob x e = orderWeight e :=
  by
    exact classicalSeed_prob orderWeight orderWeight_nonneg sum_orderWeight x e

/-- Uniformly permuting child indices obeys the harmonic recursive-call bound,
even when different indices designate the same child subproblem. -/
theorem expected_scanCalls_children_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (value : N → A) (child : ι → N) (v : A) :
    expectedCost orderWeight (fun e : Order ι =>
      scanCalls value (List.ofFn fun t => child (e.symm t)) v) ≤
        branchingHarmonic (Fintype.card ι) := by
  have h := expected_scanCalls_le (fun i => value (child i)) v
  convert h using 1
  unfold expectedCost
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  dsimp only
  rw [← scanCalls_map value child (List.ofFn e.symm) v]
  simp [List.map_ofFn, Function.comp_def]

/-- The expectation of an affine charge under any normalized finite law. -/
theorem sum_affine {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) (hp : ∑ o, p o = 1) (a c : ℝ) :
    (∑ o, p o * (a + c * f o)) = a + c * ∑ o, p o * f o := by
  calc
    _ = ∑ o, (p o * a + c * (p o * f o)) := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul]

namespace ProgramOptimizer

/-- Every ideal scan charges one threshold call per child and recursive cost
only at those positions at which its actual strict comparison succeeds. -/
theorem cost_scan_le (test : N → A → Call I S Bool) (value : (I → S) → N → A)
    (recurse : N → Program I S A) (x : I → S)
    (hr : ∀ next f, (recurse next).score x f = f (value x next))
    {q C : ℝ} (ht : ∀ next v, (test next v).cap ≤ q)
    (hc : ∀ next, (recurse next).cost x ≤ C)
    (children : List N) (v : A) :
    (scan test value recurse children v).cost x ≤
      q * children.length + C * scanCalls (value x) children v := by
  induction children generalizing v with
  | nil => simp [scan, Program.cost, scanCalls]
  | cons next rest ih =>
      rw [scan, Program.cost_deterministic_bind]
      by_cases h : v < value x next
      · simp only [h, decide_true, ite_eq_left]
        rw [Program.cost_bind, hr, max_eq_right h.le]
        have hi := ih (value x next)
        have hh := ht next v
        have hn := hc next
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, scanCalls, h, ite_eq_left]
        nlinarith
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        have hi := ih v
        have hh := ht next v
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, scanCalls, h, ite_false]
        nlinarith

/-- First-error charges have the same strict-record accounting as work. No
error charge is evaluated under a possibly corrupted branching history. -/
theorem error_scan_le (test : N → A → Call I S Bool) (value : (I → S) → N → A)
    (recurse : N → Program I S A) (x : I → S)
    (hr : ∀ next f, (recurse next).score x f = f (value x next))
    {δ E : ℝ}
    (ht : ∀ next v, (IdealCall.deterministic (test next v)
      (fun y => decide (v < value y next))).error x ≤ δ)
    (he : ∀ next, (recurse next).error x ≤ E)
    (children : List N) (v : A) :
    (scan test value recurse children v).error x ≤
      δ * children.length + E * scanCalls (value x) children v := by
  induction children generalizing v with
  | nil => simp [scan, Program.error, scanCalls]
  | cons next rest ih =>
      rw [scan, Program.error_deterministic_bind]
      by_cases h : v < value x next
      · simp only [h, decide_true, ite_eq_left]
        rw [Program.error_bind, hr, max_eq_right h.le]
        have hi := ih (value x next)
        have hh := ht next v
        have hn := he next
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, scanCalls, h, ite_eq_left]
        nlinarith
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        have hi := ih v
        have hh := ht next v
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, scanCalls, h, ite_false]
        nlinarith

variable {b : ℕ}

/-- One level of the constructed recursive optimizer satisfies the Chan work
recurrence `cross cap + b*threshold cap + H_b*child cost`. -/
theorem cost_optimize_succ_le (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin b → N) (leaf : N → A) (depth h : ℕ) (node : N) (x : I → S)
    {q C : ℝ} (hC : 0 ≤ C) (ht : ∀ next v, (test depth (h + 1) next v).cap ≤ q)
    (hc : ∀ next, (optimize cross test crossValue child leaf depth (h + 1) next).cost x ≤ C) :
    (optimize cross test crossValue child leaf (depth + 1) h node).cost x ≤
      (cross (depth + 1) h node).cap + q * b + C * branchingHarmonic b := by
  rw [optimize, Program.cost_deterministic_bind, Program.cost_faithful_bind]
  have hzero : (orderCall (I := I) (S := S) b).cap = 0 := rfl
  rw [hzero, Nat.cast_zero]
  simp only [zero_add, orderCall_prob]
  have hs (e : Order (Fin b)) := cost_scan_le (test depth (h + 1))
    (fun y next => optimum crossValue child leaf depth (h + 1) next y)
    (fun next => optimize cross test crossValue child leaf depth (h + 1) next) x
    (fun next f => score_optimize cross test crossValue child leaf depth (h + 1) next x f)
    ht hc (List.ofFn fun t => child node (e.symm t)) (crossValue (depth + 1) h node x)
  have hlen (e : Order (Fin b)) :
      (List.ofFn fun t => child node (e.symm t)).length = b := by
    simp only [List.length_ofFn, Fintype.card_fin]
  simp only [hlen] at hs
  have hmean := expected_scanCalls_children_le
    (fun next => optimum crossValue child leaf depth (h + 1) next x) (child node)
    (crossValue (depth + 1) h node x)
  conv at hmean => rhs; rw [Fintype.card_fin]
  calc
    _ ≤ (cross (depth + 1) h node).cap + ∑ e : Order (Fin b), orderWeight e *
        (q * b + C * scanCalls
          (fun next => optimum crossValue child leaf depth (h + 1) next x)
          (List.ofFn fun t => child node (e.symm t)) (crossValue (depth + 1) h node x)) :=
      add_le_add le_rfl (Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hs e) (orderWeight_nonneg e))
    _ = (cross (depth + 1) h node).cap + (q * b + C *
        expectedCost orderWeight (fun e : Order (Fin b) => scanCalls
          (fun next => optimum crossValue child leaf depth (h + 1) next x)
          (List.ofFn fun t => child node (e.symm t)) (crossValue (depth + 1) h node x))) := by
      rw [sum_affine _ _ sum_orderWeight]
      rfl
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hmean hC
      linarith

/-- One level of the same actual optimizer satisfies the first-error recurrence
`cross error + b*threshold error + H_b*child error`, charged along ideal visits. -/
theorem error_optimize_succ_le (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin b → N) (leaf : N → A) (depth h : ℕ) (node : N) (x : I → S)
    {δ E : ℝ} (hE : 0 ≤ E)
    (ht : ∀ next v, (IdealCall.deterministic (test depth (h + 1) next v)
      (fun y => decide (v < optimum crossValue child leaf depth (h + 1) next y))).error x ≤ δ)
    (he : ∀ next, (optimize cross test crossValue child leaf depth (h + 1) next).error x ≤ E) :
    (optimize cross test crossValue child leaf (depth + 1) h node).error x ≤
      (IdealCall.deterministic (cross (depth + 1) h node)
        (crossValue (depth + 1) h node)).error x + δ * b + E * branchingHarmonic b := by
  rw [optimize, Program.error_deterministic_bind, Program.error_faithful_bind]
  simp only [orderCall_prob]
  have hs (e : Order (Fin b)) := error_scan_le (test depth (h + 1))
    (fun y next => optimum crossValue child leaf depth (h + 1) next y)
    (fun next => optimize cross test crossValue child leaf depth (h + 1) next) x
    (fun next f => score_optimize cross test crossValue child leaf depth (h + 1) next x f)
    ht he (List.ofFn fun t => child node (e.symm t)) (crossValue (depth + 1) h node x)
  have hlen (e : Order (Fin b)) :
      (List.ofFn fun t => child node (e.symm t)).length = b := by
    simp only [List.length_ofFn, Fintype.card_fin]
  simp only [hlen] at hs
  have hmean := expected_scanCalls_children_le
    (fun next => optimum crossValue child leaf depth (h + 1) next x) (child node)
    (crossValue (depth + 1) h node x)
  conv at hmean => rhs; rw [Fintype.card_fin]
  calc
    _ ≤ (IdealCall.deterministic (cross (depth + 1) h node)
          (crossValue (depth + 1) h node)).error x +
        ∑ e : Order (Fin b), orderWeight e * (δ * b + E * scanCalls
          (fun next => optimum crossValue child leaf depth (h + 1) next x)
          (List.ofFn fun t => child node (e.symm t)) (crossValue (depth + 1) h node x)) :=
      add_le_add le_rfl (Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hs e) (orderWeight_nonneg e))
    _ = (IdealCall.deterministic (cross (depth + 1) h node)
          (crossValue (depth + 1) h node)).error x + (δ * b + E *
        expectedCost orderWeight (fun e : Order (Fin b) => scanCalls
          (fun next => optimum crossValue child leaf depth (h + 1) next x)
          (List.ofFn fun t => child node (e.symm t)) (crossValue (depth + 1) h node x))) := by
      rw [sum_affine _ _ sum_orderWeight]
      rfl
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hmean hE
      linarith


/-- Closed expected-work bound for the actual `256`-way optimizer. If local
amplified work at depth `h` is at most `a*(h+1)*16^d`, then total expected ideal
work is at most `a*(2h+4)*16^d`; at the root this is `4a*sqrt(256^d)`. -/
theorem cost_optimize_256_le (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin 256 → N) (leaf : N → A) (q : ℕ → ℕ → ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ depth h next v, (test depth (h + 1) next v).cap ≤ q depth h)
    (hlocal : ∀ depth h node, (cross (depth + 1) h node).cap + q depth h * 256 ≤
      a * ((h : ℝ) + 1) * (16 : ℝ) ^ (depth + 1))
    (depth h : ℕ) (node : N) (x : I → S) :
    (optimize cross test crossValue child leaf depth h node).cost x ≤
      a * (2 * (h : ℝ) + 4) * (16 : ℝ) ^ depth := by
  have hH : branchingHarmonic 256 ≤ 7 := by linarith [branchingHarmonic_256_lt]
  induction depth generalizing h node with
  | zero => simp only [optimize, Program.cost, pow_zero, mul_one]; positivity
  | succ depth ih =>
      let C := a * (2 * ((h : ℝ) + 1) + 4) * (16 : ℝ) ^ depth
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hc : ∀ next,
          (optimize cross test crossValue child leaf depth (h + 1) next).cost x ≤ C := by
        intro next
        simpa [C, Nat.cast_add, Nat.cast_one] using ih (h + 1) next
      have hr := cost_optimize_succ_le cross test crossValue child leaf depth h node x
        hC (ht depth h) hc
      have hm := mul_le_mul_of_nonneg_left hH hC
      calc
        _ ≤ a * ((h : ℝ) + 1) * (16 : ℝ) ^ (depth + 1) + C * 7 := by
          have hl := hlocal depth h node
          norm_num only [Nat.cast_ofNat] at hr
          linarith
        _ ≤ a * (2 * (h : ℝ) + 4) * (16 : ℝ) ^ (depth + 1) := by
          have hn : 0 ≤ a * (16 : ℝ) ^ depth * (2 * (h : ℝ) + 6) := by positivity
          dsimp [C]
          rw [pow_succ]
          nlinarith

/-- Closed first-error bound for the actual optimizer. The convenient fixed
schedule `14^-h` is conservative because `H_256 < 7`: local allowance
`1/(K*14^h)` yields total first-error charge at most `2/(K*14^h)`. -/
theorem error_optimize_256_le (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin 256 → N) (leaf : N → A) (δ : ℕ → ℕ → ℝ)
    {K : ℝ} (hK : 0 < K) (x : I → S)
    (ht : ∀ depth h next v,
      (IdealCall.deterministic (test depth (h + 1) next v)
        (fun y => decide (v < optimum crossValue child leaf depth (h + 1) next y))).error x ≤
          δ depth h)
    (hlocal : ∀ depth h node,
      (IdealCall.deterministic (cross (depth + 1) h node)
        (crossValue (depth + 1) h node)).error x + δ depth h * 256 ≤
          1 / (K * (14 : ℝ) ^ h))
    (depth h : ℕ) (node : N) :
    (optimize cross test crossValue child leaf depth h node).error x ≤
      2 / (K * (14 : ℝ) ^ h) := by
  have hH : branchingHarmonic 256 ≤ 7 := by linarith [branchingHarmonic_256_lt]
  induction depth generalizing h node with
  | zero => simp only [optimize, Program.error]; positivity
  | succ depth ih =>
      have hE : 0 ≤ 2 / (K * (14 : ℝ) ^ (h + 1)) := by positivity
      have hr := error_optimize_succ_le cross test crossValue child leaf depth h node x
        hE (ht depth h) (fun next => ih (h + 1) next)
      have hm := mul_le_mul_of_nonneg_left hH hE
      have he : 1 / (K * (14 : ℝ) ^ h) + (2 / (K * (14 : ℝ) ^ (h + 1))) * 7 =
          2 / (K * (14 : ℝ) ^ h) := by
        rw [pow_succ]
        field_simp
        <;> ring
      calc
        _ ≤ 1 / (K * (14 : ℝ) ^ h) + (2 / (K * (14 : ℝ) ^ (h + 1))) * 7 := by
          have hl := hlocal depth h node
          norm_num only [Nat.cast_ofNat] at hr
          linarith
        _ = _ := he

/-- The constructed `256`-way optimizer succeeds with probability at least
`5/6` and has a literal shared cap `B`, provided `B ≥ 48a*16^depth` and the
explicit local native-cap and first-error schedules hold. The success value is
exact, and no numerical range appears in this bound. -/
theorem capped_success_256 (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin 256 → N) (leaf : N → A) (q δ : ℕ → ℕ → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (x : I → S)
    (htCost : ∀ depth h next v, (test depth (h + 1) next v).cap ≤ q depth h)
    (hlocalCost : ∀ depth h node, (cross (depth + 1) h node).cap + q depth h * 256 ≤
      a * ((h : ℝ) + 1) * (16 : ℝ) ^ (depth + 1))
    (htError : ∀ depth h next v,
      (IdealCall.deterministic (test depth (h + 1) next v)
        (fun y => decide (v < optimum crossValue child leaf depth (h + 1) next y))).error x ≤
          δ depth h)
    (hlocalError : ∀ depth h node,
      (IdealCall.deterministic (cross (depth + 1) h node)
        (crossValue (depth + 1) h node)).error x + δ depth h * 256 ≤
          1 / (24 * (14 : ℝ) ^ h))
    (depth : ℕ) (root : N) (budget : ℕ) (hb : 0 < budget)
    (hcap : 48 * a * (16 : ℝ) ^ depth ≤ budget) :
    ((optimize cross test crossValue child leaf depth 0 root).run budget).cost x ≤ budget ∧
      5 / 6 ≤ ((optimize cross test crossValue child leaf depth 0 root).run budget).prob x
        (some (optimum crossValue child leaf depth 0 root x)) := by
  have hc := cost_optimize_256_le cross test crossValue child leaf q ha htCost hlocalCost
    depth 0 root x
  norm_num only [Nat.cast_zero, mul_zero, zero_add] at hc
  have he := error_optimize_256_le cross test crossValue child leaf δ (by norm_num : (0 : ℝ) < 24)
    x htError hlocalError depth 0 root
  norm_num only [pow_zero, mul_one] at he
  have hs := capped_success cross test crossValue child leaf depth 0 root x budget hb he hc
  refine ⟨hs.1, ?_⟩
  have hB : (0 : ℝ) < budget := by exact_mod_cast hb
  have hm : a * 4 * (16 : ℝ) ^ depth / budget ≤ 1 / 12 := by
    apply (div_le_iff₀ hB).2
    nlinarith [hcap]
  nlinarith [hs.2]

end ProgramOptimizer

end MonoidProduct.Stock.Chan
