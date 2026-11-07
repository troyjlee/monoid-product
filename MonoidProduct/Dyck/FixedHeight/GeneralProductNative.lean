import MonoidProduct.Dyck.FixedHeight.GeneralBoundaryRecursion
import MonoidProduct.Dyck.FixedHeight.GeneralProductRecovery
import QuantumQueryComplexity.Quantum.ReadAll

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Literal finite native Mₖ product circuits from local separator data

The only remaining premise is the explicitly typed local separator Gram data.
The boundary recursion, fixed-width physical encoding, (k+1)² contextual tests,
and cardinality-free extraction supply actual finite quantum algorithms with a
fixed worst-case query count on every arbitrary Mₖ word, including length zero.
-/
namespace MonoidProduct.FixedHeight.GeneralBoundary
variable {k : ℕ}
open QuantumQueryComplexity FixedHeight
open MonoidProduct.Infix.CappedQueryStopped

/-- A finite native algorithm over the original arbitrary Mₖ-letter oracle,
with a fixed query count independent of the input or measurement outcomes. -/
structure NativeProductCircuit (k n : ℕ) where
  workspace : Type
  fintypeWorkspace : Fintype workspace
  decidableWorkspace : DecidableEq workspace
  queries : ℕ
  algorithm : QAlg (Fin n) (DyckNF k) (DyckNF k) workspace

attribute [instance] NativeProductCircuit.fintypeWorkspace
  NativeProductCircuit.decidableWorkspace

/-- Total bounded-error correctness on all original monoid inputs. -/
def NativeProductCircuit.Correct {n : ℕ} (D : NativeProductCircuit k n) (δ : ℝ) : Prop :=
  ∀ x : Fin n → DyckNF k, 1 - δ ≤ D.algorithm.prob x D.queries (orderedProd x)

/-- The retained-history preparation uses the circuit's fixed worst-case query count. -/
def NativeProductCircuit.preparation {n : ℕ} (D : NativeProductCircuit k n) :
    Preparation (Fin n) (DyckNF k) (DyckNF k) :=
  Preparation.ofQAlg D.algorithm D.queries

/-- Every original input pays exactly the fixed native query count. -/
theorem NativeProductCircuit.cost {n : ℕ} (D : NativeProductCircuit k n)
    (x : Fin n → DyckNF k) : D.preparation.cost x = D.queries := rfl

/-- An actual optimal native circuit attains the recovered product root bound.
The conclusion supplies an algorithm and a deterministic cap, not just a dual. -/
theorem exists_nativeProduct_of_lazyZero (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : HasDual (lazyZero k (atomicWidth k * n + 2 * atomicWidth k)) (A * Real.sqrt ((atomicWidth k * n + 2 * atomicWidth k : ℕ) : ℝ))) :
    ∃ D : NativeProductCircuit k n, D.Correct (1 / 3) ∧
      (D.queries : ℝ) ≤ (8192 * (1 + (12 * (k + 1 : ℝ)^2 * atomicWidth k) * A))*Real.sqrt (n : ℝ) := by
  let : Nonempty (DyckNF k) := ⟨1⟩
  have hne : (QueryCounts id (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3)).Nonempty :=
    queryCounts_nonempty (fun x y hxy => congrArg orderedProd hxy) (by norm_num)
  obtain ⟨Z,hZ,hdZ,Q,hQ⟩ := exists_computes_qQueryOn hne
  let D : NativeProductCircuit k n :=
    ⟨Z,hZ,hdZ,qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3),Q⟩
  exact ⟨D,hQ,product_qQuery_sqrt_of_lazyZero n A hA h⟩

/-- Actual separator data implies a uniform root dual for arbitrary Mₖ inputs,
including the exact charged simulation of each contextual virtual letter. -/
theorem product_hasDual_sqrt_of_separatorData {count : EventCount} {ε : ℝ}
    (M : ℕ) (C₀ g : ℝ) (hε : 0 < ε) (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      HasDual (orderedProd : (Fin n → DyckNF k) → DyckNF k) (C * Real.sqrt (n : ℝ)) := by
  obtain ⟨A,hA,hdual⟩ := hasDual_lazyZero_sqrt_of_separatorData M C₀ g hε hM hC hg hsep
  exact ⟨(12 * (k + 1 : ℝ)^2 * atomicWidth k) * A,by positivity, fun n => product_hasDual_sqrt_of_lazyZero n A hA.le (hdual _)⟩

/-- Local separator data yields a literal native bounded-error worst-case root cap,
not just `HasDual` or `IsBigO`. No sampler-existence or geometry premise is hidden:
all such obligations remain explicitly inside the supplied local data. -/
theorem exists_nativeProduct_sqrt_of_separatorData {count : EventCount} {ε : ℝ}
    (M : ℕ) (C₀ g : ℝ) (hε : 0 < ε) (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∃ D : NativeProductCircuit k n,
      D.Correct (1 / 3) ∧ (D.queries : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨A,hA,hdual⟩ := hasDual_lazyZero_sqrt_of_separatorData M C₀ g hε hM hC hg hsep
  exact ⟨8192 * (1 + (12 * (k + 1 : ℝ)^2 * atomicWidth k) * A),by positivity, fun n => exists_nativeProduct_of_lazyZero n A hA.le (hdual _)⟩

/-- The native arbitrary-product query complexity obeys the same pointwise root cap. -/
theorem product_qQuery_sqrt_of_separatorData {count : EventCount} {ε : ℝ}
    (M : ℕ) (C₀ g : ℝ) (hε : 0 < ε) (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨A,hA,hdual⟩ := hasDual_lazyZero_sqrt_of_separatorData M C₀ g hε hM hC hg hsep
  exact ⟨8192 * (1 + (12 * (k + 1 : ℝ)^2 * atomicWidth k) * A),by positivity, fun n => product_qQuery_sqrt_of_lazyZero n A hA.le (hdual _)⟩

end MonoidProduct.FixedHeight.GeneralBoundary
