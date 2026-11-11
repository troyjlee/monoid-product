import MonoidProduct.Tropical.NeighborORPreparation
import MonoidProduct.Tropical.NeighborSampling

set_option linter.style.header false

/-!
# Paid pivot and neighbor payload histories

The local interface of `constant.tex`, `lem:ut-hidden-or`, retains the actual
pivot and three payload calls. The hypotheses concern individual paid calls,
not a parent OR factor. Constructing those calls for pure products is separate.
The indexed history is a conditional semantic interface: a hidden locator does
not automatically reveal a global block ordinal. The descriptor history below
retains arbitrary physical source descriptors instead and does not charge or
require an ordinal answer.
-/
namespace MonoidProduct.Tropical.NeighborPrimaryHistory
open QuantumQueryComplexity ExactHistory NeighborPotential
open scoped BigOperators

variable {X I S A : Type} {B : ℕ}

/-- A retained history with a physical source descriptor, rather than a hidden
block ordinal. The descriptor can contain literal source endpoints. -/
abbrev DescriptorHistory (D A : Type) := ((D × A) × Option A) × Option A

/-- A primary history retains the pivot identifier and payload, followed by the
two optional within-host neighboring payloads. No edge crosses an erased gap. -/
abbrev History (B : ℕ) (A : Type) := ((Fin B × A) × Option A) × Option A

/-- The pivot call includes its canonical payload and its original block index. -/
def pivotAnswer (pivot : X → Fin B) (payload : X → ℕ → A) (x : X) : Fin B × A :=
  (pivot x, payload x (pivot x))

/-- Absent left neighbors are padded by a constant answer. -/
def leftAnswer (lo : ℕ) (pivot : X → Fin B) (payload : X → ℕ → A)
    (x : X) : Option A :=
  if lo < (pivot x).val then some (payload x ((pivot x).val - 1)) else none

/-- Absent right neighbors are padded by a constant answer. -/
def rightAnswer (hi : ℕ) (pivot : X → Fin B) (payload : X → ℕ → A)
    (x : X) : Option A :=
  if (pivot x).val + 1 < hi then some (payload x ((pivot x).val + 1)) else none

/-- The complete retained primary label uses only these three calls. -/
def history (lo hi : ℕ) (pivot : X → Fin B) (payload : X → ℕ → A)
    (x : X) : History B A :=
  ((pivotAnswer pivot payload x, leftAnswer lo pivot payload x),
    rightAnswer hi pivot payload x)

/-- The physically retainable label replaces the mathematical pivot ordinal
by the locator's actual descriptor. Neighbor answers still omit absent blocks. -/
def descriptorHistory {D : Type} (descriptor : X → D) (lo hi : ℕ)
    (pivot : X → Fin B) (payload : X → ℕ → A) (x : X) : DescriptorHistory D A :=
  (((descriptor x, payload x (pivot x)), leftAnswer lo pivot payload x),
    rightAnswer hi pivot payload x)

/-- The terminal predicate reads the pivot vertex and exactly its existing
incident edges from the retained payloads. -/
def terminal {D : Type} (V : A → Prop) (E : A → A → Prop) (h : DescriptorHistory D A) : Prop :=
  V h.1.1.2 ∨ (∃ z, h.1.2 = some z ∧ E z h.1.1.2) ∨
    (∃ z, h.2 = some z ∧ E h.1.1.2 z)

/-- Testing the retained label is precisely the vertex/incident-edge test. -/
theorem terminal_history (lo hi : ℕ) (pivot : X → Fin B) (payload : X → ℕ → A)
    (V : A → Prop) (E : A → A → Prop) (x : X) :
    terminal V E (history lo hi pivot payload x) ↔
      V (payload x (pivot x)) ∨
      (lo < (pivot x).val ∧ E (payload x ((pivot x).val - 1)) (payload x (pivot x))) ∨
      ((pivot x).val + 1 < hi ∧
        E (payload x (pivot x)) (payload x ((pivot x).val + 1))) := by
  classical
  simp only [terminal, history, pivotAnswer, leftAnswer, rightAnswer]
  by_cases hl : lo < (pivot x).val <;>
    by_cases hr : (pivot x).val + 1 < hi <;> simp [hl, hr]

/-- Terminal testing needs the payloads, not the unobserved global ordinal.
Thus the exact path splitting theorem also applies to descriptor histories. -/
theorem descriptor_terminal {D : Type} (descriptor : X → D) (lo hi : ℕ)
    (pivot : X → Fin B) (payload : X → ℕ → A) (V : A → Prop) (E : A → A → Prop)
    (x : X) : terminal V E (descriptorHistory descriptor lo hi pivot payload x) ↔
      terminal V E (history lo hi pivot payload x) := Iff.rfl

/-- The actual parent path is the tested terminal flag or the two induced
children. Neighbor vertex flags remain in their original child. -/
theorem path_split (lo hi : ℕ) (pivot : X → Fin B) (payload : X → ℕ → A)
    (V : A → Prop) (E : A → A → Prop) (x : X)
    (hl : lo ≤ (pivot x).val) (hr : (pivot x).val < hi) :
    pathFlag lo hi (fun i => V (payload x i))
      (fun i => E (payload x i) (payload x (i + 1))) ↔
    terminal V E (history lo hi pivot payload x) ∨
      pathFlag lo (pivot x) (fun i => V (payload x i))
        (fun i => E (payload x i) (payload x (i + 1))) ∨
      pathFlag ((pivot x).val + 1) hi (fun i => V (payload x i))
        (fun i => E (payload x i) (payload x (i + 1))) := by
  rw [terminal_history, pathFlag_split hl hr]
  by_cases h : lo < (pivot x).val
  · have hp : (pivot x).val - 1 + 1 = (pivot x).val := by omega
    simp only [hp]
    tauto
  · simp only [h, false_and]
    tauto

/-- A nonterminal history leaves exactly the original left and right path OR. -/
theorem path_erase (lo hi : ℕ) (pivot : X → Fin B) (payload : X → ℕ → A)
    (V : A → Prop) (E : A → A → Prop) (x : X)
    (hl : lo ≤ (pivot x).val) (hr : (pivot x).val < hi)
    (hn : ¬ terminal V E (history lo hi pivot payload x)) :
    pathFlag lo hi (fun i => V (payload x i))
      (fun i => E (payload x i) (payload x (i + 1))) ↔
      pathFlag lo (pivot x) (fun i => V (payload x i))
        (fun i => E (payload x i) (payload x (i + 1))) ∨
      pathFlag ((pivot x).val + 1) hi (fun i => V (payload x i))
        (fun i => E (payload x i) (payload x (i + 1))) := by
  rw [path_split lo hi pivot payload V E x hl hr]
  exact or_iff_right hn

/-- Both induced children have strictly fewer original block indices, even
when one is empty. This supplies a natural well-founded recursion rank. -/
theorem child_rank {lo hi p : ℕ} (hl : lo ≤ p) (hr : p < hi) :
    p - lo < hi - lo ∧ hi - (p + 1) < hi - lo := by omega

/-- Public fixed-lattice endpoint differences strictly decrease when a
nonempty physical block is removed. No hidden block count is queried. -/
theorem physical_child_rank {lo hi left right : ℕ}
    (hl : lo ≤ left) (hblock : left < right) (hr : right ≤ hi) :
    left - lo < hi - lo ∧ hi - right < hi - lo := by omega

/-- Shared paid labels have the same physical descriptor; any child source
maps computed from that descriptor consequently agree on the label fiber. -/
theorem shared_child_sources {D T : Type} (descriptor : X → D) (lo hi : ℕ)
    (pivot : X → Fin B) (payload : X → ℕ → A) (children : D → T) (x y : X)
    (h : descriptorHistory descriptor lo hi pivot payload x =
      descriptorHistory descriptor lo hi pivot payload y) :
    children (descriptor x) = children (descriptor y) := by
  exact congrArg children (congrArg (fun h => h.1.1.1) h)

section Paid
variable [Fintype X] [Fintype I]
  [DecidableEq S] [Finite A] [DecidableEq A]

/-- Three actual paid calls compose on their preceding exact fibers, retaining
all answers with the sum of their inputwise profiles. In particular, a large
neighbor can be charged its own mass rather than the pivot mass. -/
theorem paid_history (read : X → I → S) (lo hi : ℕ)
    (pivot : X → Fin B) (payload : X → ℕ → A) (c₀ c₁ c₂ : X → ℝ)
    (h₀ : HasProfile read (pivotAnswer pivot payload) c₀)
    (h₁ : ∀ h, HasProfile (fiberRead read (pivotAnswer pivot payload) h)
      (fun z => leftAnswer lo pivot payload z.val) (fun z => c₁ z.val))
    (h₂ : ∀ h, HasProfile
      (fiberRead read (fun x => (pivotAnswer pivot payload x, leftAnswer lo pivot payload x)) h)
      (fun z => rightAnswer hi pivot payload z.val) (fun z => c₂ z.val)) :
    HasProfile read (history lo hi pivot payload) (fun x => (c₀ x + c₁ x) + c₂ x) := by
  classical
  let := Fintype.ofFinite A
  exact (h₀.descriptorCompose h₁).descriptorCompose h₂

/-- Compose three calls retaining only the locator's physical descriptor and
payloads. No paid hidden ordinal is required. An application must additionally
show that a shared descriptor names the same physical child hosts. -/
theorem paid_descriptorHistory {D : Type} [Finite D] [DecidableEq D]
    (read : X → I → S) (descriptor : X → D) (lo hi : ℕ)
    (pivot : X → Fin B) (payload : X → ℕ → A) (c₀ c₁ c₂ : X → ℝ)
    (h₀ : HasProfile read (fun x => (descriptor x, payload x (pivot x))) c₀)
    (h₁ : ∀ h, HasProfile
      (fiberRead read (fun x => (descriptor x, payload x (pivot x))) h)
      (fun z => leftAnswer lo pivot payload z.val) (fun z => c₁ z.val))
    (h₂ : ∀ h, HasProfile
      (fiberRead read (fun x => ((descriptor x, payload x (pivot x)),
        leftAnswer lo pivot payload x)) h)
      (fun z => rightAnswer hi pivot payload z.val) (fun z => c₂ z.val)) :
    HasProfile read (descriptorHistory descriptor lo hi pivot payload)
      (fun x => (c₀ x + c₁ x) + c₂ x) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite D
  exact (h₀.descriptorCompose h₁).descriptorCompose h₂

end Paid

/-- Three within-host payload root costs, with absent neighbors omitted. -/
noncomputable def rootLoad (D : ℕ → ℝ) (n i : ℕ) : ℝ :=
  Real.sqrt (D i) + (if 0 < i then Real.sqrt (D (i - 1)) else 0) +
    (if i < n then Real.sqrt (D (i + 1)) else 0)

/-- The actual three-call root profile is nonnegative. -/
theorem rootLoad_nonneg (D : ℕ → ℝ) (n i : ℕ) : 0 ≤ rootLoad D n i := by
  unfold rootLoad
  positivity

/-- The mass-weighted sum of the actual three-call profile is at most three
potentials. Both directional neighbors are charged their own masses by Young's
inequality, with no assumption on adjacent mass ratios. -/
theorem weighted_rootLoad (D : ℕ → ℝ) (n : ℕ)
    (hD : ∀ i, i ≤ n → 0 ≤ D i) :
    (∑ i ∈ Finset.range (n + 1), D i * rootLoad D n i) ≤
      3 * ∑ i ∈ Finset.range (n + 1), massPotential (D i) := by
  have hl : (∑ i ∈ Finset.range (n + 1),
      D i * (if 0 < i then Real.sqrt (D (i - 1)) else 0)) =
      ∑ i ∈ Finset.range n, D (i + 1) * Real.sqrt (D i) := by
    rw [Finset.sum_range_succ']
    simp
  have hr : (∑ i ∈ Finset.range (n + 1),
      D i * (if i < n then Real.sqrt (D (i + 1)) else 0)) =
      ∑ i ∈ Finset.range n, D i * Real.sqrt (D (i + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  simp only [rootLoad, mul_add, Finset.sum_add_distrib]
  rw [hl, hr]
  have h := total_neighbor_load_le D n hD
  dsimp [massPotential] at h ⊢
  linarith

/-- Central sampling of genuine logical cells pays at most 24 times the
potential per host length for the three payload calls. `D` merely extends the
actual cell masses to natural indices; no weighted-load premise is assumed. -/
theorem central_rootLoad {N n : ℕ} (block : Fin N → Fin (n + 1))
    (hN : 16 < N) (D : ℕ → ℝ)
    (hD : ∀ i : Fin (n + 1), D i = NeighborSampling.cellMass block i) :
    (∑ p, MonoidProduct.ColoredInversion.centralPivotWeight N p *
      rootLoad D n (block p)) ≤
      24 * (∑ i, massPotential (NeighborSampling.cellMass block i)) / N := by
  have hw := weighted_rootLoad D n (fun i hi => by
    rw [hD ⟨i, by omega⟩]
    exact NeighborSampling.cellMass_nonneg block _)
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hw
  simp only [hD] at hw
  have h := NeighborSampling.central_neighbor_load_le block hN
    (fun i => rootLoad D n i) (fun i => rootLoad_nonneg D n i) (C := 1)
    (by simpa using hw)
  simpa using h

end MonoidProduct.Tropical.NeighborPrimaryHistory
